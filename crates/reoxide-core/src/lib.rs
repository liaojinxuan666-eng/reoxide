pub mod analysis;
pub mod arch;
pub mod cfg;
pub mod codegen;
pub mod error;
pub mod ir;
pub mod loader;
pub mod structuring;

use crate::analysis::analyze_function;
use crate::analysis::types::InferredSig;
use crate::cfg::build_ir_function;
use crate::codegen::{emit_c_function, emit_struct_defs, EmitOptions};
use crate::error::{Error, Result};
use crate::ir::{IrFunction, StructDef};
use crate::loader::{BinaryImage, FunctionSpan};
use crate::structuring::region::structure_function;
use std::collections::{HashMap, HashSet};
use std::path::Path;

/// High-level entry point for loading and analyzing a binary file.
pub struct Engine {
    pub image: BinaryImage,
}

impl Engine {
    pub fn from_file(path: impl AsRef<Path>) -> Result<Self> {
        let bytes = std::fs::read(path)?;
        Self::from_bytes(&bytes)
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self> {
        let image = BinaryImage::parse(bytes)?;
        Ok(Self { image })
    }

    pub fn find_function(&self, name_or_addr: &str) -> Result<FunctionSpan> {
        if let Some(hex) = name_or_addr
            .strip_prefix("0x")
            .or_else(|| name_or_addr.strip_prefix("0X"))
        {
            if let Ok(addr) = u64::from_str_radix(hex, 16) {
                for f in self.image.functions(true) {
                    if f.addr == addr {
                        return Ok(f);
                    }
                }
                if let Some(sec) = self.image.section_containing(addr) {
                    let avail = (sec.vaddr + sec.data.len() as u64).saturating_sub(addr);
                    return Ok(FunctionSpan {
                        name: format!("sub_{addr:x}"),
                        addr,
                        size: avail.min(4096),
                    });
                }
            }
        }
        for f in self.image.functions(true) {
            if f.name == name_or_addr {
                return Ok(f);
            }
        }
        Err(Error::AnalysisError(format!(
            "function `{name_or_addr}` not found in binary"
        )))
    }

    /// Computes interprocedural function signatures (parameter types + return types)
    /// across all user functions in the binary so callers inherit exact callee types.
    pub fn compute_internal_signatures(&self) -> HashMap<String, InferredSig> {
        let mut sigs: HashMap<String, InferredSig> = HashMap::new();
        let funcs = self.image.functions(false);
        // 2 quick passes allow leaf-to-caller propagation even when functions appear out of order.
        for _ in 0..2 {
            let prev = sigs.clone();
            for f in &funcs {
                if let Ok(mut ir) = build_ir_function(&self.image, &f.name, f.addr, f.size) {
                    analyze_function(&mut ir, &self.image, &prev);
                    sigs.insert(
                        f.name.clone(),
                        InferredSig {
                            params: ir.params.iter().map(|p| p.ty.clone()).collect(),
                            ret: ir.ret_type.clone(),
                        },
                    );
                }
            }
        }
        sigs
    }

    pub fn lift_and_analyze(
        &self,
        span: &FunctionSpan,
        known_sigs: &HashMap<String, InferredSig>,
    ) -> Result<IrFunction> {
        let mut ir = build_ir_function(&self.image, &span.name, span.addr, span.size)?;
        analyze_function(&mut ir, &self.image, known_sigs);
        Ok(ir)
    }

    pub fn decompile_function(
        &self,
        span: &FunctionSpan,
        known_sigs: &HashMap<String, InferredSig>,
        opts: &EmitOptions,
    ) -> Result<String> {
        let ir = self.lift_and_analyze(span, known_sigs)?;
        let ast = structure_function(&ir);
        Ok(emit_c_function(&ir, &ast, opts))
    }

    pub fn decompile_all(&self, include_runtime: bool, opts: &EmitOptions) -> Result<String> {
        let sigs = self.compute_internal_signatures();
        let funcs = self.image.functions(include_runtime);

        let mut all_structs: Vec<StructDef> = Vec::new();
        let mut layout_to_name: HashMap<Vec<(i64, String, String)>, String> = HashMap::new();
        let mut used_struct_names: HashSet<String> = HashSet::new();
        let mut all_globals: Vec<crate::ir::GlobalDef> = Vec::new();
        let mut global_idx_by_addr: HashMap<u64, usize> = HashMap::new();
        let mut func_codes: Vec<String> = Vec::new();

        let body_opts = EmitOptions {
            include_header_comment: opts.include_header_comment,
            emit_structs: false,
            emit_globals: false,
        };

        for f in &funcs {
            match self.lift_and_analyze(f, &sigs) {
                Ok(mut ir) => {
                    let mut rename_map: HashMap<String, String> = HashMap::new();
                    for s in &ir.structs {
                        let key: Vec<(i64, String, String)> = s
                            .fields
                            .iter()
                            .map(|fld| (fld.offset, fld.name.clone(), fld.ty.to_c_type()))
                            .collect();
                        if let Some(existing_name) = layout_to_name.get(&key) {
                            if existing_name != &s.name {
                                rename_map.insert(s.name.clone(), existing_name.clone());
                            }
                        } else {
                            let mut final_name = s.name.clone();
                            if used_struct_names.contains(&final_name) {
                                let base = final_name.trim_end_matches(|c: char| c.is_ascii_digit());
                                let mut idx = 2;
                                loop {
                                    let cand = format!("{base}{idx}");
                                    if !used_struct_names.contains(&cand) {
                                        final_name = cand;
                                        break;
                                    }
                                    idx += 1;
                                }
                            }
                            used_struct_names.insert(final_name.clone());
                            layout_to_name.insert(key, final_name.clone());
                            if final_name != s.name {
                                rename_map.insert(s.name.clone(), final_name.clone());
                            }
                            let mut cloned = s.clone();
                            cloned.name = final_name;
                            all_structs.push(cloned);
                        }
                    }
                    if !rename_map.is_empty() {
                        for ty in ir.var_types.values_mut() {
                            rename_struct_in_type(ty, &rename_map);
                        }
                        for p in &mut ir.params {
                            rename_struct_in_type(&mut p.ty, &rename_map);
                        }
                        rename_struct_in_type(&mut ir.ret_type, &rename_map);
                    }
                    for g in &ir.globals {
                        if let Some(&pos) = global_idx_by_addr.get(&g.addr) {
                            // Merge mutability / array classification across functions.
                            if !g.is_const {
                                all_globals[pos].is_const = false;
                            }
                            if g.array_len.is_some() && all_globals[pos].array_len.is_none() {
                                all_globals[pos] = g.clone();
                            }
                        } else {
                            global_idx_by_addr.insert(g.addr, all_globals.len());
                            all_globals.push(g.clone());
                        }
                    }
                    let ast = structure_function(&ir);
                    func_codes.push(emit_c_function(&ir, &ast, &body_opts));
                }
                Err(err) => {
                    func_codes.push(format!("// Failed to decompile {}: {err}\n", f.name));
                }
            }
        }

        let mut out = String::new();
        if opts.emit_structs && !all_structs.is_empty() {
            out.push_str(&emit_struct_defs(&all_structs));
        }
        if opts.emit_globals && !all_globals.is_empty() {
            out.push_str(&crate::codegen::emit_global_defs(&all_globals));
        }
        for (idx, code) in func_codes.iter().enumerate() {
            if idx > 0 {
                out.push('\n');
            }
            out.push_str(code);
        }
        Ok(out)
    }
}

fn rename_struct_in_type(ty: &mut crate::ir::CType, map: &HashMap<String, String>) {
    match ty {
        crate::ir::CType::Struct(name) => {
            if let Some(new_name) = map.get(name) {
                *name = new_name.clone();
            }
        }
        crate::ir::CType::Ptr { inner, .. } => rename_struct_in_type(inner, map),
        _ => {}
    }
}
