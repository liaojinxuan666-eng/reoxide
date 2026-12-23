use crate::ir::{CallTarget, CType, Expr, GlobalDef, GlobalInit, IrFunction, IrStmt, Terminator};
use crate::loader::{BinaryImage, Section, SymbolKind};
use std::collections::{BTreeMap, HashMap};

#[derive(Debug, Clone)]
struct GlobalAccessInfo {
    raw_name: Option<String>,
    is_array: bool,
    bits: u8,
    signed: bool,
    is_float: bool,
    is_written: bool,
    max_index_hint: Option<usize>,
}

/// Recovers referenced global variables (`.data`, `.bss`, `.sdata`, `__DATA`) and
/// read-only constant lookup tables (`.rodata`, `__TEXT,__const`, GCC `CSWTCH.*`),
/// rewriting raw constant-address loads/stores into clean C global identifiers.
pub fn recover_globals(func: &mut IrFunction, image: &BinaryImage) {
    let mut accesses: BTreeMap<u64, GlobalAccessInfo> = BTreeMap::new();
    let mut idx_bounds: HashMap<crate::ir::VarId, usize> = HashMap::new();

    // Collect simple loop/range upper-bound hints (e.g. `if (x <= 6)` for GCC `CSWTCH` tables).
    for blk in func.blocks.values() {
        if let Terminator::Branch {
            cond: Expr::Compare { op, lhs, rhs },
            ..
        } = &blk.term
        {
            if let (Expr::Var { id, .. }, Expr::IntLit { value: b, .. }) =
                (lhs.as_ref(), rhs.as_ref())
            {
                if *b >= 0 && *b <= 256 {
                    let count = match op {
                        crate::ir::CmpOp::ULe | crate::ir::CmpOp::SLe => Some((*b as usize) + 1),
                        crate::ir::CmpOp::ULt | crate::ir::CmpOp::SLt => Some(*b as usize),
                        crate::ir::CmpOp::UGt | crate::ir::CmpOp::SGt => Some((*b as usize) + 1),
                        crate::ir::CmpOp::UGe | crate::ir::CmpOp::SGe => Some(*b as usize),
                        _ => None,
                    };
                    if let Some(c) = count {
                        idx_bounds.entry(*id).or_insert(c);
                    }
                }
            }
        }
    }

    // Pass 1: Discover global scalar and array accesses across all blocks.
    for blk in func.blocks.values() {
        for st in &blk.stmts {
            match st {
                IrStmt::Assign { dst, value, .. } => {
                    let expect_f = func
                        .var_types
                        .get(dst)
                        .map(|t| t.is_float())
                        .unwrap_or(false);
                    scan_expr(value, expect_f, image, &idx_bounds, &mut accesses);
                }
                IrStmt::Store { addr, bits, value } => {
                    let val_f = expr_is_float(value, func);
                    if let Some((va, raw_name)) = extract_data_addr(addr, image) {
                        record_access(
                            &mut accesses,
                            va,
                            raw_name,
                            false,
                            *bits,
                            true,
                            val_f,
                            true,
                            None,
                        );
                    } else {
                        scan_expr(addr, false, image, &idx_bounds, &mut accesses);
                    }
                    scan_expr(value, val_f, image, &idx_bounds, &mut accesses);
                }
                IrStmt::ArrayStore {
                    base,
                    index,
                    elem_bits,
                    value,
                } => {
                    let val_f = expr_is_float(value, func);
                    if let Some((va, raw_name)) = extract_data_addr(base, image) {
                        let hint = index_bound_hint(index, &idx_bounds);
                        record_access(
                            &mut accesses,
                            va,
                            raw_name,
                            true,
                            *elem_bits,
                            true,
                            val_f,
                            true,
                            hint,
                        );
                    } else {
                        scan_expr(base, false, image, &idx_bounds, &mut accesses);
                    }
                    scan_expr(index, false, image, &idx_bounds, &mut accesses);
                    scan_expr(value, val_f, image, &idx_bounds, &mut accesses);
                }
                IrStmt::FieldStore { base, value, .. } => {
                    scan_expr(base, false, image, &idx_bounds, &mut accesses);
                    scan_expr(value, false, image, &idx_bounds, &mut accesses);
                }
                IrStmt::CallStmt { target, args, .. } => {
                    if let CallTarget::Indirect(e) = target {
                        scan_expr(e, false, image, &idx_bounds, &mut accesses);
                    }
                    for a in args {
                        scan_expr(a, false, image, &idx_bounds, &mut accesses);
                    }
                }
                _ => {}
            }
        }
        match &blk.term {
            Terminator::Branch { cond, .. } => {
                scan_expr(cond, false, image, &idx_bounds, &mut accesses)
            }
            Terminator::Switch { expr, .. } | Terminator::IndirectJump(expr) => {
                scan_expr(expr, false, image, &idx_bounds, &mut accesses)
            }
            Terminator::Return(Some(e)) => {
                scan_expr(e, func.ret_type.is_float(), image, &idx_bounds, &mut accesses)
            }
            _ => {}
        }
    }

    if accesses.is_empty() {
        return;
    }

    // Pass 2: Build GlobalDef definitions with exact C names, types, array sizes, and initializers.
    let mut resolved_map: HashMap<u64, (String, bool, u8, bool)> = HashMap::new();
    let mut used_names: HashMap<String, usize> = HashMap::new();

    for (va, info) in &accesses {
        let Some(sec) = image.section_containing(*va) else {
            continue;
        };
        if !is_recoverable_data_section(sec) {
            continue;
        }
        let sym = image.symbol_at(*va);
        let raw_sym_name = info
            .raw_name
            .as_deref()
            .or_else(|| sym.map(|s| s.name.as_str()));
        let base_name = sanitize_c_ident(raw_sym_name, *va, info.is_array);
        let count = used_names.entry(base_name.clone()).or_insert(0);
        *count += 1;
        let final_name = if *count == 1 {
            base_name
        } else {
            format!("{base_name}_{count}")
        };

        let elem_bits = if info.bits == 0 { 32 } else { info.bits };
        let elem_ty = if info.is_float && (elem_bits == 32 || elem_bits == 64) {
            CType::Float { bits: elem_bits }
        } else {
            CType::Int {
                bits: elem_bits,
                signed: info.signed,
            }
        };
        let is_const = !sec.writable && !info.is_written;

        let (array_len, init) = if info.is_array {
            let elem_bytes = (elem_bits as usize / 8).max(1);
            let len = infer_array_len(
                image,
                sec,
                *va,
                elem_bytes,
                info.is_float,
                info.max_index_hint,
                &accesses,
            );
            let init = read_array_init(image, sec, *va, len, elem_bits, info.signed, info.is_float);
            (Some(len), init)
        } else {
            let init = read_scalar_init(image, sec, *va, elem_bits, info.signed, info.is_float);
            (None, init)
        };

        resolved_map.insert(
            *va,
            (final_name.clone(), info.is_array, elem_bits, info.signed),
        );
        func.globals.push(GlobalDef {
            name: final_name,
            addr: *va,
            ty: elem_ty,
            array_len,
            is_const,
            init,
        });
    }

    if resolved_map.is_empty() {
        return;
    }

    // Pass 3: Rewrite IR references to use the clean GlobalSym identifiers.
    for blk in func.blocks.values_mut() {
        for st in &mut blk.stmts {
            match st {
                IrStmt::Assign { value, .. } => {
                    *value = rewrite_expr_globals(value, &resolved_map);
                }
                IrStmt::Store { addr, bits, value } => {
                    *value = rewrite_expr_globals(value, &resolved_map);
                    if let Some((va, _)) = extract_addr_only(addr) {
                        if let Some((name, is_array, _, _)) = resolved_map.get(&va) {
                            if !*is_array {
                                *addr = Expr::AddrOf(Box::new(Expr::GlobalSym {
                                    name: name.clone(),
                                    addr: va,
                                }));
                            } else {
                                *st = IrStmt::ArrayStore {
                                    base: Expr::GlobalSym {
                                        name: name.clone(),
                                        addr: va,
                                    },
                                    index: Expr::int(0, 32),
                                    elem_bits: *bits,
                                    value: value.clone(),
                                };
                            }
                            continue;
                        }
                    }
                    *addr = rewrite_expr_globals(addr, &resolved_map);
                }
                IrStmt::ArrayStore {
                    base, index, value, ..
                } => {
                    if let Some((va, _)) = extract_addr_only(base) {
                        if let Some((name, _, _, _)) = resolved_map.get(&va) {
                            *base = Expr::GlobalSym {
                                name: name.clone(),
                                addr: va,
                            };
                        }
                    } else {
                        *base = rewrite_expr_globals(base, &resolved_map);
                    }
                    *index = rewrite_expr_globals(index, &resolved_map);
                    *value = rewrite_expr_globals(value, &resolved_map);
                }
                IrStmt::FieldStore { base, value, .. } => {
                    *base = rewrite_expr_globals(base, &resolved_map);
                    *value = rewrite_expr_globals(value, &resolved_map);
                }
                IrStmt::CallStmt { target, args, .. } => {
                    if let CallTarget::Indirect(e) = target {
                        **e = rewrite_expr_globals(e, &resolved_map);
                    }
                    for a in args {
                        *a = rewrite_expr_globals(a, &resolved_map);
                    }
                }
                _ => {}
            }
        }
        match &mut blk.term {
            Terminator::Branch { cond, .. } => *cond = rewrite_expr_globals(cond, &resolved_map),
            Terminator::Switch { expr, .. } | Terminator::IndirectJump(expr) => {
                *expr = rewrite_expr_globals(expr, &resolved_map)
            }
            Terminator::Return(Some(e)) => *e = rewrite_expr_globals(e, &resolved_map),
            _ => {}
        }
    }
}

fn record_access(
    map: &mut BTreeMap<u64, GlobalAccessInfo>,
    va: u64,
    raw_name: Option<String>,
    is_array: bool,
    bits: u8,
    signed: bool,
    is_float: bool,
    is_written: bool,
    max_index_hint: Option<usize>,
) {
    map.entry(va)
        .and_modify(|e| {
            if e.raw_name.is_none() && raw_name.is_some() {
                e.raw_name = raw_name.clone();
            }
            if is_array {
                e.is_array = true;
            }
            if bits > 0 {
                e.bits = bits;
            }
            if !signed {
                e.signed = false;
            }
            if is_float {
                e.is_float = true;
            }
            if is_written {
                e.is_written = true;
            }
            if let Some(h) = max_index_hint {
                e.max_index_hint = Some(e.max_index_hint.map_or(h, |p| p.max(h)));
            }
        })
        .or_insert(GlobalAccessInfo {
            raw_name,
            is_array,
            bits,
            signed,
            is_float,
            is_written,
            max_index_hint,
        });
}

fn scan_expr(
    expr: &Expr,
    expect_float: bool,
    image: &BinaryImage,
    idx_bounds: &HashMap<crate::ir::VarId, usize>,
    out: &mut BTreeMap<u64, GlobalAccessInfo>,
) {
    match expr {
        Expr::Load { addr, bits, signed } => {
            if let Some((va, raw_name)) = extract_data_addr(addr, image) {
                record_access(
                    out,
                    va,
                    raw_name,
                    false,
                    *bits,
                    *signed,
                    expect_float,
                    false,
                    None,
                );
            } else {
                scan_expr(addr, false, image, idx_bounds, out);
            }
        }
        Expr::ArrayIndex {
            base,
            index,
            elem_bits,
            elem_signed,
        } => {
            if let Some((va, raw_name)) = extract_data_addr(base, image) {
                let hint = index_bound_hint(index, idx_bounds);
                record_access(
                    out,
                    va,
                    raw_name,
                    true,
                    *elem_bits,
                    *elem_signed,
                    expect_float,
                    false,
                    hint,
                );
            } else {
                scan_expr(base, false, image, idx_bounds, out);
            }
            scan_expr(index, false, image, idx_bounds, out);
        }
        Expr::Binary { op, lhs, rhs, .. } => {
            let is_f = op.is_float();
            scan_expr(lhs, is_f, image, idx_bounds, out);
            scan_expr(rhs, is_f, image, idx_bounds, out);
        }
        Expr::Compare { lhs, rhs, .. } => {
            scan_expr(lhs, false, image, idx_bounds, out);
            scan_expr(rhs, false, image, idx_bounds, out);
        }
        Expr::Unary { expr, .. } | Expr::AddrOf(expr) | Expr::FieldAccess { base: expr, .. } => {
            scan_expr(expr, expect_float, image, idx_bounds, out);
        }
        Expr::Cast { expr, ty, .. } => {
            scan_expr(expr, ty.is_float(), image, idx_bounds, out);
        }
        Expr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            scan_expr(cond, false, image, idx_bounds, out);
            scan_expr(then_expr, expect_float, image, idx_bounds, out);
            scan_expr(else_expr, expect_float, image, idx_bounds, out);
        }
        Expr::Call { target, args, .. } => {
            if let CallTarget::Indirect(e) = target {
                scan_expr(e, false, image, idx_bounds, out);
            }
            for a in args {
                scan_expr(a, false, image, idx_bounds, out);
            }
        }
        _ => {}
    }
}

fn rewrite_expr_globals(
    expr: &Expr,
    map: &HashMap<u64, (String, bool, u8, bool)>,
) -> Expr {
    match expr {
        Expr::Load { addr, bits, signed } => {
            if let Some((va, _)) = extract_addr_only(addr) {
                if let Some((name, is_array, _, _)) = map.get(&va) {
                    if *is_array {
                        return Expr::ArrayIndex {
                            base: Box::new(Expr::GlobalSym {
                                name: name.clone(),
                                addr: va,
                            }),
                            index: Box::new(Expr::int(0, 32)),
                            elem_bits: *bits,
                            elem_signed: *signed,
                        };
                    } else {
                        return Expr::GlobalSym {
                            name: name.clone(),
                            addr: va,
                        };
                    }
                }
            }
            Expr::Load {
                addr: Box::new(rewrite_expr_globals(addr, map)),
                bits: *bits,
                signed: *signed,
            }
        }
        Expr::ArrayIndex {
            base,
            index,
            elem_bits,
            elem_signed,
        } => {
            let new_base = if let Some((va, _)) = extract_addr_only(base) {
                if let Some((name, _, _, _)) = map.get(&va) {
                    Expr::GlobalSym {
                        name: name.clone(),
                        addr: va,
                    }
                } else {
                    rewrite_expr_globals(base, map)
                }
            } else {
                rewrite_expr_globals(base, map)
            };
            Expr::ArrayIndex {
                base: Box::new(new_base),
                index: Box::new(rewrite_expr_globals(index, map)),
                elem_bits: *elem_bits,
                elem_signed: *elem_signed,
            }
        }
        Expr::GlobalSym { name, addr } => {
            if let Some((clean, _, _, _)) = map.get(addr) {
                Expr::GlobalSym {
                    name: clean.clone(),
                    addr: *addr,
                }
            } else {
                Expr::GlobalSym {
                    name: sanitize_c_ident(Some(name), *addr, false),
                    addr: *addr,
                }
            }
        }
        Expr::Binary { op, lhs, rhs, bits } => Expr::Binary {
            op: *op,
            lhs: Box::new(rewrite_expr_globals(lhs, map)),
            rhs: Box::new(rewrite_expr_globals(rhs, map)),
            bits: *bits,
        },
        Expr::Compare { op, lhs, rhs } => Expr::Compare {
            op: *op,
            lhs: Box::new(rewrite_expr_globals(lhs, map)),
            rhs: Box::new(rewrite_expr_globals(rhs, map)),
        },
        Expr::Unary { op, expr, bits } => Expr::Unary {
            op: *op,
            expr: Box::new(rewrite_expr_globals(expr, map)),
            bits: *bits,
        },
        Expr::Cast { expr, ty, is_sext } => Expr::Cast {
            expr: Box::new(rewrite_expr_globals(expr, map)),
            ty: ty.clone(),
            is_sext: *is_sext,
        },
        Expr::Ternary {
            cond,
            then_expr,
            else_expr,
            bits,
        } => Expr::Ternary {
            cond: Box::new(rewrite_expr_globals(cond, map)),
            then_expr: Box::new(rewrite_expr_globals(then_expr, map)),
            else_expr: Box::new(rewrite_expr_globals(else_expr, map)),
            bits: *bits,
        },
        Expr::FieldAccess {
            base,
            field,
            is_arrow,
            bits,
            is_float,
        } => Expr::FieldAccess {
            base: Box::new(rewrite_expr_globals(base, map)),
            field: field.clone(),
            is_arrow: *is_arrow,
            bits: *bits,
            is_float: *is_float,
        },
        Expr::Call {
            target,
            args,
            ret_bits,
        } => Expr::Call {
            target: match target {
                CallTarget::Indirect(e) => {
                    CallTarget::Indirect(Box::new(rewrite_expr_globals(e, map)))
                }
                d => d.clone(),
            },
            args: args.iter().map(|a| rewrite_expr_globals(a, map)).collect(),
            ret_bits: *ret_bits,
        },
        Expr::AddrOf(e) => Expr::AddrOf(Box::new(rewrite_expr_globals(e, map))),
        other => other.clone(),
    }
}

fn extract_addr_only(e: &Expr) -> Option<(u64, Option<String>)> {
    match e {
        Expr::GlobalSym { name, addr } if *addr > 0 => Some((*addr, Some(name.clone()))),
        Expr::IntLit { value, .. } if *value > 0 => Some((*value as u64, None)),
        Expr::Cast { expr, .. } => extract_addr_only(expr),
        _ => None,
    }
}

fn extract_data_addr(e: &Expr, image: &BinaryImage) -> Option<(u64, Option<String>)> {
    let (va, name) = extract_addr_only(e)?;
    let sec = image.section_containing(va)?;
    if !is_recoverable_data_section(sec) {
        return None;
    }
    Some((va, name))
}

fn is_recoverable_data_section(sec: &Section) -> bool {
    if sec.executable {
        return false;
    }
    let n = sec.name.as_str();
    if n.contains(".got")
        || n.contains(".plt")
        || n.contains(".dynamic")
        || n.contains(".eh_frame")
        || n.contains(".note")
        || n.contains(".init_array")
        || n.contains(".fini_array")
        || n.contains("__la_symbol_ptr")
        || n.contains("__nl_symbol_ptr")
    {
        return false;
    }
    true
}

fn index_bound_hint(index: &Expr, idx_bounds: &HashMap<crate::ir::VarId, usize>) -> Option<usize> {
    match index {
        Expr::Var { id, .. } => idx_bounds.get(id).copied(),
        Expr::Cast { expr, .. } => index_bound_hint(expr, idx_bounds),
        _ => None,
    }
}

fn infer_array_len(
    image: &BinaryImage,
    sec: &Section,
    va: u64,
    elem_bytes: usize,
    is_float: bool,
    bound_hint: Option<usize>,
    accesses: &BTreeMap<u64, GlobalAccessInfo>,
) -> usize {
    let sec_end = sec.vaddr.saturating_add(sec.size);
    let max_in_sec = ((sec_end.saturating_sub(va)) as usize) / elem_bytes;

    // 1. Trust explicit symbol size when available (e.g. ELF `g_lut` or `CSWTCH.5`).
    if let Some(sym) = image.symbol_at(va) {
        if sym.size >= elem_bytes as u64 {
            let n = (sym.size as usize) / elem_bytes;
            return n.clamp(1, 256);
        }
    }

    // 2. Otherwise bound by the next symbol (including local labels like Mach-O `l_switch_table_*`)
    //    or the next recovered global address in the same section.
    let next_sym_va = image
        .symbols
        .iter()
        .filter(|s| s.addr > va && s.addr < sec_end && !matches!(s.kind, SymbolKind::Section))
        .map(|s| s.addr)
        .min()
        .unwrap_or(sec_end);
    let next_acc_va = accesses
        .keys()
        .copied()
        .find(|&a| a > va && a < sec_end)
        .unwrap_or(sec_end);
    let limit_va = next_sym_va.min(next_acc_va);
    let sym_gap_elems = ((limit_va.saturating_sub(va)) as usize) / elem_bytes;

    // 3. Prefer a tight guard bound hint (e.g. `if (x <= 6)` -> 7 elements) if valid.
    if let Some(h) = bound_hint {
        if h >= 1 && h <= max_in_sec.max(1) && (sym_gap_elems == 0 || h <= sym_gap_elems) {
            return h.min(256);
        }
    }

    let mut len = sym_gap_elems.min(max_in_sec).clamp(1, 64);

    // 4. For float/double tables without explicit size, stop before subnormal/non-finite bytes
    //    (which indicate trailing integer tables or padding in the same section).
    if is_float && !sec.is_nobits && (elem_bytes == 4 || elem_bytes == 8) {
        if let Some(raw) = image.read_bytes(va, len * elem_bytes) {
            let mut valid = 0usize;
            for i in 0..len {
                let c = &raw[i * elem_bytes..(i + 1) * elem_bytes];
                let ok = if elem_bytes == 8 {
                    let bits = u64::from_le_bytes([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]]);
                    let exp = (bits >> 52) & 0x7FF;
                    bits == 0 || (exp > 0 && exp < 0x7FF)
                } else {
                    let bits = u32::from_le_bytes([c[0], c[1], c[2], c[3]]);
                    let exp = (bits >> 23) & 0xFF;
                    bits == 0 || (exp > 0 && exp < 0xFF)
                };
                if !ok {
                    break;
                }
                valid += 1;
            }
            if valid >= 1 {
                len = valid;
            }
        }
    }

    len
}

fn read_scalar_init(
    image: &BinaryImage,
    sec: &Section,
    va: u64,
    bits: u8,
    signed: bool,
    is_float: bool,
) -> GlobalInit {
    if sec.is_nobits {
        return GlobalInit::Zero;
    }
    let bytes = (bits as usize / 8).max(1);
    let Some(b) = image.read_bytes(va, bytes) else {
        return GlobalInit::Zero;
    };
    if is_float {
        if bits == 64 && b.len() >= 8 {
            let v = f64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
            return if v == 0.0 {
                GlobalInit::Zero
            } else {
                GlobalInit::Float(v)
            };
        } else if bits == 32 && b.len() >= 4 {
            let v = f32::from_le_bytes([b[0], b[1], b[2], b[3]]) as f64;
            return if v == 0.0 {
                GlobalInit::Zero
            } else {
                GlobalInit::Float(v)
            };
        }
    }
    let v = decode_int_elem(b, bits, signed);
    if v == 0 {
        GlobalInit::Zero
    } else {
        GlobalInit::Int(v)
    }
}

fn read_array_init(
    image: &BinaryImage,
    sec: &Section,
    va: u64,
    len: usize,
    bits: u8,
    signed: bool,
    is_float: bool,
) -> GlobalInit {
    if sec.is_nobits {
        return GlobalInit::Zero;
    }
    let elem_bytes = (bits as usize / 8).max(1);
    let Some(raw) = image.read_bytes(va, len * elem_bytes) else {
        return GlobalInit::Zero;
    };
    if raw.iter().all(|&x| x == 0) {
        return GlobalInit::Zero;
    }
    if is_float {
        let mut vals = Vec::with_capacity(len);
        for i in 0..len {
            let chunk = &raw[i * elem_bytes..(i + 1) * elem_bytes];
            let v = if bits == 64 {
                f64::from_le_bytes([
                    chunk[0], chunk[1], chunk[2], chunk[3], chunk[4], chunk[5], chunk[6], chunk[7],
                ])
            } else {
                f32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]) as f64
            };
            vals.push(v);
        }
        GlobalInit::FloatArray(vals)
    } else {
        let mut vals = Vec::with_capacity(len);
        for i in 0..len {
            let chunk = &raw[i * elem_bytes..(i + 1) * elem_bytes];
            vals.push(decode_int_elem(chunk, bits, signed));
        }
        GlobalInit::IntArray(vals)
    }
}

fn decode_int_elem(b: &[u8], bits: u8, signed: bool) -> i64 {
    match (bits, signed) {
        (8, true) => b[0] as i8 as i64,
        (8, false) => b[0] as i64,
        (16, true) if b.len() >= 2 => i16::from_le_bytes([b[0], b[1]]) as i64,
        (16, false) if b.len() >= 2 => u16::from_le_bytes([b[0], b[1]]) as i64,
        (32, true) if b.len() >= 4 => i32::from_le_bytes([b[0], b[1], b[2], b[3]]) as i64,
        (32, false) if b.len() >= 4 => u32::from_le_bytes([b[0], b[1], b[2], b[3]]) as i64,
        (64, _) if b.len() >= 8 => i64::from_le_bytes([
            b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
        ]),
        _ => 0,
    }
}

fn expr_is_float(e: &Expr, func: &IrFunction) -> bool {
    match e {
        Expr::FloatLit { .. } => true,
        Expr::Binary { op, .. } => op.is_float(),
        Expr::Cast { ty, .. } => ty.is_float(),
        Expr::Var { id, .. } => func.var_types.get(id).map_or(false, |t| t.is_float()),
        Expr::FieldAccess { is_float, .. } => *is_float,
        _ => false,
    }
}

/// Converts a raw binary symbol name (such as GCC's `CSWTCH.5` or `.rodata`) into a valid C identifier.
pub fn sanitize_c_ident(raw: Option<&str>, addr: u64, is_table: bool) -> String {
    let fallback = || {
        if is_table {
            format!("k_table_{addr:x}")
        } else {
            format!("g_{addr:x}")
        }
    };
    let Some(s) = raw else {
        return fallback();
    };
    let trimmed = s.trim_start_matches('.');
    // Ignore pure section names (`.rodata`, `.data`, `__TEXT,__const`) — synthesize clean address-based name instead.
    if trimmed.is_empty()
        || matches!(
            trimmed,
            "rodata" | "data" | "bss" | "sdata" | "sbss" | "rdata"
        )
        || s.contains(',')
    {
        return fallback();
    }
    let mut clean = String::with_capacity(trimmed.len());
    for ch in trimmed.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            clean.push(ch);
        } else {
            clean.push('_');
        }
    }
    if clean.is_empty() || clean.chars().next().unwrap().is_ascii_digit() {
        clean.insert_str(0, "g_");
    }
    clean
}
