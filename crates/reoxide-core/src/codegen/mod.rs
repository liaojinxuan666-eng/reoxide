pub mod includes;
pub mod naming;

use crate::demangle::TargetLanguage;
use crate::ir::{CallTarget, CType, Expr, GlobalDef, GlobalInit, IrFunction, StructDef, UnOp, VarId};
use crate::structuring::CStmt;
use std::collections::{BTreeSet, HashMap, HashSet};

#[derive(Debug, Clone)]
pub struct EmitOptions {
    pub include_header_comment: bool,
    pub emit_structs: bool,
    pub emit_globals: bool,
    /// Prepend the inferred standard `#include <...>` directives (`<stdio.h>`, `<cstdio>`, ...).
    pub emit_includes: bool,
    /// Emit forward declarations for internal functions called before their definition
    /// (for example when `-O2` places `main` before helpers, or for mutual recursion).
    pub emit_prototypes: bool,
    /// Target source language (`TargetLanguage::C` or `TargetLanguage::Cpp`).
    pub lang: TargetLanguage,
}

impl Default for EmitOptions {
    fn default() -> Self {
        Self {
            include_header_comment: false,
            emit_structs: true,
            emit_globals: true,
            emit_includes: true,
            emit_prototypes: true,
            lang: TargetLanguage::C,
        }
    }
}

/// Metadata for emitting a C++ class/struct member function (`Ret ns::Class::method(...) [const]`).
#[derive(Debug, Clone)]
pub struct CppMethodInfo {
    pub namespaces: Vec<String>,
    pub class_name: String,
    pub qualified_class: String,
    pub method_name: String,
    pub is_const: bool,
}

/// Rewrite rule for calling/defining a demangled C++ internal function.
#[derive(Debug, Clone)]
pub enum CppCalleeRewrite {
    FreeFunc {
        namespaces: Vec<String>,
        short_name: String,
        qualified_name: String,
        param_types: Vec<CType>,
    },
    Method {
        info: CppMethodInfo,
        param_types: Vec<CType>,
    },
}

/// Cross-function C++ symbol/type context passed into emission when `lang == TargetLanguage::Cpp`.
#[derive(Debug, Clone, Default)]
pub struct CppEmitContext {
    /// Raw mangled symbol name -> C++ callee rewrite.
    pub callees: HashMap<String, CppCalleeRewrite>,
    /// Raw mangled symbol name -> inferred return type (used for `void *` -> `T *` `static_cast`).
    pub return_types: HashMap<String, CType>,
    /// Qualified struct/class name -> member method declarations to place inside `struct { ... };`.
    pub class_methods: HashMap<String, Vec<String>>,
}

/// Maps glibc `_FORTIFY_SOURCE` / ISO C99 alias entry points back to the portable libc call.
///
/// Returns the canonical name and the argument indices that must be dropped
/// (e.g. `__printf_chk(flag, fmt, ...)` -> `printf(fmt, ...)`).
pub fn canonical_libc_call(name: &str) -> Option<(&'static str, &'static [usize])> {
    let r: (&'static str, &'static [usize]) = match name {
        "__printf_chk" => ("printf", &[0]),
        "__vprintf_chk" => ("vprintf", &[0]),
        "__fprintf_chk" => ("fprintf", &[1]),
        "__vfprintf_chk" => ("vfprintf", &[1]),
        "__dprintf_chk" => ("dprintf", &[1]),
        "__sprintf_chk" => ("sprintf", &[1, 2]),
        "__vsprintf_chk" => ("vsprintf", &[1, 2]),
        "__snprintf_chk" => ("snprintf", &[2, 3]),
        "__vsnprintf_chk" => ("vsnprintf", &[2, 3]),
        "__memcpy_chk" => ("memcpy", &[3]),
        "__memmove_chk" => ("memmove", &[3]),
        "__mempcpy_chk" => ("mempcpy", &[3]),
        "__memset_chk" => ("memset", &[3]),
        "__strcpy_chk" => ("strcpy", &[2]),
        "__stpcpy_chk" => ("stpcpy", &[2]),
        "__strcat_chk" => ("strcat", &[2]),
        "__strncpy_chk" => ("strncpy", &[3]),
        "__stpncpy_chk" => ("stpncpy", &[3]),
        "__strncat_chk" => ("strncat", &[3]),
        "__fgets_chk" => ("fgets", &[1]),
        "__read_chk" => ("read", &[3]),
        "__isoc99_scanf" | "__isoc23_scanf" => ("scanf", &[]),
        "__isoc99_fscanf" | "__isoc23_fscanf" => ("fscanf", &[]),
        "__isoc99_sscanf" | "__isoc23_sscanf" => ("sscanf", &[]),
        "__isoc99_vscanf" | "__isoc23_vscanf" => ("vscanf", &[]),
        "__isoc99_vfscanf" | "__isoc23_vfscanf" => ("vfscanf", &[]),
        "__isoc99_vsscanf" | "__isoc23_vsscanf" => ("vsscanf", &[]),
        "__isoc23_strtol" => ("strtol", &[]),
        "__isoc23_strtoul" => ("strtoul", &[]),
        "__isoc23_strtoll" => ("strtoll", &[]),
        "__isoc23_strtoull" => ("strtoull", &[]),
        _ => return None,
    };
    Some(r)
}

/// Emits C `static` global variable and `.rodata` constant lookup table definitions (single-file mode).
pub fn emit_global_defs(globals: &[GlobalDef]) -> String {
    emit_global_defs_with_linkage(globals, true)
}

/// Emits external-linkage global variable and `.rodata` table definitions (for multi-file `globals.c`).
pub fn emit_global_defs_external(globals: &[GlobalDef]) -> String {
    emit_global_defs_with_linkage(globals, false)
}

/// Emits `extern` declarations for global variables and `.rodata` tables (for a shared `.h` header).
pub fn emit_global_extern_decls(globals: &[GlobalDef]) -> String {
    let mut out = String::new();
    for g in globals {
        let qual = if g.is_const { "extern const " } else { "extern " };
        let ty_s = g.ty.to_c_type();
        if let Some(len) = g.array_len {
            out.push_str(&format!("{qual}{ty_s} {}[{len}];\n", g.name));
        } else {
            out.push_str(&format!("{qual}{ty_s} {};\n", g.name));
        }
    }
    if !out.is_empty() {
        out.push('\n');
    }
    out
}

fn emit_global_defs_with_linkage(globals: &[GlobalDef], is_static: bool) -> String {
    let mut out = String::new();
    for g in globals {
        let qual = match (is_static, g.is_const) {
            (true, true) => "static const ",
            (true, false) => "static ",
            (false, true) => "const ",
            (false, false) => "",
        };
        let ty_s = g.ty.to_c_type();
        if let Some(len) = g.array_len {
            match &g.init {
                GlobalInit::IntArray(vals) => {
                    let elems: Vec<String> = vals.iter().map(|v| v.to_string()).collect();
                    out.push_str(&format!(
                        "{qual}{ty_s} {}[{len}] = {{{}}};\n",
                        g.name,
                        elems.join(", ")
                    ));
                }
                GlobalInit::FloatArray(vals) => {
                    let bits = g.ty.bit_width();
                    let elems: Vec<String> =
                        vals.iter().map(|&v| format_c_float(v, bits)).collect();
                    out.push_str(&format!(
                        "{qual}{ty_s} {}[{len}] = {{{}}};\n",
                        g.name,
                        elems.join(", ")
                    ));
                }
                _ => {
                    out.push_str(&format!("{qual}{ty_s} {}[{len}];\n", g.name));
                }
            }
        } else {
            match &g.init {
                GlobalInit::Int(v) => {
                    out.push_str(&format!("{qual}{ty_s} {} = {v};\n", g.name));
                }
                GlobalInit::Float(v) => {
                    let fs = format_c_float(*v, g.ty.bit_width());
                    out.push_str(&format!("{qual}{ty_s} {} = {fs};\n", g.name));
                }
                GlobalInit::Zero => {
                    if g.ty.is_float() {
                        let z = format_c_float(0.0, g.ty.bit_width());
                        out.push_str(&format!("{qual}{ty_s} {} = {z};\n", g.name));
                    } else {
                        out.push_str(&format!("{qual}{ty_s} {} = 0;\n", g.name));
                    }
                }
                _ => {
                    out.push_str(&format!("{qual}{ty_s} {};\n", g.name));
                }
            }
        }
    }
    if !out.is_empty() {
        out.push('\n');
    }
    out
}

/// Emits C `typedef struct` definitions with ABI-exact natural alignment and explicit padding only when needed.
pub fn emit_struct_defs(structs: &[StructDef]) -> String {
    emit_struct_defs_for_lang(structs, TargetLanguage::C, &HashMap::new())
}

/// Emits struct definitions tailored for the target language (`typedef struct` in C,
/// `struct Name { ... };` with optional namespaces & member method declarations in C++).
pub fn emit_struct_defs_for_lang(
    structs: &[StructDef],
    lang: TargetLanguage,
    class_methods: &HashMap<String, Vec<String>>,
) -> String {
    let mut out = String::new();
    for s in structs {
        let mut fields_out = String::new();
        let mut cur_off: i64 = 0;
        for f in &s.fields {
            let align = c_type_align(&f.ty) as i64;
            let aligned_cur = if align > 1 {
                (cur_off + align - 1) & !(align - 1)
            } else {
                cur_off
            };
            if f.offset > aligned_cur {
                let gap = f.offset - cur_off;
                fields_out.push_str(&format!("    char _pad_{cur_off:x}[{gap}];\n"));
            }
            let decl = if lang == TargetLanguage::Cpp {
                let raw = f.ty.format_decl(&f.name);
                raw.strip_prefix("struct ").unwrap_or(&raw).to_string()
            } else {
                f.ty.format_decl(&f.name)
            };
            fields_out.push_str(&format!("    {decl};\n"));
            cur_off = f.offset + f.ty.byte_size() as i64;
        }

        match lang {
            TargetLanguage::C => {
                out.push_str(&format!("typedef struct {} {{\n{fields_out}}} {};\n\n", s.name, s.name));
            }
            TargetLanguage::Cpp => {
                let (ns_parts, short_name): (Vec<&str>, &str) = match s.name.rsplit_once("::") {
                    Some((ns, short)) => (ns.split("::").collect(), short),
                    None => (Vec::new(), s.name.as_str()),
                };
                if let Some(methods) = class_methods.get(&s.name) {
                    for mdecl in methods {
                        fields_out.push_str(&format!("    {mdecl};\n"));
                    }
                }
                let struct_block = format!("struct {short_name} {{\n{fields_out}}};\n");
                if ns_parts.is_empty() {
                    out.push_str(&struct_block);
                    out.push('\n');
                } else {
                    out.push_str(&wrap_in_namespaces(&ns_parts, &struct_block));
                    out.push('\n');
                }
            }
        }
    }
    out
}

/// Wraps a C++ declaration or definition block inside nested `namespace foo { ... } // namespace foo`.
pub fn wrap_in_namespaces(namespaces: &[&str], inner: &str) -> String {
    if namespaces.is_empty() {
        return inner.to_string();
    }
    let mut out = String::new();
    for ns in namespaces {
        out.push_str(&format!("namespace {ns} {{\n"));
    }
    out.push('\n');
    out.push_str(inner);
    if !inner.ends_with('\n') {
        out.push('\n');
    }
    out.push('\n');
    for ns in namespaces.iter().rev() {
        out.push_str(&format!("}} // namespace {ns}\n"));
    }
    out
}

fn c_type_align(ty: &CType) -> u64 {
    match ty {
        CType::Ptr { .. } => 8,
        CType::Int { bits, .. } | CType::Float { bits } | CType::Unknown(bits) => {
            (*bits as u64 / 8).clamp(1, 8)
        }
        _ => 1,
    }
}

/// Formats a C function signature (`int foo(int a, int b)`) using the same semantic parameter
/// names as [`emit_c_function`], suitable for both definitions and forward declarations.
pub fn format_c_signature(func: &IrFunction, ast: &[CStmt]) -> String {
    let names = naming::assign_semantic_names(func, ast);
    format_signature_inner(func, &names, TargetLanguage::C, None)
}

/// Formats a function or C++ method signature for the specified target language and context.
pub fn format_signature_with_context(
    func: &IrFunction,
    ast: &[CStmt],
    lang: TargetLanguage,
    cpp_ctx: Option<&CppEmitContext>,
) -> String {
    let names = naming::assign_semantic_names(func, ast);
    format_signature_inner(func, &names, lang, cpp_ctx)
}

/// Formats the in-class member method declaration (`double length() const`, `void scale(double a)`)
/// placed inside a C++ `struct Class { ... };` body.
pub fn format_member_method_decl(
    func: &IrFunction,
    ast: &[CStmt],
    method: &CppMethodInfo,
) -> String {
    let names = naming::assign_semantic_names(func, ast);
    let ret_ty = func.ret_type.to_c_type();
    let params_str = format_param_slice(&func.params[1..], &names, false, TargetLanguage::Cpp);
    let const_suf = if method.is_const { " const" } else { "" };
    if ret_ty.ends_with('*') {
        format!("{ret_ty}{}({params_str}){const_suf}", method.method_name)
    } else {
        format!("{ret_ty} {}({params_str}){const_suf}", method.method_name)
    }
}

fn format_param_slice(
    params: &[crate::ir::ParamInfo],
    names: &HashMap<VarId, String>,
    is_main: bool,
    lang: TargetLanguage,
) -> String {
    if params.is_empty() {
        return match lang {
            TargetLanguage::C => "void".to_string(),
            TargetLanguage::Cpp => String::new(),
        };
    }
    if is_main && params.len() == 1 {
        let p0 = names
            .get(&params[0].id)
            .cloned()
            .unwrap_or_else(|| "argc".to_string());
        return format!("int {p0}, char **argv");
    }
    params
        .iter()
        .enumerate()
        .map(|(idx, p)| {
            let pname = names
                .get(&p.id)
                .cloned()
                .unwrap_or_else(|| format!("arg{idx}"));
            if is_main && params.len() == 2 {
                if idx == 0 {
                    format!("int {pname}")
                } else {
                    format!("char **{pname}")
                }
            } else {
                p.ty.format_decl(&pname)
            }
        })
        .collect::<Vec<_>>()
        .join(", ")
}

fn format_signature_inner(
    func: &IrFunction,
    names: &HashMap<VarId, String>,
    lang: TargetLanguage,
    cpp_ctx: Option<&CppEmitContext>,
) -> String {
    let ret_ty = if func.name == "main" {
        "int".to_string()
    } else {
        func.ret_type.to_c_type()
    };

    if lang == TargetLanguage::Cpp
        && let Some(ctx) = cpp_ctx
        && let Some(rw) = ctx.callees.get(&func.name)
    {
        match rw {
            CppCalleeRewrite::Method { info, .. } => {
                let params_str = if func.params.len() > 1 {
                    format_param_slice(&func.params[1..], names, false, lang)
                } else {
                    String::new()
                };
                let const_suf = if info.is_const { " const" } else { "" };
                let full_name = format!("{}::{}", info.qualified_class, info.method_name);
                return if ret_ty.ends_with('*') {
                    format!("{ret_ty}{full_name}({params_str}){const_suf}")
                } else {
                    format!("{ret_ty} {full_name}({params_str}){const_suf}")
                };
            }
            CppCalleeRewrite::FreeFunc { short_name, .. } => {
                let params_str = format_param_slice(&func.params, names, func.name == "main", lang);
                return if ret_ty.ends_with('*') {
                    format!("{ret_ty}{short_name}({params_str})")
                } else {
                    format!("{ret_ty} {short_name}({params_str})")
                };
            }
        }
    }

    let params_str = format_param_slice(&func.params, names, func.name == "main", lang);
    if ret_ty.ends_with('*') {
        format!("{ret_ty}{}({params_str})", func.name)
    } else {
        format!("{ret_ty} {}({params_str})", func.name)
    }
}

/// Returns `true` if any statement in `ast` assigns to, updates, or takes the address of `target`.
pub fn ast_writes_var(ast: &[CStmt], target: VarId) -> bool {
    for st in ast {
        match st {
            CStmt::Assign { dst, .. }
            | CStmt::CompoundAssign { dst, .. }
            | CStmt::IncDec { dst, .. }
                if *dst == target =>
            {
                return true;
            }
            CStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if ast_writes_var(then_body, target) || ast_writes_var(else_body, target) {
                    return true;
                }
            }
            CStmt::While { body, .. } | CStmt::DoWhile { body, .. } => {
                if ast_writes_var(body, target) {
                    return true;
                }
            }
            CStmt::For {
                init, step, body, ..
            } => {
                if init
                    .as_deref()
                    .is_some_and(|s| ast_writes_var(std::slice::from_ref(s), target))
                    || step
                        .as_deref()
                        .is_some_and(|s| ast_writes_var(std::slice::from_ref(s), target))
                    || ast_writes_var(body, target)
                {
                    return true;
                }
            }
            CStmt::Switch { cases, default, .. } => {
                if cases.iter().any(|(_, b)| ast_writes_var(b, target))
                    || default.as_deref().is_some_and(|d| ast_writes_var(d, target))
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// Collects all direct callee names referenced anywhere in a structured function AST.
pub fn collect_direct_calls(ast: &[CStmt], out: &mut HashSet<String>) {
    for st in ast {
        match st {
            CStmt::Assign { value, .. }
            | CStmt::CompoundAssign { value, .. }
            | CStmt::ExprStmt(value)
            | CStmt::Return(Some(value)) => collect_direct_calls_expr(value, out),
            CStmt::Store { addr, value, .. } => {
                collect_direct_calls_expr(addr, out);
                collect_direct_calls_expr(value, out);
            }
            CStmt::ArrayStore { base, index, value } => {
                collect_direct_calls_expr(base, out);
                collect_direct_calls_expr(index, out);
                collect_direct_calls_expr(value, out);
            }
            CStmt::FieldStore { base, value, .. } => {
                collect_direct_calls_expr(base, out);
                collect_direct_calls_expr(value, out);
            }
            CStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_direct_calls_expr(cond, out);
                collect_direct_calls(then_body, out);
                collect_direct_calls(else_body, out);
            }
            CStmt::While { cond, body } | CStmt::DoWhile { body, cond } => {
                collect_direct_calls_expr(cond, out);
                collect_direct_calls(body, out);
            }
            CStmt::For {
                init,
                cond,
                step,
                body,
            } => {
                if let Some(i_st) = init {
                    collect_direct_calls(std::slice::from_ref(i_st), out);
                }
                collect_direct_calls_expr(cond, out);
                if let Some(s_st) = step {
                    collect_direct_calls(std::slice::from_ref(s_st), out);
                }
                collect_direct_calls(body, out);
            }
            CStmt::Switch {
                expr,
                cases,
                default,
            } => {
                collect_direct_calls_expr(expr, out);
                for (_, b) in cases {
                    collect_direct_calls(b, out);
                }
                if let Some(d) = default {
                    collect_direct_calls(d, out);
                }
            }
            _ => {}
        }
    }
}

fn collect_direct_calls_expr(e: &Expr, out: &mut HashSet<String>) {
    match e {
        Expr::Call { target, args, .. } => {
            if let CallTarget::Direct { name: Some(n), .. } = target {
                out.insert(n.clone());
            } else if let CallTarget::Indirect(inner) = target {
                collect_direct_calls_expr(inner, out);
            }
            for a in args {
                collect_direct_calls_expr(a, out);
            }
        }
        Expr::AddrOf(x)
        | Expr::Load { addr: x, .. }
        | Expr::Unary { expr: x, .. }
        | Expr::Cast { expr: x, .. }
        | Expr::FieldAccess { base: x, .. } => collect_direct_calls_expr(x, out),
        Expr::ArrayIndex { base, index, .. } => {
            collect_direct_calls_expr(base, out);
            collect_direct_calls_expr(index, out);
        }
        Expr::Binary { lhs, rhs, .. } | Expr::Compare { lhs, rhs, .. } => {
            collect_direct_calls_expr(lhs, out);
            collect_direct_calls_expr(rhs, out);
        }
        Expr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            collect_direct_calls_expr(cond, out);
            collect_direct_calls_expr(then_expr, out);
            collect_direct_calls_expr(else_expr, out);
        }
        _ => {}
    }
}

/// Emits clean, compilable, idiomatic C (or C++) source code from a structured function AST.
pub fn emit_c_function(func: &IrFunction, ast: &[CStmt], opts: &EmitOptions) -> String {
    emit_c_function_with_context(func, ast, opts, None)
}

/// Like [`emit_c_function`], with optional cross-function C++ context for namespaces, overloads,
/// member methods, and `void *` -> `T *` casts.
pub fn emit_c_function_with_context(
    func: &IrFunction,
    ast: &[CStmt],
    opts: &EmitOptions,
    cpp_ctx: Option<&CppEmitContext>,
) -> String {
    let mut names = naming::assign_semantic_names(func, ast);
    let param_set: HashSet<VarId> = func.params.iter().map(|p| p.id).collect();

    let is_cpp = opts.lang == TargetLanguage::Cpp;
    let fn_rewrite = if is_cpp {
        cpp_ctx.and_then(|c| c.callees.get(&func.name))
    } else {
        None
    };

    // For C++ member methods, bind parameter 0 to `this`.
    if matches!(fn_rewrite, Some(CppCalleeRewrite::Method { .. })) && !func.params.is_empty() {
        names.insert(func.params[0].id, "this".to_string());
    }

    // Detect contiguous stack arrays whose base address is taken (`int nums[5] = {5, 1, 4, 2, 3};`).
    let stack_arrays = detect_stack_arrays(ast, func);
    let mut array_member_slots: HashSet<VarId> = HashSet::new();
    let mut array_by_base: HashMap<VarId, StackArray> = HashMap::new();
    let mut array_slot_index: HashMap<VarId, (String, usize)> = HashMap::new();
    for arr in stack_arrays {
        for (i, &s) in arr.slots.iter().enumerate() {
            array_member_slots.insert(s);
            array_slot_index.insert(s, (arr.name.clone(), i));
        }
        array_by_base.insert(arr.base_slot, arr);
    }

    // Collect all local variables referenced in the AST (excluding params and synthesized stack array slots).
    let mut all_locals: Vec<VarId> = Vec::new();
    let mut seen_locals: BTreeSet<VarId> = BTreeSet::new();
    collect_locals_in_stmts(ast, &param_set, &mut all_locals, &mut seen_locals);
    all_locals.retain(|v| !array_member_slots.contains(v));

    // Determine which locals can be declared inline (`for (int i = ...)` or block-scoped `int tmp = ...`).
    let mut for_scoped_vars: HashSet<VarId> = HashSet::new();
    let mut inline_block_vars: HashSet<VarId> = HashSet::new();
    classify_local_declarations(
        ast,
        &all_locals,
        &mut for_scoped_vars,
        &mut inline_block_vars,
    );

    let hoisted_locals: Vec<VarId> = all_locals
        .iter()
        .copied()
        .filter(|v| !for_scoped_vars.contains(v) && !inline_block_vars.contains(v))
        .collect();

    let mut prefix = String::new();
    if opts.emit_structs && !func.structs.is_empty() {
        let empty_methods = HashMap::new();
        let methods = cpp_ctx
            .map(|c| &c.class_methods)
            .unwrap_or(&empty_methods);
        prefix.push_str(&emit_struct_defs_for_lang(&func.structs, opts.lang, methods));
    }
    if opts.emit_globals && !func.globals.is_empty() {
        prefix.push_str(&emit_global_defs(&func.globals));
    }

    let mut fn_out = String::new();
    if opts.include_header_comment {
        let display = crate::demangle::demangle_display(&func.name);
        fn_out.push_str(&format!(
            "// Function: {display} @ {:#x} ({})\n",
            func.addr, func.arch
        ));
    }

    // Function signature
    let sig = format_signature_inner(func, &names, opts.lang, cpp_ctx);
    fn_out.push_str(&format!("{sig} {{\n"));

    // Standard C/C++ `main` only permits 0 or 2 arguments; silence `-Wunused-parameter` when one is unused.
    if func.name == "main" {
        if func.params.len() == 1 {
            fn_out.push_str("    (void)argv;\n");
        } else if func.params.len() == 2 {
            let mut used_in_body: Vec<VarId> = Vec::new();
            let mut seen_used: BTreeSet<VarId> = BTreeSet::new();
            let empty_params: HashSet<VarId> = HashSet::new();
            collect_locals_in_stmts(ast, &empty_params, &mut used_in_body, &mut seen_used);
            for p in &func.params {
                if !seen_used.contains(&p.id)
                    && let Some(pname) = names.get(&p.id)
                {
                    fn_out.push_str(&format!("    (void){pname};\n"));
                }
            }
        }
    }

    let mut declared: HashSet<VarId> = param_set;
    // Emit only truly hoisted local declarations.
    for v in &hoisted_locals {
        let ty = var_c_type(*v, func);
        let vname = names.get(v).cloned().unwrap_or_else(|| v.to_string());
        fn_out.push_str(&format!("    {};\n", ty.format_decl(&vname)));
        declared.insert(*v);
    }

    let mut emitter = Emitter {
        func,
        names: &names,
        for_scoped_vars: &for_scoped_vars,
        inline_block_vars: &inline_block_vars,
        array_by_base: &array_by_base,
        array_member_slots: &array_member_slots,
        array_slot_index: &array_slot_index,
        array_init_consumed: HashSet::new(),
        emitted_arrays: HashSet::new(),
        declared,
        lang: opts.lang,
        cpp_ctx,
        out: fn_out,
    };

    emitter.emit_stmts(ast, 1, true);
    emitter.out.push_str("}\n");

    let body = if let Some(CppCalleeRewrite::FreeFunc { namespaces, .. }) = fn_rewrite
        && !namespaces.is_empty()
    {
        let ns_refs: Vec<&str> = namespaces.iter().map(String::as_str).collect();
        wrap_in_namespaces(&ns_refs, &emitter.out)
    } else {
        emitter.out
    };

    let full = format!("{prefix}{body}");
    if opts.emit_includes {
        includes::prepend_includes_for_lang(&full, opts.lang)
    } else {
        full
    }
}

#[derive(Clone)]
struct StackArray {
    base_slot: VarId,
    slots: Vec<VarId>,
    elem_ty: CType,
    name: String,
    init_exprs: Vec<Expr>,
}

struct Emitter<'a> {
    func: &'a IrFunction,
    names: &'a HashMap<VarId, String>,
    for_scoped_vars: &'a HashSet<VarId>,
    inline_block_vars: &'a HashSet<VarId>,
    array_by_base: &'a HashMap<VarId, StackArray>,
    array_member_slots: &'a HashSet<VarId>,
    array_slot_index: &'a HashMap<VarId, (String, usize)>,
    array_init_consumed: HashSet<VarId>,
    emitted_arrays: HashSet<VarId>,
    declared: HashSet<VarId>,
    lang: TargetLanguage,
    cpp_ctx: Option<&'a CppEmitContext>,
    out: String,
}

impl<'a> Emitter<'a> {
    fn is_cpp(&self) -> bool {
        self.lang == TargetLanguage::Cpp
    }

    fn call_returns_void_ptr(&self, expr: &Expr) -> bool {
        let Expr::Call {
            target: CallTarget::Direct { name: Some(n), .. },
            ..
        } = expr
        else {
            return false;
        };
        if let Some(sig) = crate::ir::abi::lookup_stdlib_signature(n) {
            return matches!(sig.ret, CType::Ptr { ref inner, .. } if matches!(inner.as_ref(), CType::Void));
        }
        if let Some(ctx) = self.cpp_ctx
            && let Some(ret) = ctx.return_types.get(n)
        {
            return matches!(ret, CType::Ptr { inner, .. } if matches!(inner.as_ref(), CType::Void));
        }
        false
    }

    fn maybe_cpp_ptr_cast(&self, rhs: String, expected: &CType, expr: &Expr) -> String {
        if !self.is_cpp() {
            return rhs;
        }
        let CType::Ptr { inner, .. } = expected else {
            return rhs;
        };
        if matches!(inner.as_ref(), CType::Void) {
            return rhs;
        }
        let is_void_ptr_var = matches!(expr, Expr::Var { id, .. } if matches!(
            self.func.var_types.get(id),
            Some(CType::Ptr { inner: vi, .. }) if matches!(vi.as_ref(), CType::Void)
        ));
        if self.call_returns_void_ptr(expr) || is_void_ptr_var {
            return format!("static_cast<{}>({rhs})", expected.to_c_type());
        }
        rhs
    }

    fn indent(&mut self, level: usize) {
        for _ in 0..level {
            self.out.push_str("    ");
        }
    }

    fn var_name(&self, v: VarId) -> String {
        if let Some((arr_name, idx)) = self.array_slot_index.get(&v) {
            return format!("{arr_name}[{idx}]");
        }
        self.names
            .get(&v)
            .cloned()
            .unwrap_or_else(|| v.to_string())
    }

    fn emit_stmts(&mut self, stmts: &[CStmt], level: usize, is_top_level: bool) {
        for st in stmts {
            self.emit_stmt(st, level, is_top_level);
        }
    }

    fn emit_stmt(&mut self, st: &CStmt, level: usize, is_top_level: bool) {
        match st {
            CStmt::Assign { dst, value } => {
                // Handle synthesized stack array declarations (consume only first init per slot).
                if is_top_level
                    && self.array_member_slots.contains(dst)
                    && self.array_init_consumed.insert(*dst)
                {
                    if let Some(arr) = self.array_by_base.get(dst) {
                        if self.emitted_arrays.insert(*dst) {
                            self.indent(level);
                            let is_fp = arr.elem_ty.is_float();
                            let inits: Vec<String> = arr
                                .init_exprs
                                .iter()
                                .map(|e| self.format_expr_ctx(e, 0, is_fp))
                                .collect();
                            self.out.push_str(&format!(
                                "{} {}[{}] = {{{}}};\n",
                                arr.elem_ty.to_c_type(),
                                arr.name,
                                arr.slots.len(),
                                inits.join(", ")
                            ));
                        }
                    }
                    return;
                }

                self.indent(level);
                let vname = self.var_name(*dst);
                let dst_ty = var_c_type(*dst, self.func);
                let dst_is_fp = dst_ty.is_float();
                let rhs = self.maybe_cpp_ptr_cast(
                    self.format_expr_ctx(value, 0, dst_is_fp),
                    &dst_ty,
                    value,
                );
                if self.inline_block_vars.contains(dst) && self.declared.insert(*dst) {
                    self.out
                        .push_str(&format!("{} = {rhs};\n", dst_ty.format_decl(&vname)));
                } else {
                    self.out.push_str(&format!("{vname} = {rhs};\n"));
                }
            }
            CStmt::CompoundAssign { dst, op, value } => {
                self.indent(level);
                let vname = self.var_name(*dst);
                let dst_is_fp = op.is_float() || var_c_type(*dst, self.func).is_float();
                let rhs = self.format_expr_ctx(value, 0, dst_is_fp);
                self.out
                    .push_str(&format!("{vname} {}= {rhs};\n", op.c_symbol()));
            }
            CStmt::IncDec { dst, is_inc } => {
                self.indent(level);
                let vname = self.var_name(*dst);
                let op = if *is_inc { "++" } else { "--" };
                self.out.push_str(&format!("{vname}{op};\n"));
            }
            CStmt::Store { addr, bits, value } => {
                self.indent(level);
                if let Expr::AddrOf(inner) = addr {
                    if let Expr::GlobalSym { name, .. } = inner.as_ref() {
                        let is_fp = self
                            .func
                            .globals
                            .iter()
                            .find(|g| g.name == *name)
                            .map(|g| g.ty.is_float())
                            .unwrap_or(false);
                        if let Expr::Binary {
                            op: bop,
                            lhs,
                            rhs,
                            ..
                        } = value
                        {
                            let self_lhs = matches!(
                                lhs.as_ref(),
                                Expr::GlobalSym { name: gn, .. } if gn == name
                            );
                            let self_rhs = matches!(
                                rhs.as_ref(),
                                Expr::GlobalSym { name: gn, .. } if gn == name
                            );
                            if self_lhs {
                                if matches!(bop, crate::ir::BinOp::Add)
                                    && matches!(rhs.as_ref(), Expr::IntLit { value: 1, .. })
                                {
                                    self.out.push_str(&format!("{name}++;\n"));
                                    return;
                                }
                                if matches!(bop, crate::ir::BinOp::Sub)
                                    && matches!(rhs.as_ref(), Expr::IntLit { value: 1, .. })
                                {
                                    self.out.push_str(&format!("{name}--;\n"));
                                    return;
                                }
                                let r = self.format_expr_ctx(rhs, 0, is_fp || bop.is_float());
                                self.out.push_str(&format!("{name} {}= {r};\n", bop.c_symbol()));
                                return;
                            }
                            if self_rhs && bop.is_commutative() {
                                if matches!(bop, crate::ir::BinOp::Add)
                                    && matches!(lhs.as_ref(), Expr::IntLit { value: 1, .. })
                                {
                                    self.out.push_str(&format!("{name}++;\n"));
                                    return;
                                }
                                let l = self.format_expr_ctx(lhs, 0, is_fp || bop.is_float());
                                self.out.push_str(&format!("{name} {}= {l};\n", bop.c_symbol()));
                                return;
                            }
                        }
                        let rhs = self.format_expr_ctx(value, 0, is_fp);
                        self.out.push_str(&format!("{name} = {rhs};\n"));
                        return;
                    }
                }
                let rhs = self.format_expr(value, 0);
                if let Expr::Var { id, .. } = addr {
                    if self.func.var_types.get(id).map_or(false, |t| t.is_pointer()) {
                        let pname = self.var_name(*id);
                        self.out.push_str(&format!("*{pname} = {rhs};\n"));
                        return;
                    }
                }
                let ty = CType::Int {
                    bits: *bits,
                    signed: true,
                };
                let addr_s = self.format_expr(addr, 14);
                self.out
                    .push_str(&format!("*({} *){addr_s} = {rhs};\n", ty.to_c_type()));
            }
            CStmt::ArrayStore { base, index, value } => {
                self.indent(level);
                let b = self.format_expr(base, 15);
                let idx = self.format_expr(index, 0);
                let val = self.format_expr(value, 0);
                self.out.push_str(&format!("{b}[{idx}] = {val};\n"));
            }
            CStmt::FieldStore {
                base,
                field,
                is_arrow,
                value,
            } => {
                self.indent(level);
                let b = self.format_expr(base, 15);
                let op = if *is_arrow { "->" } else { "." };
                if let Expr::Binary {
                    op: bop,
                    lhs,
                    rhs,
                    ..
                } = value
                {
                    let is_self_lhs = matches!(
                        lhs.as_ref(),
                        Expr::FieldAccess { base: fb, field: ff, .. }
                            if fb.as_ref() == base && ff == field
                    );
                    let is_self_rhs = matches!(
                        rhs.as_ref(),
                        Expr::FieldAccess { base: fb, field: ff, .. }
                            if fb.as_ref() == base && ff == field
                    );
                    if is_self_lhs {
                        let r = self.format_expr(rhs, 0);
                        self.out
                            .push_str(&format!("{b}{op}{field} {}= {r};\n", bop.c_symbol()));
                        return;
                    }
                    if is_self_rhs && bop.is_commutative() {
                        let l = self.format_expr(lhs, 0);
                        self.out
                            .push_str(&format!("{b}{op}{field} {}= {l};\n", bop.c_symbol()));
                        return;
                    }
                }
                let val = self.format_expr(value, 0);
                self.out.push_str(&format!("{b}{op}{field} = {val};\n"));
            }
            CStmt::ExprStmt(e) => {
                self.indent(level);
                let s = self.format_expr(e, 0);
                self.out.push_str(&format!("{s};\n"));
            }
            CStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                self.indent(level);
                self.emit_if_chain(cond, then_body, else_body, level);
            }
            CStmt::While { cond, body } => {
                self.indent(level);
                let c = self.format_cond(cond);
                self.out.push_str(&format!("while ({c}) {{\n"));
                self.emit_stmts(body, level + 1, false);
                self.indent(level);
                self.out.push_str("}\n");
            }
            CStmt::DoWhile { body, cond } => {
                self.indent(level);
                self.out.push_str("do {\n");
                self.emit_stmts(body, level + 1, false);
                self.indent(level);
                let c = self.format_cond(cond);
                self.out.push_str(&format!("}} while ({c});\n"));
            }
            CStmt::For {
                init,
                cond,
                step,
                body,
            } => {
                self.indent(level);
                let init_s = match init {
                    Some(st) => self.format_for_init(st),
                    None => String::new(),
                };
                let cond_s = self.format_cond(cond);
                let step_s = match step {
                    Some(st) => self.format_for_step(st),
                    None => String::new(),
                };
                self.out
                    .push_str(&format!("for ({init_s}; {cond_s}; {step_s}) {{\n"));
                self.emit_stmts(body, level + 1, false);
                self.indent(level);
                self.out.push_str("}\n");
            }
            CStmt::Switch {
                expr,
                cases,
                default,
            } => {
                self.indent(level);
                let e = self.format_expr(expr, 0);
                self.out.push_str(&format!("switch ({e}) {{\n"));
                for (vals, body) in cases {
                    for v in vals {
                        self.indent(level);
                        self.out.push_str(&format!("case {v}:\n"));
                    }
                    self.emit_stmts(body, level + 1, false);
                    if !crate::structuring::body_always_exits(body) {
                        self.indent(level + 1);
                        self.out.push_str("break;\n");
                    }
                }
                if let Some(def) = default {
                    self.indent(level);
                    self.out.push_str("default:\n");
                    self.emit_stmts(def, level + 1, false);
                    if !crate::structuring::body_always_exits(def) {
                        self.indent(level + 1);
                        self.out.push_str("break;\n");
                    }
                }
                self.indent(level);
                self.out.push_str("}\n");
            }
            CStmt::Break => {
                self.indent(level);
                self.out.push_str("break;\n");
            }
            CStmt::Continue => {
                self.indent(level);
                self.out.push_str("continue;\n");
            }
            CStmt::Return(opt) => {
                self.indent(level);
                match opt {
                    Some(e) => {
                        let s = self.maybe_cpp_ptr_cast(
                            self.format_expr(e, 0),
                            &self.func.ret_type,
                            e,
                        );
                        self.out.push_str(&format!("return {s};\n"));
                    }
                    None => self.out.push_str("return;\n"),
                }
            }
            CStmt::Label(addr) => {
                self.out.push_str(&format!("L_{addr:x}:\n"));
            }
            CStmt::Goto(addr) => {
                self.indent(level);
                self.out.push_str(&format!("goto L_{addr:x};\n"));
            }
        }
    }

    fn emit_if_chain(
        &mut self,
        cond: &Expr,
        then_body: &[CStmt],
        else_body: &[CStmt],
        level: usize,
    ) {
        let c = self.format_cond(cond);
        self.out.push_str(&format!("if ({c}) {{\n"));
        self.emit_stmts(then_body, level + 1, false);
        if else_body.is_empty() {
            self.indent(level);
            self.out.push_str("}\n");
        } else if else_body.len() == 1 {
            if let CStmt::If {
                cond: ec,
                then_body: et,
                else_body: ee,
            } = &else_body[0]
            {
                self.indent(level);
                self.out.push_str("} else ");
                self.emit_if_chain(ec, et, ee, level);
                return;
            }
            self.indent(level);
            self.out.push_str("} else {\n");
            self.emit_stmts(else_body, level + 1, false);
            self.indent(level);
            self.out.push_str("}\n");
        } else {
            self.indent(level);
            self.out.push_str("} else {\n");
            self.emit_stmts(else_body, level + 1, false);
            self.indent(level);
            self.out.push_str("}\n");
        }
    }

    fn format_for_init(&mut self, st: &CStmt) -> String {
        if let CStmt::Assign { dst, value } = st {
            let vname = self.var_name(*dst);
            let rhs = self.format_expr(value, 0);
            if self.for_scoped_vars.contains(dst) && self.declared.insert(*dst) {
                let ty = var_c_type(*dst, self.func);
                return format!("{} = {rhs}", ty.format_decl(&vname));
            }
            return format!("{vname} = {rhs}");
        }
        String::new()
    }

    fn format_for_step(&self, st: &CStmt) -> String {
        match st {
            CStmt::IncDec { dst, is_inc } => {
                let vname = self.var_name(*dst);
                if *is_inc {
                    format!("{vname}++")
                } else {
                    format!("{vname}--")
                }
            }
            CStmt::CompoundAssign { dst, op, value } => {
                let vname = self.var_name(*dst);
                let rhs = self.format_expr(value, 0);
                format!("{vname} {}= {rhs}", op.c_symbol())
            }
            CStmt::Assign { dst, value } => {
                let vname = self.var_name(*dst);
                let rhs = self.format_expr(value, 0);
                format!("{vname} = {rhs}")
            }
            _ => String::new(),
        }
    }

    fn format_cond(&self, cond: &Expr) -> String {
        if let Expr::Compare { op, lhs, rhs } = cond {
            if is_char_expr(lhs) {
                if let Expr::IntLit { value, .. } = rhs.as_ref() {
                    if *value == 0 {
                        let l = self.format_expr(lhs, 9);
                        return format!("{l} {} '\\0'", op.c_symbol());
                    }
                    if (*value >= 0x20 && *value <= 0x7E)
                        && (*value as u8 != b'\'' && *value as u8 != b'\\')
                    {
                        let l = self.format_expr(lhs, 9);
                        return format!("{l} {} '{}'", op.c_symbol(), *value as u8 as char);
                    }
                }
            }
            // Format pointer null check cleanly as `head != NULL` (C) / `head != nullptr` (C++)!
            if matches!(op, crate::ir::CmpOp::Eq | crate::ir::CmpOp::Ne)
                && self.is_pointer_expr(lhs)
                && matches!(rhs.as_ref(), Expr::IntLit { value: 0, .. })
            {
                let l = self.format_expr(lhs, 9);
                let null_lit = if self.is_cpp() { "nullptr" } else { "NULL" };
                return format!("{l} {} {null_lit}", op.c_symbol());
            }
        }
        self.format_expr(cond, 0)
    }

    fn is_pointer_expr(&self, e: &Expr) -> bool {
        match e {
            Expr::Var { id, .. } => self
                .func
                .var_types
                .get(id)
                .map_or(false, |t| t.is_pointer()),
            Expr::FieldAccess { field, .. } => field == "next",
            _ => false,
        }
    }

    fn format_expr(&self, expr: &Expr, parent_prec: u8) -> String {
        self.format_expr_ctx(expr, parent_prec, false)
    }

    fn format_expr_ctx(&self, expr: &Expr, parent_prec: u8, expect_float: bool) -> String {
        match expr {
            Expr::Var { id, .. } => self.var_name(*id),
            Expr::IntLit { value, .. } => format!("{value}"),
            Expr::FloatLit { value, bits } => format_c_float(*value, *bits),
            Expr::StringLit(s) => format_c_string(s),
            Expr::GlobalSym { name, .. } => name.clone(),
            Expr::AddrOf(inner) => {
                if let Expr::Var { id, .. } = inner.as_ref() {
                    if let Some(arr) = self.array_by_base.get(id) {
                        return arr.name.clone();
                    }
                }
                let s = self.format_expr(inner, 14);
                let out = format!("&{s}");
                wrap_if(out, 14, parent_prec)
            }
            Expr::Load { addr, bits, signed } => {
                if let Expr::Var { id, .. } = addr.as_ref() {
                    if self.func.var_types.get(id).map_or(false, |t| t.is_pointer()) {
                        let out = format!("*{}", self.var_name(*id));
                        return wrap_if(out, 14, parent_prec);
                    }
                }
                let ty = if expect_float && (*bits == 32 || *bits == 64) {
                    CType::Float { bits: *bits }
                } else {
                    CType::Int {
                        bits: *bits,
                        signed: *signed,
                    }
                };
                let a = self.format_expr(addr, 14);
                let prefix = if expect_float { "const " } else { "" };
                let out = format!("*({prefix}{} *){a}", ty.to_c_type());
                wrap_if(out, 14, parent_prec)
            }
            Expr::ArrayIndex {
                base,
                index,
                elem_bits,
                elem_signed,
            } => {
                let idx = self.format_expr(index, 0);
                if let Expr::IntLit { value, .. } = base.as_ref() {
                    let ty = if expect_float && (*elem_bits == 32 || *elem_bits == 64) {
                        CType::Float { bits: *elem_bits }
                    } else {
                        CType::Int {
                            bits: *elem_bits,
                            signed: *elem_signed,
                        }
                    };
                    return format!("((const {} *){:#x})[{idx}]", ty.to_c_type(), *value as u64);
                }
                let b = self.format_expr(base, 15);
                format!("{b}[{idx}]")
            }
            Expr::FieldAccess {
                base,
                field,
                is_arrow,
                ..
            } => {
                let b = self.format_expr(base, 15);
                let op = if *is_arrow { "->" } else { "." };
                format!("{b}{op}{field}")
            }
            Expr::Unary { op, expr, .. } => {
                let sym = match op {
                    UnOp::Neg => "-",
                    UnOp::BitNot => "~",
                    UnOp::LogNot => "!",
                };
                let inner = self.format_expr_ctx(expr, 14, expect_float);
                let out = format!("{sym}{inner}");
                wrap_if(out, 14, parent_prec)
            }
            Expr::Binary { op, lhs, rhs, .. } => {
                let prec = op.precedence();
                let is_fp = op.is_float();
                let is_bit_or_shift = matches!(
                    op,
                    crate::ir::BinOp::Shl
                        | crate::ir::BinOp::Shr
                        | crate::ir::BinOp::Sar
                        | crate::ir::BinOp::BitAnd
                        | crate::ir::BinOp::BitOr
                        | crate::ir::BinOp::BitXor
                );
                let l_prec = if is_bit_or_shift { prec.max(13) } else { prec };
                let l = self.format_expr_ctx(lhs, l_prec, is_fp);
                let r_prec = if is_bit_or_shift {
                    prec.max(13)
                } else if op.is_commutative() {
                    prec
                } else {
                    prec + 1
                };
                let r = self.format_expr_ctx(rhs, r_prec, is_fp);
                let out = format!("{l} {} {r}", op.c_symbol());
                wrap_if(out, prec, parent_prec)
            }
            Expr::Compare { op, lhs, rhs } => {
                let prec = match op {
                    crate::ir::CmpOp::Eq | crate::ir::CmpOp::Ne => 9,
                    _ => 10,
                };
                let l = self.format_expr(lhs, prec + 1);
                let r = if is_char_expr(lhs) {
                    if let Expr::IntLit { value: 0, .. } = rhs.as_ref() {
                        "'\\0'".to_string()
                    } else if let Expr::IntLit { value, .. } = rhs.as_ref() {
                        if *value >= 0x20 && *value <= 0x7E && *value as u8 != b'\'' && *value as u8 != b'\\' {
                            format!("'{}'", *value as u8 as char)
                        } else {
                            self.format_expr(rhs, prec + 1)
                        }
                    } else {
                        self.format_expr(rhs, prec + 1)
                    }
                } else {
                    self.format_expr(rhs, prec + 1)
                };
                let out = format!("{l} {} {r}", op.c_symbol());
                wrap_if(out, prec, parent_prec)
            }
            Expr::Cast { expr, ty, .. } => {
                // Omit noisy widening casts like `(long)i` or `(int)c` when C implicitly promotes!
                if !ty.is_pointer() && matches!(expr.as_ref(), Expr::Var { .. } | Expr::ArrayIndex { .. }) {
                    if ty.bit_width() >= expr.bits() && ty.is_signed() {
                        return self.format_expr_ctx(expr, parent_prec, ty.is_float());
                    }
                }
                let inner = self.format_expr(expr, 14);
                let out = format!("({}){inner}", ty.to_c_type());
                wrap_if(out, 14, parent_prec)
            }
            Expr::Ternary {
                cond,
                then_expr,
                else_expr,
                ..
            } => {
                let c = self.format_expr(cond, 4);
                let t = self.format_expr_ctx(then_expr, 3, expect_float);
                let e = self.format_expr_ctx(else_expr, 3, expect_float);
                let out = format!("{c} ? {t} : {e}");
                wrap_if(out, 3, parent_prec)
            }
            Expr::Call { target, args, .. } => {
                if self.is_cpp()
                    && let CallTarget::Direct { name: Some(n), .. } = target
                {
                    // C++ runtime allocation / deallocation calls.
                    match n.as_str() {
                        "_Znwm" | "_Znwj" | "??2@YAPEAX_K@Z" if !args.is_empty() => {
                            return format!("::operator new({})", self.format_expr(&args[0], 0));
                        }
                        "_Znam" | "_Znaj" | "??_U@YAPEAX_K@Z" if !args.is_empty() => {
                            return format!("::operator new[]({})", self.format_expr(&args[0], 0));
                        }
                        "_ZdlPv" | "_ZdlPvm" | "??3@YAXPEAX@Z" | "??3@YAXPEAX_K@Z"
                            if !args.is_empty() =>
                        {
                            return format!(
                                "::operator delete({})",
                                self.format_expr(&args[0], 0)
                            );
                        }
                        "_ZdaPv" | "_ZdaPvm" | "??_V@YAXPEAX@Z" | "??_V@YAXPEAX_K@Z"
                            if !args.is_empty() =>
                        {
                            return format!(
                                "::operator delete[]({})",
                                self.format_expr(&args[0], 0)
                            );
                        }
                        _ => {}
                    }
                    if let Some(rw) = self.cpp_ctx.and_then(|c| c.callees.get(n)) {
                        match rw {
                            CppCalleeRewrite::Method { info, param_types } if !args.is_empty() => {
                                let recv = self.format_cpp_arg(&args[0], param_types.first());
                                let rest: Vec<String> = args[1..]
                                    .iter()
                                    .enumerate()
                                    .map(|(i, a)| {
                                        self.format_cpp_arg(a, param_types.get(i + 1))
                                    })
                                    .collect();
                                return format!("{recv}->{}({})", info.method_name, rest.join(", "));
                            }
                            CppCalleeRewrite::FreeFunc {
                                qualified_name,
                                param_types,
                                ..
                            } => {
                                let args_s: Vec<String> = args
                                    .iter()
                                    .enumerate()
                                    .map(|(i, a)| self.format_cpp_arg(a, param_types.get(i)))
                                    .collect();
                                return format!("{qualified_name}({})", args_s.join(", "));
                            }
                            _ => {}
                        }
                    }
                }
                let mut dropped: &[usize] = &[];
                let callee = match target {
                    CallTarget::Direct { addr, name } => match name {
                        Some(n) => match canonical_libc_call(n) {
                            // Only rewrite when the recovered arity covers every dropped slot.
                            Some((canon, drop))
                                if drop.iter().all(|&d| d < args.len()) =>
                            {
                                dropped = drop;
                                canon.to_string()
                            }
                            _ => n.clone(),
                        },
                        None => format!("sub_{addr:x}"),
                    },
                    CallTarget::Indirect(e) => format!("(*{})", self.format_expr(e, 0)),
                };
                let stdlib_params = match target {
                    CallTarget::Direct { name: Some(n), .. } if self.is_cpp() => {
                        crate::ir::abi::lookup_stdlib_signature(n).map(|s| s.params)
                    }
                    _ => None,
                };
                let args_s: Vec<String> = args
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| !dropped.contains(i))
                    .map(|(i, a)| {
                        if self.is_cpp() {
                            let expected = stdlib_params.as_ref().and_then(|ps| ps.get(i));
                            self.format_cpp_arg(a, expected)
                        } else {
                            self.format_expr(a, 0)
                        }
                    })
                    .collect();
                format!("{callee}({})", args_s.join(", "))
            }
            Expr::FlagCond(_) => "0".into(),
        }
    }

    fn format_cpp_arg(&self, arg: &Expr, expected: Option<&CType>) -> String {
        let s = self.format_expr(arg, 0);
        let Some(exp @ CType::Ptr { inner, .. }) = expected else {
            return s;
        };
        if matches!(inner.as_ref(), CType::Void) {
            return s;
        }
        // Stack arrays (e.g. `double nums[2]` backing a stack-allocated `Vec2`) or mismatched
        // pointers passed to a `Struct *` parameter need `reinterpret_cast` in C++.
        if matches!(inner.as_ref(), CType::Struct(_)) {
            let is_stack_arr = matches!(arg, Expr::AddrOf(inner_e) if matches!(
                inner_e.as_ref(),
                Expr::Var { id, .. } if self.array_by_base.contains_key(id)
            ));
            let is_mismatched_var = matches!(arg, Expr::Var { id, .. } if self
                .func
                .var_types
                .get(id)
                .is_none_or(|t| !matches!(t, CType::Ptr { inner: ti, .. } if ti == inner)));
            if is_stack_arr || is_mismatched_var {
                return format!("reinterpret_cast<{}>({s})", exp.to_c_type());
            }
            return s;
        }
        self.maybe_cpp_ptr_cast(s, exp, arg)
    }
}

fn wrap_if(s: String, prec: u8, parent_prec: u8) -> String {
    if prec < parent_prec {
        format!("({s})")
    } else {
        s
    }
}

fn is_char_expr(e: &Expr) -> bool {
    matches!(
        e,
        Expr::ArrayIndex { elem_bits: 8, .. } | Expr::Load { bits: 8, .. }
    )
}

fn var_c_type(v: VarId, func: &IrFunction) -> CType {
    func.var_types.get(&v).cloned().unwrap_or_else(CType::i32)
}

fn format_c_float(v: f64, bits: u8) -> String {
    let mut s = format!("{v}");
    if !s.contains('.') && !s.contains('e') && !s.contains('E') {
        s.push_str(".0");
    }
    if bits <= 32 {
        s.push('f');
    }
    s
}

fn format_c_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn collect_locals_in_stmts(
    stmts: &[CStmt],
    params: &HashSet<VarId>,
    out: &mut Vec<VarId>,
    seen: &mut BTreeSet<VarId>,
) {
    for st in stmts {
        match st {
            CStmt::Assign { dst, value } | CStmt::CompoundAssign { dst, value, .. } => {
                add_local(*dst, params, out, seen);
                add_expr_locals(value, params, out, seen);
            }
            CStmt::IncDec { dst, .. } => add_local(*dst, params, out, seen),
            CStmt::Store { addr, value, .. } => {
                add_expr_locals(addr, params, out, seen);
                add_expr_locals(value, params, out, seen);
            }
            CStmt::ArrayStore { base, index, value } => {
                add_expr_locals(base, params, out, seen);
                add_expr_locals(index, params, out, seen);
                add_expr_locals(value, params, out, seen);
            }
            CStmt::FieldStore { base, value, .. } => {
                add_expr_locals(base, params, out, seen);
                add_expr_locals(value, params, out, seen);
            }
            CStmt::ExprStmt(e) | CStmt::Return(Some(e)) => {
                add_expr_locals(e, params, out, seen);
            }
            CStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                add_expr_locals(cond, params, out, seen);
                collect_locals_in_stmts(then_body, params, out, seen);
                collect_locals_in_stmts(else_body, params, out, seen);
            }
            CStmt::While { cond, body } | CStmt::DoWhile { body, cond } => {
                add_expr_locals(cond, params, out, seen);
                collect_locals_in_stmts(body, params, out, seen);
            }
            CStmt::For {
                init,
                cond,
                step,
                body,
            } => {
                if let Some(i_st) = init {
                    collect_locals_in_stmts(std::slice::from_ref(i_st), params, out, seen);
                }
                add_expr_locals(cond, params, out, seen);
                if let Some(s_st) = step {
                    collect_locals_in_stmts(std::slice::from_ref(s_st), params, out, seen);
                }
                collect_locals_in_stmts(body, params, out, seen);
            }
            CStmt::Switch {
                expr,
                cases,
                default,
            } => {
                add_expr_locals(expr, params, out, seen);
                for (_, b) in cases {
                    collect_locals_in_stmts(b, params, out, seen);
                }
                if let Some(d) = default {
                    collect_locals_in_stmts(d, params, out, seen);
                }
            }
            _ => {}
        }
    }
}

fn add_local(v: VarId, params: &HashSet<VarId>, out: &mut Vec<VarId>, seen: &mut BTreeSet<VarId>) {
    if !params.contains(&v) && seen.insert(v) {
        out.push(v);
    }
}

fn add_expr_locals(
    e: &Expr,
    params: &HashSet<VarId>,
    out: &mut Vec<VarId>,
    seen: &mut BTreeSet<VarId>,
) {
    let mut vars = Vec::new();
    e.collect_vars(&mut vars);
    for v in vars {
        add_local(v, params, out, seen);
    }
}

/// Detects contiguous stack arrays whose base address is taken (`int arr[5] = {5, 1, 4, 2, 3};`).
fn detect_stack_arrays(ast: &[CStmt], func: &IrFunction) -> Vec<StackArray> {
    let mut addr_taken_bases: BTreeSet<i64> = BTreeSet::new();
    collect_addr_taken_stack_in_stmts(ast, &mut addr_taken_bases);
    if addr_taken_bases.is_empty() {
        return Vec::new();
    }

    // Collect top-level assignments to Stack(off).
    let mut top_stack_assigns: HashMap<i64, (usize, Expr)> = HashMap::new();
    for (idx, st) in ast.iter().enumerate() {
        if let CStmt::Assign {
            dst: VarId::Stack(off),
            value,
        } = st
        {
            top_stack_assigns
                .entry(*off)
                .or_insert_with(|| (idx, value.clone()));
        }
    }

    let mut arrays = Vec::new();
    let mut used_offs: HashSet<i64> = HashSet::new();
    let mut arr_idx = 0usize;

    for &base_off in &addr_taken_bases {
        if used_offs.contains(&base_off) || !top_stack_assigns.contains_key(&base_off) {
            continue;
        }
        let elem_ty = var_c_type(VarId::Stack(base_off), func);
        let stride = elem_ty.byte_size() as i64;
        if stride == 0 {
            continue;
        }

        let mut slots = Vec::new();
        let mut init_exprs = Vec::new();
        let mut cur_off = base_off;
        while let Some((_, expr)) = top_stack_assigns.get(&cur_off) {
            if used_offs.contains(&cur_off) {
                break;
            }
            // Stop if we hit the start of another distinct address-taken local object or a different type!
            if cur_off != base_off
                && (addr_taken_bases.contains(&cur_off)
                    || var_c_type(VarId::Stack(cur_off), func) != elem_ty)
            {
                break;
            }
            slots.push(VarId::Stack(cur_off));
            init_exprs.push(expr.clone());
            cur_off += stride;
        }

        if slots.len() >= 2 {
            for &s in &slots {
                if let VarId::Stack(o) = s {
                    used_offs.insert(o);
                }
            }
            let name = if arr_idx == 0 {
                "nums".to_string()
            } else {
                format!("arr{}", arr_idx + 1)
            };
            arr_idx += 1;
            arrays.push(StackArray {
                base_slot: VarId::Stack(base_off),
                slots,
                elem_ty,
                name,
                init_exprs,
            });
        }
    }
    arrays
}

fn collect_addr_taken_stack_in_expr(e: &Expr, out: &mut BTreeSet<i64>) {
    match e {
        Expr::AddrOf(inner) => {
            if let Expr::Var {
                id: VarId::Stack(off),
                ..
            } = inner.as_ref()
            {
                out.insert(*off);
            }
            collect_addr_taken_stack_in_expr(inner, out);
        }
        Expr::Unary { expr, .. } | Expr::Cast { expr, .. } | Expr::Load { addr: expr, .. } => {
            collect_addr_taken_stack_in_expr(expr, out);
        }
        Expr::ArrayIndex { base, index, .. }
        | Expr::Binary {
            lhs: base,
            rhs: index,
            ..
        }
        | Expr::Compare {
            lhs: base,
            rhs: index,
            ..
        } => {
            collect_addr_taken_stack_in_expr(base, out);
            collect_addr_taken_stack_in_expr(index, out);
        }
        Expr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            collect_addr_taken_stack_in_expr(cond, out);
            collect_addr_taken_stack_in_expr(then_expr, out);
            collect_addr_taken_stack_in_expr(else_expr, out);
        }
        Expr::Call { args, .. } => {
            for a in args {
                collect_addr_taken_stack_in_expr(a, out);
            }
        }
        _ => {}
    }
}

fn collect_addr_taken_stack_in_stmts(stmts: &[CStmt], out: &mut BTreeSet<i64>) {
    for st in stmts {
        match st {
            CStmt::Assign { value, .. }
            | CStmt::CompoundAssign { value, .. }
            | CStmt::ExprStmt(value)
            | CStmt::Return(Some(value)) => collect_addr_taken_stack_in_expr(value, out),
            CStmt::Store { addr, value, .. } => {
                collect_addr_taken_stack_in_expr(addr, out);
                collect_addr_taken_stack_in_expr(value, out);
            }
            CStmt::ArrayStore { base, index, value } => {
                collect_addr_taken_stack_in_expr(base, out);
                collect_addr_taken_stack_in_expr(index, out);
                collect_addr_taken_stack_in_expr(value, out);
            }
            CStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_addr_taken_stack_in_expr(cond, out);
                collect_addr_taken_stack_in_stmts(then_body, out);
                collect_addr_taken_stack_in_stmts(else_body, out);
            }
            CStmt::While { cond, body } | CStmt::DoWhile { body, cond } => {
                collect_addr_taken_stack_in_expr(cond, out);
                collect_addr_taken_stack_in_stmts(body, out);
            }
            CStmt::For {
                init,
                cond,
                step,
                body,
            } => {
                if let Some(i_st) = init {
                    collect_addr_taken_stack_in_stmts(std::slice::from_ref(i_st), out);
                }
                collect_addr_taken_stack_in_expr(cond, out);
                if let Some(s_st) = step {
                    collect_addr_taken_stack_in_stmts(std::slice::from_ref(s_st), out);
                }
                collect_addr_taken_stack_in_stmts(body, out);
            }
            CStmt::Switch {
                expr,
                cases,
                default,
            } => {
                collect_addr_taken_stack_in_expr(expr, out);
                for (_, b) in cases {
                    collect_addr_taken_stack_in_stmts(b, out);
                }
                if let Some(d) = default {
                    collect_addr_taken_stack_in_stmts(d, out);
                }
            }
            _ => {}
        }
    }
}

/// Classifies locals into:
/// - `for_scoped`: initialized in a `for (int i = ...)` header and never referenced outside.
/// - `inline_block`: strictly confined to a single statement block where its first mention is `v = expr`.
fn classify_local_declarations(
    ast: &[CStmt],
    locals: &[VarId],
    for_scoped: &mut HashSet<VarId>,
    inline_block: &mut HashSet<VarId>,
) {
    for &v in locals {
        if is_only_used_in_single_for(ast, v) {
            for_scoped.insert(v);
        } else if is_inline_declarable_in_block(ast, v) {
            inline_block.insert(v);
        }
    }
}

/// Returns true iff `target` is confined to a single block slice `B` (either `stmts` itself or one
/// nested block inside it) where its very first mention in `B` is a direct `Assign { dst: target, value }`
/// whose RHS does not read `target`.
fn is_inline_declarable_in_block(stmts: &[CStmt], target: VarId) -> bool {
    // Check if `target`'s first mention at THIS block level is a direct `Assign { dst: target, value }`.
    let mut mentioned_directly = false;
    for st in stmts {
        let mut m = HashSet::new();
        collect_all_mentioned_vars_stmt(st, &mut m);
        if !m.contains(&target) {
            continue;
        }
        if let CStmt::Assign { dst, value } = st {
            if *dst == target && !value.references_var(target) {
                return true;
            }
        }
        // First mention is NOT a direct assignment at this level; check if ALL mentions are confined
        // strictly inside a SINGLE child block!
        mentioned_directly = true;
        break;
    }
    if !mentioned_directly {
        return false;
    }

    // Count how many statements in `stmts` mention `target`; if > 1, it cannot be scoped inside one child!
    let mut matching_stmts = stmts.iter().filter(|st| {
        let mut m = HashSet::new();
        collect_all_mentioned_vars_stmt(st, &mut m);
        m.contains(&target)
    });
    let Some(sole_stmt) = matching_stmts.next() else {
        return false;
    };
    if matching_stmts.next().is_some() {
        return false;
    }

    // Descend into the sole statement if `target` is NOT used in its header condition/init/step!
    match sole_stmt {
        CStmt::If {
            cond,
            then_body,
            else_body,
        } => {
            if cond.references_var(target) {
                return false;
            }
            let in_then = block_mentions_var(then_body, target);
            let in_else = block_mentions_var(else_body, target);
            if in_then && !in_else {
                is_inline_declarable_in_block(then_body, target)
            } else if in_else && !in_then {
                is_inline_declarable_in_block(else_body, target)
            } else {
                false
            }
        }
        CStmt::While { cond, body } | CStmt::DoWhile { body, cond } => {
            if cond.references_var(target) {
                return false;
            }
            is_inline_declarable_in_block(body, target)
        }
        CStmt::For {
            init,
            cond,
            step,
            body,
        } => {
            let mut hdr = HashSet::new();
            if let Some(i_st) = init {
                collect_all_mentioned_vars_stmt(i_st, &mut hdr);
            }
            let mut cv = Vec::new();
            cond.collect_vars(&mut cv);
            hdr.extend(cv);
            if let Some(s_st) = step {
                collect_all_mentioned_vars_stmt(s_st, &mut hdr);
            }
            if hdr.contains(&target) {
                return false;
            }
            is_inline_declarable_in_block(body, target)
        }
        _ => false,
    }
}

fn block_mentions_var(stmts: &[CStmt], target: VarId) -> bool {
    let mut m = HashSet::new();
    for st in stmts {
        collect_all_mentioned_vars_stmt(st, &mut m);
    }
    m.contains(&target)
}

fn is_only_used_in_single_for(stmts: &[CStmt], target: VarId) -> bool {
    let mut for_init_count = 0usize;
    let mut outside_for_count = 0usize;
    scan_for_scope(stmts, target, false, &mut for_init_count, &mut outside_for_count);
    for_init_count == 1 && outside_for_count == 0
}

fn scan_for_scope(
    stmts: &[CStmt],
    target: VarId,
    inside_matching_for: bool,
    for_init_count: &mut usize,
    outside_for_count: &mut usize,
) {
    for st in stmts {
        match st {
            CStmt::For {
                init,
                cond,
                step,
                body,
            } => {
                let matches_this = matches!(
                    init.as_deref(),
                    Some(CStmt::Assign { dst, value }) if *dst == target && !value.references_var(target)
                );
                if matches_this {
                    *for_init_count += 1;
                    // Inside this for-loop, references to `target` are in-scope!
                    scan_for_scope(body, target, true, for_init_count, outside_for_count);
                } else {
                    if !inside_matching_for {
                        let mut m = HashSet::new();
                        if let Some(i_st) = init {
                            collect_all_mentioned_vars_stmt(i_st, &mut m);
                        }
                        let mut cv = Vec::new();
                        cond.collect_vars(&mut cv);
                        m.extend(cv);
                        if let Some(s_st) = step {
                            collect_all_mentioned_vars_stmt(s_st, &mut m);
                        }
                        if m.contains(&target) {
                            *outside_for_count += 1;
                        }
                    }
                    scan_for_scope(body, target, inside_matching_for, for_init_count, outside_for_count);
                }
            }
            CStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                if !inside_matching_for && cond.references_var(target) {
                    *outside_for_count += 1;
                }
                scan_for_scope(then_body, target, inside_matching_for, for_init_count, outside_for_count);
                scan_for_scope(else_body, target, inside_matching_for, for_init_count, outside_for_count);
            }
            CStmt::While { cond, body } | CStmt::DoWhile { body, cond } => {
                if !inside_matching_for && cond.references_var(target) {
                    *outside_for_count += 1;
                }
                scan_for_scope(body, target, inside_matching_for, for_init_count, outside_for_count);
            }
            CStmt::Switch {
                expr,
                cases,
                default,
            } => {
                if !inside_matching_for && expr.references_var(target) {
                    *outside_for_count += 1;
                }
                for (_, b) in cases {
                    scan_for_scope(b, target, inside_matching_for, for_init_count, outside_for_count);
                }
                if let Some(d) = default {
                    scan_for_scope(d, target, inside_matching_for, for_init_count, outside_for_count);
                }
            }
            other => {
                if !inside_matching_for {
                    let mut m = HashSet::new();
                    collect_all_mentioned_vars_stmt(other, &mut m);
                    if m.contains(&target) {
                        *outside_for_count += 1;
                    }
                }
            }
        }
    }
}

fn collect_all_mentioned_vars_stmt(st: &CStmt, out: &mut HashSet<VarId>) {
    match st {
        CStmt::Assign { dst, value } | CStmt::CompoundAssign { dst, value, .. } => {
            out.insert(*dst);
            let mut v = Vec::new();
            value.collect_vars(&mut v);
            out.extend(v);
        }
        CStmt::IncDec { dst, .. } => {
            out.insert(*dst);
        }
        CStmt::Store { addr, value, .. } => {
            let mut v = Vec::new();
            addr.collect_vars(&mut v);
            value.collect_vars(&mut v);
            out.extend(v);
        }
        CStmt::ArrayStore { base, index, value } => {
            let mut v = Vec::new();
            base.collect_vars(&mut v);
            index.collect_vars(&mut v);
            value.collect_vars(&mut v);
            out.extend(v);
        }
        CStmt::FieldStore { base, value, .. } => {
            let mut v = Vec::new();
            base.collect_vars(&mut v);
            value.collect_vars(&mut v);
            out.extend(v);
        }
        CStmt::ExprStmt(e) | CStmt::Return(Some(e)) => {
            let mut v = Vec::new();
            e.collect_vars(&mut v);
            out.extend(v);
        }
        CStmt::If {
            cond,
            then_body,
            else_body,
        } => {
            let mut v = Vec::new();
            cond.collect_vars(&mut v);
            out.extend(v);
            for s in then_body {
                collect_all_mentioned_vars_stmt(s, out);
            }
            for s in else_body {
                collect_all_mentioned_vars_stmt(s, out);
            }
        }
        CStmt::While { cond, body } | CStmt::DoWhile { body, cond } => {
            let mut v = Vec::new();
            cond.collect_vars(&mut v);
            out.extend(v);
            for s in body {
                collect_all_mentioned_vars_stmt(s, out);
            }
        }
        CStmt::For {
            init,
            cond,
            step,
            body,
        } => {
            if let Some(i_st) = init {
                collect_all_mentioned_vars_stmt(i_st, out);
            }
            let mut v = Vec::new();
            cond.collect_vars(&mut v);
            out.extend(v);
            if let Some(s_st) = step {
                collect_all_mentioned_vars_stmt(s_st, out);
            }
            for s in body {
                collect_all_mentioned_vars_stmt(s, out);
            }
        }
        CStmt::Switch {
            expr,
            cases,
            default,
        } => {
            let mut v = Vec::new();
            expr.collect_vars(&mut v);
            out.extend(v);
            for (_, b) in cases {
                for s in b {
                    collect_all_mentioned_vars_stmt(s, out);
                }
            }
            if let Some(d) = default {
                for s in d {
                    collect_all_mentioned_vars_stmt(s, out);
                }
            }
        }
        _ => {}
    }
}
