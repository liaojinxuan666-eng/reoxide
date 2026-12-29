use crate::ir::{BinOp, CType, Expr, IrFunction, VarId};
use crate::structuring::CStmt;
use std::collections::{BTreeSet, HashMap, HashSet};

#[derive(Default)]
struct VarUsage {
    is_for_index: bool,
    for_depth: usize,
    init_zero: bool,
    init_one: bool,
    init_n_minus_one: bool,
    updated_plus_eq: bool,
    updated_mul_eq: bool,
    updated_inc: bool,
    is_returned: bool,
    is_loop_bound: bool,
    compared_with_array_elem: bool,
    is_midpoint: bool,
    is_swap_tmp: bool,
    assigned_from_array: bool,
}

/// Assigns clean, idiomatic, collision-free C variable names based on semantic usage in the AST.
pub fn assign_semantic_names(func: &IrFunction, ast: &[CStmt]) -> HashMap<VarId, String> {
    let mut usage: HashMap<VarId, VarUsage> = HashMap::new();
    let mut order: Vec<VarId> = Vec::new();
    let mut seen_order: BTreeSet<VarId> = BTreeSet::new();

    for p in &func.params {
        if seen_order.insert(p.id) {
            order.push(p.id);
        }
    }
    analyze_stmts(ast, 0, &mut usage, &mut order, &mut seen_order);

    let mut used_names: HashSet<String> = HashSet::new();
    used_names.insert(func.name.clone());
    for kw in [
        "int", "long", "char", "void", "float", "double", "bool", "true", "false", "NULL",
        "nullptr", "for", "while", "do", "if", "else", "switch", "case", "default", "break",
        "continue", "return", "const", "unsigned", "signed", "short", "struct", "union", "enum",
        "sizeof", "static", "extern", "typedef", "goto", "auto", "register", "volatile", "inline",
        "restrict", "class", "namespace", "template", "typename", "public", "private", "protected",
        "virtual", "override", "new", "delete", "this", "try", "catch", "throw", "using",
        "operator", "friend", "explicit", "mutable", "noexcept", "constexpr", "decltype",
    ] {
        used_names.insert(kw.to_string());
    }

    let mut names: HashMap<VarId, String> = HashMap::new();

    // Special case: `main(int argc, char **argv)` (also when `-O2` elides an unused `argv`)
    if func.name == "main" && func.params.len() == 2 {
        names.insert(func.params[0].id, alloc_name("argc", &mut used_names));
        names.insert(func.params[1].id, alloc_name("argv", &mut used_names));
    } else if func.name == "main" && func.params.len() == 1 {
        names.insert(func.params[0].id, alloc_name("argc", &mut used_names));
        used_names.insert("argv".to_string());
    } else {
        // Count parameter categories for smart naming (`a, b` vs `n`, `dst, src` vs `str`).
        let int_param_count = func
            .params
            .iter()
            .filter(|p| !p.ty.is_pointer())
            .count();
        let has_char_ptr = func
            .params
            .iter()
            .any(|p| is_char_ptr(&p.ty));
        let char_ptr_count = func
            .params
            .iter()
            .filter(|p| is_char_ptr(&p.ty))
            .count();

        let int_defaults = ["a", "b", "c", "d", "x", "y"];
        let mut int_def_idx = 0;

        let ptr_count = func
            .params
            .iter()
            .filter(|p| p.ty.is_pointer() && !is_char_ptr(&p.ty) && !is_struct_ptr(&p.ty))
            .count();
        let arr_defaults = ["a", "b", "c", "d"];
        let mut arr_def_idx = 0;

        let has_mut_char_ptr = func
            .params
            .iter()
            .any(|p| matches!(&p.ty, CType::Ptr { inner, is_const: false } if matches!(inner.as_ref(), CType::Int { bits: 8, .. })));

        for p in &func.params {
            let u = usage.get(&p.id);
            let preferred = if let Some(ref existing) = p.name {
                existing.as_str()
            } else if is_char_ptr(&p.ty) {
                if char_ptr_count >= 2 && has_mut_char_ptr {
                    match &p.ty {
                        CType::Ptr { is_const: false, .. } => "dst",
                        _ => "src",
                    }
                } else if char_ptr_count >= 2 {
                    let c = arr_defaults.get(arr_def_idx).copied().unwrap_or("arr");
                    arr_def_idx += 1;
                    c
                } else {
                    "str"
                }
            } else if is_node_ptr(&p.ty) {
                "head"
            } else if is_struct_ptr(&p.ty) {
                "obj"
            } else if p.ty.is_pointer() {
                if ptr_count >= 2 {
                    let c = arr_defaults.get(arr_def_idx).copied().unwrap_or("arr");
                    arr_def_idx += 1;
                    c
                } else {
                    "arr"
                }
            } else if u.map_or(false, |x| x.is_loop_bound) {
                if has_char_ptr && char_ptr_count == 1 { "len" } else { "n" }
            } else if u.map_or(false, |x| x.compared_with_array_elem) {
                "target"
            } else if int_param_count == 1 && func.params.len() == 1 {
                if p.ty.is_float() { "x" } else { "n" }
            } else {
                let candidate = int_defaults
                    .get(int_def_idx)
                    .copied()
                    .unwrap_or("arg");
                int_def_idx += 1;
                candidate
            };
            names.insert(p.id, alloc_name(preferred, &mut used_names));
        }
    }

    // Name local variables cleanly!
    let loop_idx_names = ["i", "j", "k", "m"];
    let mut loop_idx_cursor = 0;
    let mut has_midpoint = usage.values().any(|u| u.is_midpoint);
    let _ = &mut has_midpoint;

    for var in order {
        if names.contains_key(&var) {
            continue;
        }
        let u = usage.get(&var);
        let ty = func.var_types.get(&var);

        let preferred = if u.map_or(false, |x| x.is_midpoint) {
            "mid"
        } else if has_midpoint && u.map_or(false, |x| x.init_zero && !x.updated_plus_eq && !x.is_for_index) {
            "low"
        } else if has_midpoint && u.map_or(false, |x| x.init_n_minus_one) {
            "high"
        } else if u.map_or(false, |x| x.is_for_index) {
            let n = loop_idx_names
                .get(loop_idx_cursor)
                .copied()
                .unwrap_or("idx");
            loop_idx_cursor += 1;
            n
        } else if u.is_some_and(|x| x.is_swap_tmp) {
            "tmp"
        } else if u.is_some_and(|x| x.init_zero && x.updated_plus_eq && x.is_loop_bound) {
            "off"
        } else if u.is_some_and(|x| x.init_zero && x.updated_plus_eq) {
            "sum"
        } else if u.is_some_and(|x| x.init_one && x.updated_mul_eq) {
            "result"
        } else if u.is_some_and(|x| x.init_zero && x.updated_inc && !x.is_for_index) {
            "count"
        } else if ty.is_some_and(|t| t.is_pointer()) {
            "ptr"
        } else if u.is_some_and(|x| x.is_returned) {
            "result"
        } else if u.is_some_and(|x| x.assigned_from_array) {
            "val"
        } else {
            "x"
        };
        names.insert(var, alloc_name(preferred, &mut used_names));
    }

    names
}

fn alloc_name(base: &str, used: &mut HashSet<String>) -> String {
    if used.insert(base.to_string()) {
        return base.to_string();
    }
    let mut n = 2;
    loop {
        let cand = format!("{base}{n}");
        if used.insert(cand.clone()) {
            return cand;
        }
        n += 1;
    }
}

fn is_char_ptr(ty: &CType) -> bool {
    matches!(
        ty,
        CType::Ptr { inner, .. } if matches!(inner.as_ref(), CType::Int { bits: 8, .. })
    )
}

fn is_struct_ptr(ty: &CType) -> bool {
    matches!(
        ty,
        CType::Ptr { inner, .. } if matches!(inner.as_ref(), CType::Struct(_))
    )
}

fn is_node_ptr(ty: &CType) -> bool {
    matches!(
        ty,
        CType::Ptr { inner, .. } if matches!(inner.as_ref(), CType::Struct(name) if name.starts_with("Node"))
    )
}

fn analyze_stmts(
    stmts: &[CStmt],
    loop_depth: usize,
    usage: &mut HashMap<VarId, VarUsage>,
    order: &mut Vec<VarId>,
    seen: &mut BTreeSet<VarId>,
) {
    // Detect classic swap pattern: `tmp = arr[a]; arr[a] = arr[b]; arr[b] = tmp;`
    for win in stmts.windows(3) {
        if let (
            CStmt::Assign {
                dst,
                value: Expr::ArrayIndex { .. },
            },
            CStmt::ArrayStore {
                value: Expr::ArrayIndex { .. },
                ..
            },
            CStmt::ArrayStore {
                value: Expr::Var { id: v3, .. },
                ..
            },
        ) = (&win[0], &win[1], &win[2])
        {
            if dst == v3 {
                usage.entry(*dst).or_default().is_swap_tmp = true;
            }
        }
    }

    for st in stmts {
        match st {
            CStmt::Assign { dst, value } => {
                touch(*dst, order, seen);
                touch_expr(value, order, seen);
                let u = usage.entry(*dst).or_default();
                if matches!(value, Expr::IntLit { value: 0, .. })
                    || matches!(value, Expr::FloatLit { value: f, .. } if *f == 0.0)
                {
                    u.init_zero = true;
                }
                if matches!(value, Expr::IntLit { value: 1, .. })
                    || matches!(value, Expr::FloatLit { value: f, .. } if *f == 1.0)
                {
                    u.init_one = true;
                }
                if matches!(
                    value,
                    Expr::Binary {
                        op: BinOp::Sub,
                        rhs,
                        ..
                    } if matches!(rhs.as_ref(), Expr::IntLit { value: 1, .. })
                ) {
                    u.init_n_minus_one = true;
                }
                if is_midpoint_expr(value) {
                    u.is_midpoint = true;
                }
                if matches!(value, Expr::ArrayIndex { .. }) {
                    u.assigned_from_array = true;
                }
                analyze_expr_clues(value, usage);
            }
            CStmt::CompoundAssign { dst, op, value } => {
                touch(*dst, order, seen);
                touch_expr(value, order, seen);
                let u = usage.entry(*dst).or_default();
                if matches!(op, BinOp::Add | BinOp::FAdd) {
                    u.updated_plus_eq = true;
                }
                if matches!(op, BinOp::Mul | BinOp::FMul) {
                    u.updated_mul_eq = true;
                }
                analyze_expr_clues(value, usage);
            }
            CStmt::IncDec { dst, is_inc } => {
                touch(*dst, order, seen);
                if *is_inc {
                    usage.entry(*dst).or_default().updated_inc = true;
                }
            }
            CStmt::Store { addr, value, .. } => {
                touch_expr(addr, order, seen);
                touch_expr(value, order, seen);
                analyze_expr_clues(addr, usage);
                analyze_expr_clues(value, usage);
            }
            CStmt::ArrayStore { base, index, value } => {
                touch_expr(base, order, seen);
                touch_expr(index, order, seen);
                touch_expr(value, order, seen);
                analyze_expr_clues(value, usage);
            }
            CStmt::FieldStore { base, value, .. } => {
                touch_expr(base, order, seen);
                touch_expr(value, order, seen);
                analyze_expr_clues(value, usage);
            }
            CStmt::ExprStmt(e) => {
                touch_expr(e, order, seen);
                analyze_expr_clues(e, usage);
            }
            CStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                touch_expr(cond, order, seen);
                analyze_expr_clues(cond, usage);
                analyze_stmts(then_body, loop_depth, usage, order, seen);
                analyze_stmts(else_body, loop_depth, usage, order, seen);
            }
            CStmt::While { cond, body } | CStmt::DoWhile { body, cond } => {
                touch_expr(cond, order, seen);
                analyze_loop_cond(cond, usage);
                analyze_expr_clues(cond, usage);
                analyze_stmts(body, loop_depth + 1, usage, order, seen);
            }
            CStmt::For {
                init,
                cond,
                step,
                body,
            } => {
                if let Some(i_st) = init {
                    if let CStmt::Assign { dst, .. } = i_st.as_ref() {
                        touch(*dst, order, seen);
                        let u = usage.entry(*dst).or_default();
                        u.is_for_index = true;
                        u.for_depth = loop_depth;
                    }
                    analyze_stmts(std::slice::from_ref(i_st), loop_depth, usage, order, seen);
                }
                touch_expr(cond, order, seen);
                analyze_loop_cond(cond, usage);
                analyze_expr_clues(cond, usage);
                if let Some(s_st) = step {
                    analyze_stmts(std::slice::from_ref(s_st), loop_depth, usage, order, seen);
                }
                analyze_stmts(body, loop_depth + 1, usage, order, seen);
            }
            CStmt::Switch {
                expr,
                cases,
                default,
            } => {
                touch_expr(expr, order, seen);
                for (_, b) in cases {
                    analyze_stmts(b, loop_depth, usage, order, seen);
                }
                if let Some(d) = default {
                    analyze_stmts(d, loop_depth, usage, order, seen);
                }
            }
            CStmt::Return(Some(e)) => {
                touch_expr(e, order, seen);
                if let Expr::Var { id, .. } = e {
                    usage.entry(*id).or_default().is_returned = true;
                }
                analyze_expr_clues(e, usage);
            }
            _ => {}
        }
    }
}

fn analyze_loop_cond(cond: &Expr, usage: &mut HashMap<VarId, VarUsage>) {
    if let Expr::Compare { lhs, rhs, .. } = cond {
        if let (Expr::Var { id: l_id, .. }, Expr::Var { id: bound, .. }) = (lhs.as_ref(), rhs.as_ref()) {
            usage.entry(*bound).or_default().is_loop_bound = true;
            if matches!(l_id, VarId::Param(_)) {
                usage.entry(*l_id).or_default().is_loop_bound = true;
            }
        }
        // `i < n - 1` -> `n` is loop bound!
        if let Expr::Binary {
            op: BinOp::Sub,
            lhs: b_lhs,
            ..
        } = rhs.as_ref()
        {
            if let Expr::Var { id: bound, .. } = b_lhs.as_ref() {
                usage.entry(*bound).or_default().is_loop_bound = true;
            }
        }
    }
}

fn analyze_expr_clues(expr: &Expr, usage: &mut HashMap<VarId, VarUsage>) {
    match expr {
        Expr::Compare { lhs, rhs, .. } => {
            if matches!(lhs.as_ref(), Expr::ArrayIndex { .. }) {
                if let Expr::Var { id, .. } = rhs.as_ref() {
                    usage.entry(*id).or_default().compared_with_array_elem = true;
                }
            }
            if matches!(rhs.as_ref(), Expr::ArrayIndex { .. }) {
                if let Expr::Var { id, .. } = lhs.as_ref() {
                    usage.entry(*id).or_default().compared_with_array_elem = true;
                }
            }
            analyze_expr_clues(lhs, usage);
            analyze_expr_clues(rhs, usage);
        }
        Expr::Binary { lhs, rhs, .. } => {
            analyze_expr_clues(lhs, usage);
            analyze_expr_clues(rhs, usage);
        }
        Expr::Unary { expr, .. } | Expr::Cast { expr, .. } => {
            analyze_expr_clues(expr, usage);
        }
        Expr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            analyze_expr_clues(cond, usage);
            analyze_expr_clues(then_expr, usage);
            analyze_expr_clues(else_expr, usage);
        }
        _ => {}
    }
}

fn is_midpoint_expr(e: &Expr) -> bool {
    match e {
        // `(low + high) / 2` or `(low + high) >> 1` or `low + (high - low) / 2`
        Expr::Binary {
            op: BinOp::SDiv | BinOp::UDiv,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::IntLit { value: 2, .. }) => {
            matches!(lhs.as_ref(), Expr::Binary { op: BinOp::Add, .. })
        }
        Expr::Binary {
            op: BinOp::Sar | BinOp::Shr,
            lhs,
            rhs,
            ..
        } if matches!(rhs.as_ref(), Expr::IntLit { value: 1, .. }) => {
            matches!(lhs.as_ref(), Expr::Binary { op: BinOp::Add, .. })
        }
        Expr::Binary {
            op: BinOp::Add,
            rhs,
            ..
        } => matches!(
            rhs.as_ref(),
            Expr::Binary {
                op: BinOp::SDiv | BinOp::UDiv | BinOp::Sar | BinOp::Shr,
                ..
            }
        ),
        _ => false,
    }
}

fn touch(v: VarId, order: &mut Vec<VarId>, seen: &mut BTreeSet<VarId>) {
    if seen.insert(v) {
        order.push(v);
    }
}

fn touch_expr(e: &Expr, order: &mut Vec<VarId>, seen: &mut BTreeSet<VarId>) {
    let mut vars = Vec::new();
    e.collect_vars(&mut vars);
    for v in vars {
        touch(v, order, seen);
    }
}
