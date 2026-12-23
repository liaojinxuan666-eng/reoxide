use crate::ir::abi::{abi_for, lookup_stdlib_signature};
use crate::ir::{BinOp, CallTarget, CmpOp, CType, Expr, IrFunction, IrStmt, Terminator, UnOp, VarId};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Runs algebraic simplification and constant folding across the entire function.
pub fn simplify_expressions(func: &mut IrFunction) {
    for blk in func.blocks.values_mut() {
        for st in &mut blk.stmts {
            match st {
                IrStmt::Assign { value, .. } => *value = simplify_expr(value),
                IrStmt::Store { addr, value, .. } => {
                    *addr = simplify_expr(addr);
                    *value = simplify_expr(value);
                }
                IrStmt::ArrayStore {
                    base, index, value, ..
                } => {
                    *base = simplify_expr(base);
                    *index = simplify_expr(index);
                    *value = simplify_expr(value);
                }
                IrStmt::FieldStore { base, value, .. } => {
                    *base = simplify_expr(base);
                    *value = simplify_expr(value);
                }
                IrStmt::CallStmt { target, args, .. } => {
                    if let CallTarget::Indirect(e) = target {
                        **e = simplify_expr(e);
                    }
                    for a in args {
                        *a = simplify_expr(a);
                    }
                }
                _ => {}
            }
        }
        match &mut blk.term {
            Terminator::Branch { cond, .. } => *cond = simplify_expr(cond),
            Terminator::Switch { expr, .. } | Terminator::IndirectJump(expr) => {
                *expr = simplify_expr(expr);
            }
            Terminator::Return(Some(e)) => *e = simplify_expr(e),
            _ => {}
        }
    }
}

pub fn simplify_expr(expr: &Expr) -> Expr {
    match expr {
        Expr::AddrOf(e) => Expr::AddrOf(Box::new(simplify_expr(e))),
        Expr::Load { addr, bits, signed } => Expr::Load {
            addr: Box::new(simplify_expr(addr)),
            bits: *bits,
            signed: *signed,
        },
        Expr::ArrayIndex {
            base,
            index,
            elem_bits,
            elem_signed,
        } => Expr::ArrayIndex {
            base: Box::new(simplify_expr(base)),
            index: Box::new(simplify_expr(index)),
            elem_bits: *elem_bits,
            elem_signed: *elem_signed,
        },
        Expr::Unary { op, expr, bits } => {
            let inner = simplify_expr(expr);
            match (op, &inner) {
                (UnOp::Neg, Expr::IntLit { value, .. }) => Expr::int(value.wrapping_neg(), *bits),
                (UnOp::BitNot, Expr::IntLit { value, .. }) => Expr::int(!*value, *bits),
                (UnOp::LogNot, Expr::Compare { .. }) => inner.negate_cond(),
                (UnOp::Neg, Expr::Unary { op: UnOp::Neg, expr: x, .. }) => (**x).clone(),
                (UnOp::BitNot, Expr::Unary { op: UnOp::BitNot, expr: x, .. }) => (**x).clone(),
                (UnOp::LogNot, Expr::Unary { op: UnOp::LogNot, expr: x, .. }) => (**x).clone(),
                _ => Expr::Unary {
                    op: *op,
                    expr: Box::new(inner),
                    bits: *bits,
                },
            }
        }
        Expr::Cast { expr, ty, is_sext } => {
            let inner = simplify_expr(expr);
            match &inner {
                // Cast of a literal -> literal
                Expr::IntLit { value, .. } => Expr::int(*value, ty.bit_width().max(8)),
                // Cast of a boolean compare (from `setcc; movzx eax, al`) -> keep clean compare!
                Expr::Compare { .. } => inner,
                // Redundant same-width cast
                _ if inner.bits() == ty.bit_width() => inner,
                // Nested cast of same signedness
                Expr::Cast {
                    expr: inner2,
                    is_sext: s2,
                    ..
                } if *s2 == *is_sext => Expr::Cast {
                    expr: inner2.clone(),
                    ty: ty.clone(),
                    is_sext: *is_sext,
                },
                _ => Expr::Cast {
                    expr: Box::new(inner),
                    ty: ty.clone(),
                    is_sext: *is_sext,
                },
            }
        }
        Expr::Binary { op, lhs, rhs, bits } => {
            let l = simplify_expr(lhs);
            let r = simplify_expr(rhs);
            simplify_binary(*op, l, r, *bits)
        }
        Expr::Compare { op, lhs, rhs } => {
            let l = simplify_expr(lhs);
            let r = simplify_expr(rhs);
            simplify_compare(*op, l, r)
        }
        Expr::Ternary {
            cond,
            then_expr,
            else_expr,
            bits,
        } => {
            let c = simplify_expr(cond);
            let t = simplify_expr(then_expr);
            let e = simplify_expr(else_expr);
            if t == e {
                return t;
            }
            // `cond ? 1 : 0` -> `cond`, `cond ? 0 : 1` -> `!cond`
            if let (Expr::IntLit { value: 1, .. }, Expr::IntLit { value: 0, .. }) = (&t, &e) {
                return c;
            }
            if let (Expr::IntLit { value: 0, .. }, Expr::IntLit { value: 1, .. }) = (&t, &e) {
                return c.negate_cond();
            }
            Expr::Ternary {
                cond: Box::new(c),
                then_expr: Box::new(t),
                else_expr: Box::new(e),
                bits: *bits,
            }
        }
        Expr::Call {
            target,
            args,
            ret_bits,
        } => Expr::Call {
            target: match target {
                CallTarget::Direct { addr, name } => CallTarget::Direct {
                    addr: *addr,
                    name: name.clone(),
                },
                CallTarget::Indirect(e) => CallTarget::Indirect(Box::new(simplify_expr(e))),
            },
            args: args.iter().map(simplify_expr).collect(),
            ret_bits: *ret_bits,
        },
        other => other.clone(),
    }
}

fn simplify_binary(op: BinOp, lhs: Expr, rhs: Expr, bits: u8) -> Expr {
    // Constant folding
    if let (Expr::IntLit { value: a, .. }, Expr::IntLit { value: b, .. }) = (&lhs, &rhs) {
        let folded = match op {
            BinOp::Add => Some(a.wrapping_add(*b)),
            BinOp::Sub => Some(a.wrapping_sub(*b)),
            BinOp::Mul => Some(a.wrapping_mul(*b)),
            BinOp::SDiv if *b != 0 => Some(a.wrapping_div(*b)),
            BinOp::UDiv if *b != 0 => Some(((*a as u64).wrapping_div(*b as u64)) as i64),
            BinOp::SRem if *b != 0 => Some(a.wrapping_rem(*b)),
            BinOp::URem if *b != 0 => Some(((*a as u64).wrapping_rem(*b as u64)) as i64),
            BinOp::BitAnd => Some(a & b),
            BinOp::BitOr => Some(a | b),
            BinOp::BitXor => Some(a ^ b),
            BinOp::Shl => Some(a.wrapping_shl(*b as u32)),
            BinOp::Shr => Some(((*a as u64).wrapping_shr(*b as u32)) as i64),
            BinOp::Sar => Some(a.wrapping_shr(*b as u32)),
            _ => None,
        };
        if let Some(v) = folded {
            return Expr::int(v, bits);
        }
    }

    // `x + (-c)` -> `x - c`, `x - (-c)` -> `x + c`
    if let Expr::IntLit { value: c, .. } = &rhs {
        match op {
            BinOp::Add => {
                if *c == 0 {
                    return lhs;
                }
                if *c < 0 && *c != i64::MIN {
                    return simplify_binary(BinOp::Sub, lhs, Expr::int(-c, bits), bits);
                }
                // Reassociate `(x + c1) + c2` -> `x + (c1 + c2)`
                if let Expr::Binary {
                    op: BinOp::Add,
                    lhs: inner,
                    rhs: c1_e,
                    ..
                } = &lhs
                {
                    if let Expr::IntLit { value: c1, .. } = c1_e.as_ref() {
                        return simplify_binary(
                            BinOp::Add,
                            (**inner).clone(),
                            Expr::int(c1.wrapping_add(*c), bits),
                            bits,
                        );
                    }
                }
                if let Expr::Binary {
                    op: BinOp::Sub,
                    lhs: inner,
                    rhs: c1_e,
                    ..
                } = &lhs
                {
                    if let Expr::IntLit { value: c1, .. } = c1_e.as_ref() {
                        return simplify_binary(
                            BinOp::Add,
                            (**inner).clone(),
                            Expr::int(c.wrapping_sub(*c1), bits),
                            bits,
                        );
                    }
                }
            }
            BinOp::Sub => {
                if *c == 0 {
                    return lhs;
                }
                if *c < 0 && *c != i64::MIN {
                    return simplify_binary(BinOp::Add, lhs, Expr::int(-c, bits), bits);
                }
                if let Expr::Binary {
                    op: BinOp::Add,
                    lhs: inner,
                    rhs: c1_e,
                    ..
                } = &lhs
                {
                    if let Expr::IntLit { value: c1, .. } = c1_e.as_ref() {
                        return simplify_binary(
                            BinOp::Add,
                            (**inner).clone(),
                            Expr::int(c1.wrapping_sub(*c), bits),
                            bits,
                        );
                    }
                }
                if let Expr::Binary {
                    op: BinOp::Sub,
                    lhs: inner,
                    rhs: c1_e,
                    ..
                } = &lhs
                {
                    if let Expr::IntLit { value: c1, .. } = c1_e.as_ref() {
                        return simplify_binary(
                            BinOp::Sub,
                            (**inner).clone(),
                            Expr::int(c1.wrapping_add(*c), bits),
                            bits,
                        );
                    }
                }
            }
            BinOp::Mul => {
                if *c == 0 {
                    return Expr::int(0, bits);
                }
                if *c == 1 {
                    return lhs;
                }
                if *c == -1 {
                    return Expr::Unary {
                        op: UnOp::Neg,
                        expr: Box::new(lhs),
                        bits,
                    };
                }
            }
            BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr | BinOp::Sar if *c == 0 => {
                return lhs;
            }
            BinOp::BitAnd if *c == 0 => {
                return Expr::int(0, bits);
            }
            // `(x & 0xFF)` when x is already 8-bit
            BinOp::BitAnd if *c == 0xFF && lhs.bits() == 8 => {
                return lhs;
            }
            BinOp::BitAnd if *c == 1 && matches!(lhs, Expr::Compare { .. }) => {
                return lhs;
            }
            // `(x ^ 1)` on a boolean comparison -> negate condition!
            BinOp::BitXor if *c == 1 && matches!(lhs, Expr::Compare { .. }) => {
                return lhs.negate_cond();
            }
            _ => {}
        }
    }

    // Commutative: move constant to right (`0 + x` -> `x`, `4 * i` -> `i * 4` for cleaner idioms)
    if op.is_commutative() && matches!(lhs, Expr::IntLit { .. }) && !matches!(rhs, Expr::IntLit { .. })
    {
        return simplify_binary(op, rhs, lhs, bits);
    }

    // `x - x` or `x ^ x` -> 0
    if matches!(op, BinOp::Sub | BinOp::BitXor) && lhs == rhs && !lhs.has_side_effects() {
        return Expr::int(0, bits);
    }
    // `x + x` -> `x * 2` (or keep if simple) — actually `x + x` is already readable, keep it!
    // `0 - x` -> `-x`
    if op == BinOp::Sub && matches!(lhs, Expr::IntLit { value: 0, .. }) {
        return Expr::Unary {
            op: UnOp::Neg,
            expr: Box::new(rhs),
            bits,
        };
    }

    Expr::Binary {
        op,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
        bits,
    }
}

fn simplify_compare(op: CmpOp, lhs: Expr, rhs: Expr) -> Expr {
    // `(a cmp b) == 0` -> `!(a cmp b)`; `(a cmp b) != 0` -> `a cmp b`
    if let (Expr::Compare { .. }, Expr::IntLit { value: 0, .. }) = (&lhs, &rhs) {
        match op {
            CmpOp::Eq => return lhs.negate_cond(),
            CmpOp::Ne => return lhs,
            _ => {}
        }
    }
    // `(a cmp b) == 1` -> `a cmp b`; `(a cmp b) != 1` -> `!(a cmp b)`
    if let (Expr::Compare { .. }, Expr::IntLit { value: 1, .. }) = (&lhs, &rhs) {
        match op {
            CmpOp::Ne => return lhs.negate_cond(),
            CmpOp::Eq => return lhs,
            _ => {}
        }
    }

    // Put constants on the right: `0 < n` -> `n > 0`
    if matches!(lhs, Expr::IntLit { .. }) && !matches!(rhs, Expr::IntLit { .. }) {
        return simplify_compare(op.swap_operands(), rhs, lhs);
    }

    // Strip redundant widening cast in comparison against small constant: `(long)i < 10` -> `i < 10`
    if let (
        Expr::Cast {
            expr: inner,
            is_sext,
            ..
        },
        Expr::IntLit { value, .. },
    ) = (&lhs, &rhs)
    {
        if (*is_sext || *value >= 0) && *value >= i32::MIN as i64 && *value <= i32::MAX as i64 {
            return Expr::Compare {
                op,
                lhs: inner.clone(),
                rhs: Box::new(Expr::int(*value, inner.bits())),
            };
        }
    }

    // Strip redundant matching casts on both sides: `(int)a == (int)b` -> `a == b`
    if let (
        Expr::Cast {
            expr: a,
            ty: ta,
            is_sext: sa,
        },
        Expr::Cast {
            expr: b,
            ty: tb,
            is_sext: sb,
        },
    ) = (&lhs, &rhs)
    {
        if ta == tb && sa == sb && a.bits() == b.bits() {
            return Expr::Compare {
                op,
                lhs: a.clone(),
                rhs: b.clone(),
            };
        }
    }

    // `(x - y) == 0` -> `x == y`, `(x - y) != 0` -> `x != y`
    if matches!(op, CmpOp::Eq | CmpOp::Ne) {
        if let (
            Expr::Binary {
                op: BinOp::Sub,
                lhs: a,
                rhs: b,
                ..
            },
            Expr::IntLit { value: 0, .. },
        ) = (&lhs, &rhs)
        {
            return Expr::Compare {
                op,
                lhs: a.clone(),
                rhs: b.clone(),
            };
        }
    }

    // GCC/Clang `-O1` often emits `x < 1` instead of `x <= 0` when checking signed `<= 0`
    // (keep as-is unless `n < 1` is cleaner as `n <= 0` — actually `n <= 0` is way more idiomatic!)
    if let Expr::IntLit { value: 1, bits } = &rhs {
        if op == CmpOp::SLt {
            return Expr::Compare {
                op: CmpOp::SLe,
                lhs: Box::new(lhs),
                rhs: Box::new(Expr::int(0, *bits)),
            };
        }
        if op == CmpOp::SGe {
            return Expr::Compare {
                op: CmpOp::SGt,
                lhs: Box::new(lhs),
                rhs: Box::new(Expr::int(0, *bits)),
            };
        }
    }

    Expr::Compare {
        op,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
    }
}

/// Performs intra-block forward copy & expression propagation, folding single-use
/// and simple register temporaries directly into their consumers.
pub fn propagate_within_blocks(func: &mut IrFunction) {
    let live_out = compute_liveness(func).1;

    for (&baddr, blk) in func.blocks.iter_mut() {
        let blk_live_out = live_out.get(&baddr);
        let mut env: HashMap<VarId, Expr> = HashMap::new();
        let stmt_len = blk.stmts.len();

        for idx in 0..stmt_len {
            // Apply current environment to statement `idx`.
            match &mut blk.stmts[idx] {
                IrStmt::Assign { dst, value, .. } => {
                    *value = simplify_expr(&apply_env(value, &env));

                    let dst_id = *dst;
                    let val_clone = value.clone();
                    // Invalidate any stale env entries depending on `dst_id`.
                    env.retain(|&k, v| k != dst_id && !v.references_var(dst_id));

                    // Count uses of THIS SPECIFIC DEFINITION (until next redef of `dst_id`)!
                    let (uses_of_def, escapes_block, crossed_store) =
                        analyze_def_lifetime(blk, idx + 1, dst_id, blk_live_out);

                    let is_reg_or_temp = matches!(dst_id, VarId::Reg(_) | VarId::Temp(_));
                    let is_single_use_call_push = matches!(dst_id, VarId::Stack(_))
                        && uses_of_def == 1
                        && !escapes_block
                        && !crossed_store
                        && matches!(val_clone, Expr::Var { .. } | Expr::IntLit { .. })
                        && next_use_is_call_arg(blk, idx + 1, dst_id);
                    let safe_mem = !val_clone.reads_memory() || !crossed_store;
                    let simple_val = val_clone.complexity() <= 4 && !val_clone.reads_memory();
                    let foldable = is_single_use_call_push
                        || (is_reg_or_temp
                            && !val_clone.has_side_effects()
                            && !val_clone.references_var(dst_id)
                            && safe_mem
                            && ((uses_of_def <= 1 && !escapes_block && val_clone.complexity() <= 16)
                                || (uses_of_def <= 2
                                    && !escapes_block
                                    && val_clone.complexity() <= 6)
                                || (simple_val && !escapes_block)
                                || matches!(
                                    val_clone,
                                    Expr::IntLit { .. }
                                        | Expr::StringLit(_)
                                        | Expr::GlobalSym { .. }
                                )));
                    if foldable {
                        env.insert(dst_id, val_clone);
                    }
                }
                IrStmt::Store { addr, value, .. } => {
                    *addr = simplify_expr(&apply_env(addr, &env));
                    *value = simplify_expr(&apply_env(value, &env));
                    env.retain(|_, v| !v.reads_memory());
                }
                IrStmt::ArrayStore {
                    base, index, value, ..
                } => {
                    *base = simplify_expr(&apply_env(base, &env));
                    *index = simplify_expr(&apply_env(index, &env));
                    *value = simplify_expr(&apply_env(value, &env));
                    env.retain(|_, v| !v.reads_memory());
                }
                IrStmt::CallStmt {
                    target,
                    args,
                    ret_dst,
                } => {
                    if let CallTarget::Indirect(e) = target {
                        **e = simplify_expr(&apply_env(e, &env));
                    }
                    for a in args.iter_mut() {
                        *a = simplify_expr(&apply_env(a, &env));
                    }
                    env.retain(|k, v| !matches!(k, VarId::Reg(_)) && !v.reads_memory());
                    if let Some((dst, _)) = ret_dst {
                        let d = *dst;
                        env.retain(|&k, v| k != d && !v.references_var(d));
                    }
                }
                _ => {}
            }
        }

        match &mut blk.term {
            Terminator::Branch { cond, .. } => {
                *cond = simplify_expr(&apply_env(cond, &env));
            }
            Terminator::Switch { expr, .. } | Terminator::IndirectJump(expr) => {
                *expr = simplify_expr(&apply_env(expr, &env));
            }
            Terminator::Return(Some(e)) => {
                *e = simplify_expr(&apply_env(e, &env));
            }
            _ => {}
        }
    }
}

/// Analyzes uses of a definition of `var` starting at `start_idx` until `var` is redefined.
/// Returns `(use_count, escapes_block, crossed_memory_write)`.
fn analyze_def_lifetime(
    blk: &crate::ir::IrBlock,
    start_idx: usize,
    var: VarId,
    blk_live_out: Option<&BTreeSet<VarId>>,
) -> (usize, bool, bool) {
    let mut uses = 0usize;
    let mut crossed_store = false;
    let mut saw_store = false;

    for st in &blk.stmts[start_idx..] {
        let mut r = Vec::new();
        collect_stmt_vars(st, &mut r);
        let c = r.iter().filter(|&&v| v == var).count();
        if c > 0 {
            uses += c;
            if saw_store {
                crossed_store = true;
            }
        }
        match st {
            IrStmt::Assign { dst, .. } if *dst == var => {
                return (uses, false, crossed_store);
            }
            IrStmt::Store { .. } | IrStmt::ArrayStore { .. } => {
                saw_store = true;
            }
            IrStmt::CallStmt { ret_dst, .. } => {
                saw_store = true;
                if matches!(ret_dst, Some((d, _)) if *d == var) || matches!(var, VarId::Reg(_)) {
                    return (uses, false, crossed_store);
                }
            }
            _ => {}
        }
    }

    let mut tr = BTreeSet::new();
    collect_term_vars(&blk.term, &mut tr);
    if tr.contains(&var) {
        uses += 1;
        if saw_store {
            crossed_store = true;
        }
    }
    let escapes = blk_live_out.map_or(false, |s| s.contains(&var));
    (uses, escapes, crossed_store)
}

fn next_use_is_call_arg(blk: &crate::ir::IrBlock, start_idx: usize, var: VarId) -> bool {
    for st in &blk.stmts[start_idx..] {
        if let IrStmt::CallStmt { args, .. } = st {
            if args.iter().any(|a| a.references_var(var)) {
                return true;
            }
        }
        let mut r = Vec::new();
        collect_stmt_vars(st, &mut r);
        if r.contains(&var) {
            return false;
        }
        if let IrStmt::Assign { dst, .. } = st {
            if *dst == var {
                return false;
            }
        }
    }
    false
}

/// Inlines `tmp = call(...)` directly into `dst = tmp` or `return tmp` when `tmp` is dead after.
pub fn inline_single_use_calls(func: &mut IrFunction) {
    let (_, live_out) = compute_liveness(func);

    for (&baddr, blk) in func.blocks.iter_mut() {
        let blk_live_out = live_out.get(&baddr);
        let mut i = 0;
        while i < blk.stmts.len() {
            let call_info = if let IrStmt::CallStmt {
                target,
                args,
                ret_dst: Some((ret_var, ret_bits)),
            } = &blk.stmts[i]
            {
                Some((target.clone(), args.clone(), *ret_var, *ret_bits))
            } else {
                None
            };

            if let Some((target, args, rv, rb)) = call_info {
                // Case A: next statement is `dst = ret_var` (or uses `ret_var` once) and `ret_var` is unused later.
                if i + 1 < blk.stmts.len()
                    && !is_var_used_after_idx(blk, i + 2, rv, blk_live_out)
                {
                    let call_expr = Expr::Call {
                        target: target.clone(),
                        args: args.clone(),
                        ret_bits: rb,
                    };
                    let mut folded = false;
                    if let IrStmt::Assign {
                        dst,
                        bits,
                        value: Expr::Var { id, .. },
                    } = &blk.stmts[i + 1]
                    {
                        if *id == rv {
                            let new_dst = *dst;
                            let new_bits = *bits;
                            blk.stmts[i + 1] = IrStmt::Assign {
                                dst: new_dst,
                                bits: new_bits,
                                value: call_expr,
                            };
                            blk.stmts.remove(i);
                            folded = true;
                        }
                    } else if let IrStmt::Assign { dst, value, .. } = &mut blk.stmts[i + 1] {
                        if *dst != rv && count_var_in_expr(value, rv) == 1 {
                            *value = value.substitute(rv, &call_expr);
                            blk.stmts.remove(i);
                            folded = true;
                        }
                    }
                    if folded {
                        continue;
                    }
                }
                // Case B: last statement before `return ret_var`!
                if i + 1 == blk.stmts.len() {
                    if let Terminator::Return(Some(ret_e)) = &mut blk.term {
                        if count_var_in_expr(ret_e, rv) == 1 {
                            let call_expr = Expr::Call {
                                target,
                                args,
                                ret_bits: rb,
                            };
                            *ret_e = ret_e.substitute(rv, &call_expr);
                            blk.stmts.remove(i);
                            continue;
                        }
                    }
                }
            }
            i += 1;
        }
    }
}

/// Eliminates dead assignments and drops unused call return targets via exact cross-block liveness.
pub fn eliminate_dead_code(func: &mut IrFunction) -> bool {
    let (_, live_out) = compute_liveness(func);
    let addr_taken_offs = crate::analysis::stack::find_addr_taken_stack_offsets(func);
    let min_taken_off = addr_taken_offs.iter().copied().min();
    let mut removed_any = false;

    for (&baddr, blk) in func.blocks.iter_mut() {
        let mut live: BTreeSet<VarId> = live_out.get(&baddr).cloned().unwrap_or_default();
        collect_term_vars(&blk.term, &mut live);

        let mut keep = vec![true; blk.stmts.len()];
        for idx in (0..blk.stmts.len()).rev() {
            match &mut blk.stmts[idx] {
                IrStmt::Nop => {
                    keep[idx] = false;
                }
                IrStmt::Assign { dst, value, .. } => {
                    // Self-copy `x = x` is dead!
                    if let Expr::Var { id, .. } = value {
                        if id == dst {
                            keep[idx] = false;
                            removed_any = true;
                            continue;
                        }
                    }
                    // Preserve writes to stack slots that may be aliased by an `&stack_slot` array/struct pointer!
                    let may_be_aliased_stack = match (*dst, min_taken_off) {
                        (VarId::Stack(off), Some(min_off)) => off >= min_off && off < 0,
                        _ => false,
                    };
                    if !live.contains(dst) && !may_be_aliased_stack && !value.has_side_effects() {
                        keep[idx] = false;
                        removed_any = true;
                    } else {
                        live.remove(dst);
                        let mut r = Vec::new();
                        value.collect_vars(&mut r);
                        live.extend(r);
                    }
                }
                IrStmt::CallStmt {
                    target,
                    args,
                    ret_dst,
                } => {
                    if let Some((dst, _)) = *ret_dst {
                        let is_void_stdlib = matches!(
                            target,
                            CallTarget::Direct { name: Some(n), .. }
                                if lookup_stdlib_signature(n).map(|s| s.ret == CType::Void).unwrap_or(false)
                        );
                        if !live.contains(&dst) || is_void_stdlib {
                            *ret_dst = None;
                        } else {
                            live.remove(&dst);
                        }
                    }
                    if let CallTarget::Indirect(e) = target {
                        let mut r = Vec::new();
                        e.collect_vars(&mut r);
                        live.extend(r);
                    }
                    for a in args {
                        let mut r = Vec::new();
                        a.collect_vars(&mut r);
                        live.extend(r);
                    }
                }
                IrStmt::Store { addr, value, .. } => {
                    let mut r = Vec::new();
                    addr.collect_vars(&mut r);
                    value.collect_vars(&mut r);
                    live.extend(r);
                }
                IrStmt::ArrayStore {
                    base, index, value, ..
                } => {
                    let mut r = Vec::new();
                    base.collect_vars(&mut r);
                    index.collect_vars(&mut r);
                    value.collect_vars(&mut r);
                    live.extend(r);
                }
                IrStmt::FieldStore { base, value, .. } => {
                    let mut r = Vec::new();
                    base.collect_vars(&mut r);
                    value.collect_vars(&mut r);
                    live.extend(r);
                }
                IrStmt::SetFlags { .. } => {
                    keep[idx] = false;
                }
            }
        }

        let mut new_stmts = Vec::with_capacity(blk.stmts.len());
        for (st, k) in std::mem::take(&mut blk.stmts).into_iter().zip(keep) {
            if k {
                new_stmts.push(st);
            }
        }
        blk.stmts = new_stmts;
    }

    removed_any
}

/// Computes exact `(live_in, live_out)` sets per basic block.
pub fn compute_liveness(
    func: &IrFunction,
) -> (BTreeMap<u64, BTreeSet<VarId>>, BTreeMap<u64, BTreeSet<VarId>>) {
    let abi = abi_for(func.arch, func.is_windows_abi);
    let mut use_sets: BTreeMap<u64, BTreeSet<VarId>> = BTreeMap::new();
    let mut def_sets: BTreeMap<u64, BTreeSet<VarId>> = BTreeMap::new();

    for (&addr, blk) in &func.blocks {
        let mut uses = BTreeSet::new();
        let mut defs = BTreeSet::new();
        for st in &blk.stmts {
            let mut r = Vec::new();
            collect_stmt_vars(st, &mut r);
            for v in r {
                if !defs.contains(&v) {
                    uses.insert(v);
                }
            }
            match st {
                IrStmt::Assign { dst, .. } => {
                    defs.insert(*dst);
                }
                IrStmt::CallStmt { ret_dst, .. } => {
                    if let Some((d, _)) = ret_dst {
                        defs.insert(*d);
                    }
                    for &cr in abi.caller_saved {
                        defs.insert(VarId::Reg(cr));
                    }
                }
                _ => {}
            }
        }
        let mut tr = BTreeSet::new();
        collect_term_vars(&blk.term, &mut tr);
        for v in tr {
            if !defs.contains(&v) {
                uses.insert(v);
            }
        }
        use_sets.insert(addr, uses);
        def_sets.insert(addr, defs);
    }

    let mut live_in: BTreeMap<u64, BTreeSet<VarId>> = BTreeMap::new();
    let mut live_out: BTreeMap<u64, BTreeSet<VarId>> = BTreeMap::new();

    let mut changed = true;
    while changed {
        changed = false;
        for (&addr, blk) in func.blocks.iter().rev() {
            let mut out = BTreeSet::new();
            for s in blk.term.successors() {
                if let Some(s_in) = live_in.get(&s) {
                    out.extend(s_in.iter().copied());
                }
            }
            let defs = &def_sets[&addr];
            let mut new_in = use_sets[&addr].clone();
            for &v in &out {
                if !defs.contains(&v) {
                    new_in.insert(v);
                }
            }
            if live_out.get(&addr) != Some(&out) || live_in.get(&addr) != Some(&new_in) {
                live_out.insert(addr, out);
                live_in.insert(addr, new_in);
                changed = true;
            }
        }
    }

    (live_in, live_out)
}

/// Collapses empty jump-only trampoline blocks to simplify CFG structuring.
pub fn collapse_empty_trampolines(func: &mut IrFunction) {
    let mut redirects: HashMap<u64, u64> = HashMap::new();
    for (&addr, blk) in &func.blocks {
        if addr == func.entry {
            continue;
        }
        if blk.stmts.is_empty() {
            if let Terminator::Jump(target) = blk.term {
                if target != addr && func.blocks.contains_key(&target) {
                    redirects.insert(addr, target);
                }
            }
        }
    }
    if redirects.is_empty() {
        return;
    }

    let resolve = |mut t: u64| -> u64 {
        let mut guard = 0;
        while let Some(&next) = redirects.get(&t) {
            t = next;
            guard += 1;
            if guard > 32 {
                break;
            }
        }
        t
    };

    for blk in func.blocks.values_mut() {
        match &mut blk.term {
            Terminator::Jump(t) => *t = resolve(*t),
            Terminator::Branch {
                true_target,
                false_target,
                ..
            } => {
                *true_target = resolve(*true_target);
                *false_target = resolve(*false_target);
            }
            Terminator::Switch { cases, default, .. } => {
                for (_, t) in cases.iter_mut() {
                    *t = resolve(*t);
                }
                if let Some(d) = default {
                    *d = resolve(*d);
                }
            }
            _ => {}
        }
    }
    crate::cfg::prune_unreachable(func);
}

fn apply_env(expr: &Expr, env: &HashMap<VarId, Expr>) -> Expr {
    match expr {
        Expr::Var { id, .. } => env.get(id).cloned().unwrap_or_else(|| expr.clone()),
        Expr::AddrOf(e) => Expr::AddrOf(Box::new(apply_env(e, env))),
        Expr::Load { addr, bits, signed } => Expr::Load {
            addr: Box::new(apply_env(addr, env)),
            bits: *bits,
            signed: *signed,
        },
        Expr::ArrayIndex {
            base,
            index,
            elem_bits,
            elem_signed,
        } => Expr::ArrayIndex {
            base: Box::new(apply_env(base, env)),
            index: Box::new(apply_env(index, env)),
            elem_bits: *elem_bits,
            elem_signed: *elem_signed,
        },
        Expr::Unary { op, expr, bits } => Expr::Unary {
            op: *op,
            expr: Box::new(apply_env(expr, env)),
            bits: *bits,
        },
        Expr::Binary { op, lhs, rhs, bits } => Expr::Binary {
            op: *op,
            lhs: Box::new(apply_env(lhs, env)),
            rhs: Box::new(apply_env(rhs, env)),
            bits: *bits,
        },
        Expr::Compare { op, lhs, rhs } => Expr::Compare {
            op: *op,
            lhs: Box::new(apply_env(lhs, env)),
            rhs: Box::new(apply_env(rhs, env)),
        },
        Expr::Cast { expr, ty, is_sext } => Expr::Cast {
            expr: Box::new(apply_env(expr, env)),
            ty: ty.clone(),
            is_sext: *is_sext,
        },
        Expr::Ternary {
            cond,
            then_expr,
            else_expr,
            bits,
        } => Expr::Ternary {
            cond: Box::new(apply_env(cond, env)),
            then_expr: Box::new(apply_env(then_expr, env)),
            else_expr: Box::new(apply_env(else_expr, env)),
            bits: *bits,
        },
        Expr::Call {
            target,
            args,
            ret_bits,
        } => Expr::Call {
            target: match target {
                CallTarget::Direct { addr, name } => CallTarget::Direct {
                    addr: *addr,
                    name: name.clone(),
                },
                CallTarget::Indirect(e) => CallTarget::Indirect(Box::new(apply_env(e, env))),
            },
            args: args.iter().map(|a| apply_env(a, env)).collect(),
            ret_bits: *ret_bits,
        },
        other => other.clone(),
    }
}


fn collect_stmt_vars(st: &IrStmt, out: &mut Vec<VarId>) {
    match st {
        IrStmt::Assign { value, .. } => value.collect_vars(out),
        IrStmt::Store { addr, value, .. } => {
            addr.collect_vars(out);
            value.collect_vars(out);
        }
        IrStmt::ArrayStore {
            base, index, value, ..
        } => {
            base.collect_vars(out);
            index.collect_vars(out);
            value.collect_vars(out);
        }
        IrStmt::FieldStore { base, value, .. } => {
            base.collect_vars(out);
            value.collect_vars(out);
        }
        IrStmt::SetFlags { lhs, rhs, .. } => {
            lhs.collect_vars(out);
            rhs.collect_vars(out);
        }
        IrStmt::CallStmt { target, args, .. } => {
            if let CallTarget::Indirect(e) = target {
                e.collect_vars(out);
            }
            for a in args {
                a.collect_vars(out);
            }
        }
        IrStmt::Nop => {}
    }
}

fn collect_term_vars(term: &Terminator, out: &mut BTreeSet<VarId>) {
    let mut v = Vec::new();
    match term {
        Terminator::Branch { cond, .. } => cond.collect_vars(&mut v),
        Terminator::Switch { expr, .. } | Terminator::IndirectJump(expr) => {
            expr.collect_vars(&mut v);
        }
        Terminator::Return(Some(e)) => e.collect_vars(&mut v),
        _ => {}
    }
    out.extend(v);
}

fn is_var_used_after_idx(
    blk: &crate::ir::IrBlock,
    start_idx: usize,
    var: VarId,
    blk_live_out: Option<&BTreeSet<VarId>>,
) -> bool {
    for st in &blk.stmts[start_idx..] {
        let mut r = Vec::new();
        collect_stmt_vars(st, &mut r);
        if r.contains(&var) {
            return true;
        }
        match st {
            IrStmt::Assign { dst, .. } if *dst == var => return false,
            IrStmt::CallStmt { ret_dst, .. } => {
                if matches!(ret_dst, Some((d, _)) if *d == var) || matches!(var, VarId::Reg(_)) {
                    return false;
                }
            }
            _ => {}
        }
    }
    let mut tr = BTreeSet::new();
    collect_term_vars(&blk.term, &mut tr);
    if tr.contains(&var) {
        return true;
    }
    blk_live_out.map_or(false, |s| s.contains(&var))
}

fn count_var_in_expr(e: &Expr, target: VarId) -> usize {
    let mut v = Vec::new();
    e.collect_vars(&mut v);
    v.into_iter().filter(|&x| x == target).count()
}
