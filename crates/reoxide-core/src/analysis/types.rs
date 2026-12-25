use crate::ir::abi::{is_float_reg_id, lookup_stdlib_signature};
use crate::ir::{BinOp, CallTarget, CType, Expr, IrFunction, IrStmt, Terminator, VarId};
use std::collections::{BTreeSet, HashMap};

/// Inferred interprocedural signature for an internal function in the same binary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InferredSig {
    pub params: Vec<CType>,
    pub ret: CType,
}

/// Infers idiomatic C types (`int`, `unsigned int`, `long`, `double`, `float`, `const int *`,
/// `const double *`, `char *`, etc.) for all parameters, local variables, and return type.
pub fn infer_types(func: &mut IrFunction, known_sigs: &HashMap<String, InferredSig>) {
    let mut ptr_elem: HashMap<VarId, (u8, bool, bool)> = HashMap::new(); // var -> (bits, signed, is_float)
    let mut ptr_written: BTreeSet<VarId> = BTreeSet::new();
    let mut widths: HashMap<VarId, u8> = HashMap::new();
    let mut signed_hint: HashMap<VarId, bool> = HashMap::new();
    let mut float_vars: HashMap<VarId, u8> = HashMap::new();
    let mut explicit_ty: HashMap<VarId, CType> = HashMap::new();

    // Seed from parameter initial widths / float flags.
    for p in &func.params {
        if p.ty.is_float() {
            float_vars.insert(p.id, p.ty.bit_width().max(32));
        } else if !matches!(p.ty, CType::Unknown(_)) {
            explicit_ty.insert(p.id, p.ty.clone());
        }
        widths.insert(p.id, p.ty.bit_width().max(32));
    }

    // Seed already-known struct pointer types if re-running type inference.
    for (&v, ty) in &func.var_types {
        if matches!(ty, CType::Ptr { inner, .. } if matches!(inner.as_ref(), CType::Struct(_))) {
            explicit_ty.insert(v, ty.clone());
        }
    }

    // Run 2 quick passes so float-ness propagates from `sum = 0.0` / `FAdd` -> `sum += a[i] * b[i]` -> `a: const double *`!
    for _ in 0..2 {
        for blk in func.blocks.values() {
            for st in &blk.stmts {
                match st {
                    IrStmt::Assign { dst, bits, value } => {
                        update_width(&mut widths, *dst, *bits);
                        let dst_is_fp_reg = matches!(dst, VarId::Reg(r) if is_float_reg_id(*r));
                        if dst_is_fp_reg {
                            float_vars
                                .entry(*dst)
                                .and_modify(|b| *b = (*b).max(*bits))
                                .or_insert((*bits).max(32));
                        }
                        if expr_is_float(value, &float_vars, known_sigs) {
                            let fb = value.bits().max(*bits).max(32);
                            float_vars.insert(*dst, fb);
                        }
                        if let Expr::Var { id: src_id, .. } = value {
                            if let Some(&pe) = ptr_elem.get(dst) {
                                ptr_elem.entry(*src_id).or_insert(pe);
                            } else if let Some(&pe) = ptr_elem.get(src_id) {
                                ptr_elem.entry(*dst).or_insert(pe);
                            }
                            if let Some(ety) = explicit_ty.get(dst).cloned() {
                                explicit_ty.entry(*src_id).or_insert(ety);
                            } else if let Some(ety) = explicit_ty.get(src_id).cloned() {
                                explicit_ty.entry(*dst).or_insert(ety);
                            }
                        }
                        if let Expr::StringLit(_) = value {
                            explicit_ty.insert(*dst, CType::char_ptr(true));
                        }
                        if let Expr::Call {
                            target: CallTarget::Direct { name: Some(n), .. },
                            ..
                        } = value
                        {
                            if let Some(sig) = lookup_stdlib_signature(n) {
                                if sig.ret != CType::Void {
                                    refine_explicit_type(&mut explicit_ty, *dst, sig.ret);
                                }
                            } else if let Some(sig) = known_sigs.get(n)
                                && sig.ret != CType::Void
                            {
                                refine_explicit_type(&mut explicit_ty, *dst, sig.ret.clone());
                            }
                        }
                        let expect_f = dst_is_fp_reg || float_vars.contains_key(dst);
                        collect_expr_type_clues(
                            value,
                            expect_f,
                            &mut ptr_elem,
                            &mut widths,
                            &mut signed_hint,
                            &mut float_vars,
                            &mut explicit_ty,
                            known_sigs,
                        );
                    }
                    IrStmt::Store { addr, bits, value } => {
                        let val_f = expr_is_float(value, &float_vars, known_sigs);
                        if let Expr::Var { id, .. } = addr {
                            ptr_elem.insert(*id, (*bits, true, val_f));
                            ptr_written.insert(*id);
                        }
                        collect_expr_type_clues(
                            addr,
                            false,
                            &mut ptr_elem,
                            &mut widths,
                            &mut signed_hint,
                            &mut float_vars,
                            &mut explicit_ty,
                            known_sigs,
                        );
                        collect_expr_type_clues(
                            value,
                            val_f,
                            &mut ptr_elem,
                            &mut widths,
                            &mut signed_hint,
                            &mut float_vars,
                            &mut explicit_ty,
                            known_sigs,
                        );
                    }
                    IrStmt::ArrayStore {
                        base,
                        index,
                        elem_bits,
                        value,
                    } => {
                        let val_f = expr_is_float(value, &float_vars, known_sigs);
                        if let Expr::Var { id, .. } = base {
                            ptr_elem.insert(*id, (*elem_bits, true, val_f));
                            ptr_written.insert(*id);
                        }
                        collect_expr_type_clues(
                            index,
                            false,
                            &mut ptr_elem,
                            &mut widths,
                            &mut signed_hint,
                            &mut float_vars,
                            &mut explicit_ty,
                            known_sigs,
                        );
                        collect_expr_type_clues(
                            value,
                            val_f,
                            &mut ptr_elem,
                            &mut widths,
                            &mut signed_hint,
                            &mut float_vars,
                            &mut explicit_ty,
                            known_sigs,
                        );
                    }
                    IrStmt::FieldStore { base, value, .. } => {
                        collect_expr_type_clues(
                            base,
                            false,
                            &mut ptr_elem,
                            &mut widths,
                            &mut signed_hint,
                            &mut float_vars,
                            &mut explicit_ty,
                            known_sigs,
                        );
                        collect_expr_type_clues(
                            value,
                            false,
                            &mut ptr_elem,
                            &mut widths,
                            &mut signed_hint,
                            &mut float_vars,
                            &mut explicit_ty,
                            known_sigs,
                        );
                    }
                    IrStmt::CallStmt {
                        target,
                        args,
                        ret_dst,
                    } => {
                        if let CallTarget::Direct { name: Some(n), .. } = target {
                            if let Some(sig) = lookup_stdlib_signature(n) {
                                if let Some((dst, _)) = ret_dst
                                    && sig.ret != CType::Void
                                {
                                    refine_explicit_type(&mut explicit_ty, *dst, sig.ret.clone());
                                }
                                for (a, pty) in args.iter().zip(sig.params.iter()) {
                                    if let Expr::Var { id, .. } = a {
                                        refine_explicit_type(&mut explicit_ty, *id, pty.clone());
                                    }
                                }
                            } else if let Some(sig) = known_sigs.get(n) {
                                if let Some((dst, _)) = ret_dst
                                    && sig.ret != CType::Void
                                {
                                    refine_explicit_type(&mut explicit_ty, *dst, sig.ret.clone());
                                }
                                for (a, pty) in args.iter().zip(sig.params.iter()) {
                                    if let Expr::Var { id, .. } = a
                                        && !matches!(pty, CType::Unknown(_))
                                    {
                                        refine_explicit_type(&mut explicit_ty, *id, pty.clone());
                                    }
                                }
                            }
                        }
                        for a in args {
                            collect_expr_type_clues(
                                a,
                                false,
                                &mut ptr_elem,
                                &mut widths,
                                &mut signed_hint,
                                &mut float_vars,
                                &mut explicit_ty,
                                known_sigs,
                            );
                        }
                    }
                    _ => {}
                }
            }
            match &blk.term {
                Terminator::Branch { cond, .. } => collect_expr_type_clues(
                    cond,
                    false,
                    &mut ptr_elem,
                    &mut widths,
                    &mut signed_hint,
                    &mut float_vars,
                    &mut explicit_ty,
                    known_sigs,
                ),
                Terminator::Switch { expr, .. } | Terminator::IndirectJump(expr) => {
                    collect_expr_type_clues(
                        expr,
                        false,
                        &mut ptr_elem,
                        &mut widths,
                        &mut signed_hint,
                        &mut float_vars,
                        &mut explicit_ty,
                        known_sigs,
                    );
                }
                Terminator::Return(Some(e)) => collect_expr_type_clues(
                    e,
                    func.ret_type.is_float(),
                    &mut ptr_elem,
                    &mut widths,
                    &mut signed_hint,
                    &mut float_vars,
                    &mut explicit_ty,
                    known_sigs,
                ),
                _ => {}
            }
        }
    }

    // Build final variable type map.
    let mut all_vars: BTreeSet<VarId> = BTreeSet::new();
    all_vars.extend(widths.keys().copied());
    all_vars.extend(ptr_elem.keys().copied());
    all_vars.extend(float_vars.keys().copied());
    all_vars.extend(explicit_ty.keys().copied());

    for var in all_vars {
        let ty = if let Some(ety) = explicit_ty.get(&var) {
            ety.clone()
        } else if let Some(&(ebits, esigned, is_float)) = ptr_elem.get(&var) {
            let is_const = !ptr_written.contains(&var);
            let inner = if is_float {
                CType::Float { bits: ebits }
            } else if ebits == 8 {
                CType::i8()
            } else {
                CType::Int {
                    bits: ebits,
                    signed: esigned,
                }
            };
            CType::ptr(inner, is_const)
        } else if let Some(&fbits) = float_vars.get(&var) {
            CType::Float { bits: fbits }
        } else {
            let w = widths.get(&var).copied().unwrap_or(32);
            let signed = signed_hint.get(&var).copied().unwrap_or(true);
            CType::Int { bits: w, signed }
        };
        func.var_types.insert(var, ty);
    }

    // Update parameter types.
    for p in &mut func.params {
        if let Some(ty) = func.var_types.get(&p.id) {
            p.ty = ty.clone();
        } else if matches!(p.ty, CType::Unknown(_)) {
            p.ty = CType::i32();
        }
    }

    // Refine function return type.
    if func.ret_type != CType::Void {
        let mut inferred_ret: Option<CType> = None;
        for blk in func.blocks.values() {
            if let Terminator::Return(Some(e)) = &blk.term {
                let t = expr_type(e, &func.var_types, known_sigs);
                inferred_ret = Some(match inferred_ret {
                    None => t,
                    Some(prev) => merge_types(prev, t),
                });
            }
        }
        if let Some(rt) = inferred_ret {
            func.ret_type = rt;
        } else if let CType::Unknown(b) = func.ret_type {
            func.ret_type = CType::Int {
                bits: if b == 0 { 32 } else { b },
                signed: true,
            };
        }
    }
}

fn expr_is_float(
    e: &Expr,
    float_vars: &HashMap<VarId, u8>,
    known_sigs: &HashMap<String, InferredSig>,
) -> bool {
    match e {
        Expr::FloatLit { .. } => true,
        Expr::Var { id, .. } => {
            matches!(id, VarId::Reg(r) if is_float_reg_id(*r)) || float_vars.contains_key(id)
        }
        Expr::Binary { op, .. } => op.is_float(),
        Expr::Cast { ty, .. } => ty.is_float(),
        Expr::FieldAccess { is_float, .. } => *is_float,
        Expr::Call {
            target: CallTarget::Direct { name: Some(n), .. },
            ..
        } => known_sigs
            .get(n)
            .map(|s| s.ret.is_float())
            .unwrap_or(false),
        Expr::Ternary {
            then_expr,
            else_expr,
            ..
        } => {
            expr_is_float(then_expr, float_vars, known_sigs)
                || expr_is_float(else_expr, float_vars, known_sigs)
        }
        _ => false,
    }
}

fn update_width(widths: &mut HashMap<VarId, u8>, var: VarId, bits: u8) {
    if bits == 0 {
        return;
    }
    widths
        .entry(var)
        .and_modify(|cur| {
            if *cur == 64 && bits == 32 {
                *cur = 32;
            } else if *cur < bits && bits != 64 {
                *cur = bits;
            }
        })
        .or_insert(bits);
}

#[allow(clippy::too_many_arguments)]
fn collect_expr_type_clues(
    expr: &Expr,
    expect_float: bool,
    ptr_elem: &mut HashMap<VarId, (u8, bool, bool)>,
    widths: &mut HashMap<VarId, u8>,
    signed_hint: &mut HashMap<VarId, bool>,
    float_vars: &mut HashMap<VarId, u8>,
    explicit_ty: &mut HashMap<VarId, CType>,
    known_sigs: &HashMap<String, InferredSig>,
) {
    match expr {
        Expr::Var { id, bits } => {
            update_width(widths, *id, *bits);
            if expect_float || matches!(id, VarId::Reg(r) if is_float_reg_id(*r)) {
                float_vars.entry(*id).or_insert((*bits).max(32));
            }
        }
        Expr::Load { addr, bits, signed } => {
            if let Expr::Var { id, .. } = addr.as_ref() {
                ptr_elem
                    .entry(*id)
                    .and_modify(|e| {
                        if expect_float {
                            e.2 = true;
                        }
                    })
                    .or_insert((*bits, *signed, expect_float));
            } else if let Expr::Binary {
                op: BinOp::Add,
                lhs,
                rhs,
                ..
            } = addr.as_ref()
            {
                if let (
                    Expr::Var {
                        id: base_id @ VarId::Param(_),
                        ..
                    },
                    Expr::Var { id: off_id, .. },
                ) = (lhs.as_ref(), rhs.as_ref())
                {
                    if !matches!(off_id, VarId::Param(_)) {
                        ptr_elem.entry(*base_id).or_insert((8, true, false));
                    }
                }
            }
            collect_expr_type_clues(
                addr,
                false,
                ptr_elem,
                widths,
                signed_hint,
                float_vars,
                explicit_ty,
                known_sigs,
            );
        }
        Expr::ArrayIndex {
            base,
            index,
            elem_bits,
            elem_signed,
        } => {
            if let Expr::Var { id, .. } = base.as_ref() {
                ptr_elem
                    .entry(*id)
                    .and_modify(|e| {
                        if expect_float {
                            e.2 = true;
                        }
                    })
                    .or_insert((*elem_bits, *elem_signed, expect_float));
            }
            collect_expr_type_clues(
                base,
                false,
                ptr_elem,
                widths,
                signed_hint,
                float_vars,
                explicit_ty,
                known_sigs,
            );
            collect_expr_type_clues(
                index,
                false,
                ptr_elem,
                widths,
                signed_hint,
                float_vars,
                explicit_ty,
                known_sigs,
            );
        }
        Expr::FieldAccess { base, .. } => {
            collect_expr_type_clues(
                base,
                false,
                ptr_elem,
                widths,
                signed_hint,
                float_vars,
                explicit_ty,
                known_sigs,
            );
        }
        Expr::Compare { op, lhs, rhs } => {
            let is_f = expr_is_float(lhs, float_vars, known_sigs)
                || expr_is_float(rhs, float_vars, known_sigs);
            if !is_f {
                if op.is_signed() {
                    if let Expr::Var { id, .. } = lhs.as_ref() {
                        signed_hint.insert(*id, true);
                    }
                    if let Expr::Var { id, .. } = rhs.as_ref() {
                        signed_hint.insert(*id, true);
                    }
                } else if op.is_unsigned() {
                    if let Expr::Var { id, .. } = lhs.as_ref() {
                        signed_hint.entry(*id).or_insert(false);
                    }
                    if let Expr::Var { id, .. } = rhs.as_ref() {
                        signed_hint.entry(*id).or_insert(false);
                    }
                }
            }
            collect_expr_type_clues(
                lhs,
                is_f,
                ptr_elem,
                widths,
                signed_hint,
                float_vars,
                explicit_ty,
                known_sigs,
            );
            collect_expr_type_clues(
                rhs,
                is_f,
                ptr_elem,
                widths,
                signed_hint,
                float_vars,
                explicit_ty,
                known_sigs,
            );
        }
        Expr::Binary { op, lhs, rhs, .. } => {
            let is_f = op.is_float();
            match op {
                BinOp::SDiv | BinOp::SRem | BinOp::Sar => {
                    if let Expr::Var { id, .. } = lhs.as_ref() {
                        signed_hint.insert(*id, true);
                    }
                }
                BinOp::UDiv | BinOp::URem | BinOp::Shr => {
                    if let Expr::Var { id, .. } = lhs.as_ref() {
                        signed_hint.entry(*id).or_insert(false);
                    }
                }
                _ => {}
            }
            collect_expr_type_clues(
                lhs,
                is_f,
                ptr_elem,
                widths,
                signed_hint,
                float_vars,
                explicit_ty,
                known_sigs,
            );
            collect_expr_type_clues(
                rhs,
                is_f,
                ptr_elem,
                widths,
                signed_hint,
                float_vars,
                explicit_ty,
                known_sigs,
            );
        }
        Expr::Unary { expr, .. } | Expr::AddrOf(expr) => {
            collect_expr_type_clues(
                expr,
                expect_float,
                ptr_elem,
                widths,
                signed_hint,
                float_vars,
                explicit_ty,
                known_sigs,
            );
        }
        Expr::Cast { expr, .. } => {
            collect_expr_type_clues(
                expr,
                false,
                ptr_elem,
                widths,
                signed_hint,
                float_vars,
                explicit_ty,
                known_sigs,
            );
        }
        Expr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            collect_expr_type_clues(
                cond,
                false,
                ptr_elem,
                widths,
                signed_hint,
                float_vars,
                explicit_ty,
                known_sigs,
            );
            collect_expr_type_clues(
                then_expr,
                expect_float,
                ptr_elem,
                widths,
                signed_hint,
                float_vars,
                explicit_ty,
                known_sigs,
            );
            collect_expr_type_clues(
                else_expr,
                expect_float,
                ptr_elem,
                widths,
                signed_hint,
                float_vars,
                explicit_ty,
                known_sigs,
            );
        }
        Expr::Call { target, args, .. } => {
            if let CallTarget::Direct { name: Some(n), .. } = target {
                if let Some(sig) = lookup_stdlib_signature(n) {
                    for (a, pty) in args.iter().zip(sig.params.iter()) {
                        if let Expr::Var { id, .. } = a {
                            refine_explicit_type(explicit_ty, *id, pty.clone());
                        }
                    }
                } else if let Some(sig) = known_sigs.get(n) {
                    for (a, pty) in args.iter().zip(sig.params.iter()) {
                        if let Expr::Var { id, .. } = a
                            && !matches!(pty, CType::Unknown(_))
                        {
                            refine_explicit_type(explicit_ty, *id, pty.clone());
                        }
                    }
                }
            }
            for a in args {
                collect_expr_type_clues(
                    a,
                    false,
                    ptr_elem,
                    widths,
                    signed_hint,
                    float_vars,
                    explicit_ty,
                    known_sigs,
                );
            }
        }
        _ => {}
    }
}

pub fn expr_type(
    e: &Expr,
    var_types: &HashMap<VarId, CType>,
    known_sigs: &HashMap<String, InferredSig>,
) -> CType {
    match e {
        Expr::Var { id, bits } => var_types.get(id).cloned().unwrap_or(CType::Int {
            bits: *bits,
            signed: true,
        }),
        // Integer literals promote to `int` in C expressions.
        Expr::IntLit { .. } => CType::i32(),
        Expr::FloatLit { bits, .. } => CType::Float { bits: *bits },
        Expr::StringLit(_) => CType::char_ptr(true),
        Expr::Compare { .. } => CType::i32(),
        Expr::FieldAccess { bits, is_float, .. } => {
            if *is_float {
                CType::Float { bits: *bits }
            } else {
                CType::Int {
                    bits: *bits,
                    signed: true,
                }
            }
        }
        Expr::ArrayIndex {
            elem_bits,
            elem_signed,
            ..
        }
        | Expr::Load {
            bits: elem_bits,
            signed: elem_signed,
            ..
        } => CType::Int {
            bits: *elem_bits,
            signed: *elem_signed,
        },
        Expr::Cast { ty, .. } => ty.clone(),
        Expr::Call {
            target: CallTarget::Direct { name: Some(n), .. },
            ..
        } => {
            if let Some(sig) = lookup_stdlib_signature(n) {
                sig.ret
            } else if let Some(sig) = known_sigs.get(n) {
                sig.ret.clone()
            } else {
                // Unknown external callee: C's implicit default return type is `int`.
                CType::i32()
            }
        }
        Expr::Ternary {
            then_expr,
            else_expr,
            ..
        } => merge_types(
            expr_type(then_expr, var_types, known_sigs),
            expr_type(else_expr, var_types, known_sigs),
        ),
        Expr::Binary { op, bits, .. } if op.is_float() => CType::Float { bits: *bits },
        Expr::Unary {
            op: crate::ir::UnOp::Neg,
            expr,
            bits,
        } => {
            if expr_type(expr, var_types, known_sigs).is_float() {
                CType::Float { bits: *bits }
            } else {
                CType::Int {
                    bits: *bits,
                    signed: true,
                }
            }
        }
        Expr::Binary { bits, .. } | Expr::Unary { bits, .. } => CType::Int {
            bits: *bits,
            signed: true,
        },
        _ => CType::i32(),
    }
}

fn merge_types(a: CType, b: CType) -> CType {
    if a == b {
        return a;
    }
    if a.is_float() {
        return a;
    }
    if b.is_float() {
        return b;
    }
    if a.is_pointer() {
        return a;
    }
    if b.is_pointer() {
        return b;
    }
    if matches!(a, CType::Unknown(_)) {
        return b;
    }
    if matches!(b, CType::Unknown(_)) {
        return a;
    }
    if a.bit_width() >= b.bit_width() {
        a
    } else {
        b
    }
}

/// Refines an explicit type hint without letting generic `void *` / `const void *` parameters
/// (e.g. `free`, `memcpy`) downgrade a more specific pointer type (e.g. `char *`, `Node *`).
fn refine_explicit_type(map: &mut HashMap<VarId, CType>, id: VarId, incoming: CType) {
    if let Some(existing) = map.get(&id)
        && let (
            CType::Ptr {
                inner: e_in,
                is_const: e_const,
            },
            CType::Ptr {
                inner: i_in,
                is_const: i_const,
            },
        ) = (existing, &incoming)
    {
        let e_is_void = matches!(e_in.as_ref(), CType::Void);
        let i_is_void = matches!(i_in.as_ref(), CType::Void);
        let merged_const = *e_const && *i_const;
        let merged_inner = if !e_is_void && i_is_void {
            e_in.clone()
        } else {
            i_in.clone()
        };
        map.insert(
            id,
            CType::Ptr {
                inner: merged_inner,
                is_const: merged_const,
            },
        );
        return;
    }
    map.insert(id, incoming);
}
