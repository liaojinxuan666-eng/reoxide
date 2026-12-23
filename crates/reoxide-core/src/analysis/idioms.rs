use crate::analysis::types::InferredSig;
use crate::ir::abi::{is_float_reg_id, lookup_stdlib_signature};
use crate::ir::{BinOp, CallTarget, Expr, IrFunction, IrStmt, Terminator, VarId};
use crate::loader::BinaryImage;
use std::collections::HashMap;

/// Recovers high-level C idioms from lowered compiler patterns:
/// - Array indexing `*(T*)(base + idx * sizeof(T))` -> `base[idx]`
/// - Array offset indexing `*(T*)(base + (idx + k) * sizeof(T))` -> `base[idx + k]`
/// - Constant-offset indexing `*(T*)(base + k * sizeof(T))` -> `base[k]`
/// - String literal, IEEE-754 float literal & global symbol resolution from folded address constants
/// - Signed division by power-of-2 (`(x + (x >> 31)) >> 1` -> `x / 2`)
pub fn recover_idioms(
    func: &mut IrFunction,
    image: &BinaryImage,
    known_sigs: &HashMap<String, InferredSig>,
) {
    for blk in func.blocks.values_mut() {
        let mut new_stmts = Vec::with_capacity(blk.stmts.len());
        for st in std::mem::take(&mut blk.stmts) {
            let transformed = match st {
                IrStmt::Assign { dst, bits, value } => {
                    let mut val = rewrite_expr_idioms(&value, image, known_sigs);
                    if matches!(dst, VarId::Reg(r) if is_float_reg_id(r)) {
                        val = try_fold_rodata_float(&val, image);
                    }
                    IrStmt::Assign {
                        dst,
                        bits,
                        value: val,
                    }
                }
                IrStmt::Store { addr, bits, value } => {
                    let clean_addr = rewrite_expr_idioms(&addr, image, known_sigs);
                    let clean_val = rewrite_expr_idioms(&value, image, known_sigs);
                    if let Some((base, index)) = extract_array_access(&clean_addr, bits) {
                        IrStmt::ArrayStore {
                            base,
                            index,
                            elem_bits: bits,
                            value: clean_val,
                        }
                    } else {
                        IrStmt::Store {
                            addr: clean_addr,
                            bits,
                            value: clean_val,
                        }
                    }
                }
                IrStmt::ArrayStore {
                    base,
                    index,
                    elem_bits,
                    value,
                } => IrStmt::ArrayStore {
                    base: rewrite_expr_idioms(&base, image, known_sigs),
                    index: rewrite_expr_idioms(&index, image, known_sigs),
                    elem_bits,
                    value: rewrite_expr_idioms(&value, image, known_sigs),
                },
                IrStmt::FieldStore {
                    base,
                    field,
                    is_arrow,
                    bits,
                    value,
                } => IrStmt::FieldStore {
                    base: rewrite_expr_idioms(&base, image, known_sigs),
                    field,
                    is_arrow,
                    bits,
                    value: rewrite_expr_idioms(&value, image, known_sigs),
                },
                IrStmt::CallStmt {
                    target,
                    args,
                    ret_dst,
                } => {
                    let new_target = normalize_call_target(target, image, known_sigs);
                    let new_args = fold_call_args(&new_target, &args, image, known_sigs);
                    IrStmt::CallStmt {
                        target: new_target,
                        args: new_args,
                        ret_dst,
                    }
                }
                other => other,
            };
            new_stmts.push(transformed);
        }
        blk.stmts = new_stmts;

        match &mut blk.term {
            Terminator::Branch { cond, .. } => *cond = rewrite_expr_idioms(cond, image, known_sigs),
            Terminator::Switch { expr, .. } | Terminator::IndirectJump(expr) => {
                *expr = rewrite_expr_idioms(expr, image, known_sigs);
            }
            Terminator::Return(Some(e)) => *e = rewrite_expr_idioms(e, image, known_sigs),
            _ => {}
        }
    }
}

fn try_fold_rodata_float(expr: &Expr, image: &BinaryImage) -> Expr {
    match expr {
        Expr::Load { addr, bits, .. } => {
            if let Expr::IntLit { value: va, .. } = addr.as_ref() {
                if *va > 0 {
                    let va_u = *va as u64;
                    if let Some(sec) = image.section_containing(va_u) {
                        let is_const_pool = (!sec.writable && !sec.is_nobits)
                            || (sec.name == ".sdata"
                                && !sec.is_nobits
                                && image
                                    .symbol_at(va_u)
                                    .map(|s| s.name.starts_with('.'))
                                    .unwrap_or(true));
                        if is_const_pool {
                            if *bits == 64 {
                                if let Some(b) = image.read_bytes(va_u, 8) {
                                    let v = f64::from_le_bytes([
                                        b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
                                    ]);
                                    if v.is_finite() {
                                        return Expr::FloatLit { value: v, bits: 64 };
                                    }
                                }
                            } else if *bits == 32 {
                                if let Some(b) = image.read_bytes(va_u, 4) {
                                    let v = f32::from_le_bytes([b[0], b[1], b[2], b[3]]) as f64;
                                    if v.is_finite() {
                                        return Expr::FloatLit { value: v, bits: 32 };
                                    }
                                }
                            }
                        }
                    }
                }
            }
            expr.clone()
        }
        // Raw IEEE-754 bit pattern moved from GPR (e.g. ARM64 `movz/movk x8, #0x4009...; fmov d1, x8`
        // or RISC-V `fmv.d.x`).
        Expr::IntLit { value, bits: 64 } => {
            let raw = *value as u64;
            if raw == 0 {
                return Expr::FloatLit { value: 0.0, bits: 64 };
            }
            let exp = (raw >> 52) & 0x7FF;
            if exp > 0 && exp < 0x7FF {
                let v = f64::from_bits(raw);
                if v.is_finite() {
                    return Expr::FloatLit { value: v, bits: 64 };
                }
            }
            expr.clone()
        }
        Expr::IntLit { value, bits: 32 } => {
            let raw = *value as u32;
            if raw == 0 {
                return Expr::FloatLit { value: 0.0, bits: 32 };
            }
            let exp = (raw >> 23) & 0xFF;
            if exp > 0 && exp < 0xFF {
                let v = f32::from_bits(raw) as f64;
                if v.is_finite() {
                    return Expr::FloatLit { value: v, bits: 32 };
                }
            }
            expr.clone()
        }
        _ => expr.clone(),
    }
}

fn fold_call_args(
    target: &CallTarget,
    args: &[Expr],
    image: &BinaryImage,
    known_sigs: &HashMap<String, InferredSig>,
) -> Vec<Expr> {
    let callee_name = match target {
        CallTarget::Direct { name, .. } => name.as_deref(),
        CallTarget::Indirect(_) => None,
    };
    args.iter()
        .enumerate()
        .map(|(idx, a)| {
            let mut rewritten = rewrite_expr_idioms(a, image, known_sigs);
            let is_fp_arg = callee_name
                .map(|n| {
                    if let Some(sig) = known_sigs.get(n) {
                        sig.params.get(idx).map(|t| t.is_float()).unwrap_or(false)
                    } else if let Some(sig) = lookup_stdlib_signature(n) {
                        sig.params.get(idx).map(|t| t.is_float()).unwrap_or(false)
                    } else {
                        false
                    }
                })
                .unwrap_or(false);
            if is_fp_arg {
                rewritten = try_fold_rodata_float(&rewritten, image);
            }
            rewritten
        })
        .collect()
}

fn rewrite_expr_idioms(
    expr: &Expr,
    image: &BinaryImage,
    known_sigs: &HashMap<String, InferredSig>,
) -> Expr {
    match expr {
        // Resolve folded constant addresses into string literals or global symbols!
        Expr::IntLit { value, bits: 64 } if *value > 0x1000 => {
            if let Some(s) = image.read_cstring(*value as u64) {
                return Expr::StringLit(s);
            }
            expr.clone()
        }
        // Memory load -> try converting to clean `base[index]`!
        Expr::Load { addr, bits, signed } => {
            let clean_addr = rewrite_expr_idioms(addr, image, known_sigs);
            if let Some((base, index)) = extract_array_access(&clean_addr, *bits) {
                return Expr::ArrayIndex {
                    base: Box::new(base),
                    index: Box::new(index),
                    elem_bits: *bits,
                    elem_signed: *signed,
                };
            }
            Expr::Load {
                addr: Box::new(clean_addr),
                bits: *bits,
                signed: *signed,
            }
        }
        Expr::ArrayIndex {
            base,
            index,
            elem_bits,
            elem_signed,
        } => Expr::ArrayIndex {
            base: Box::new(rewrite_expr_idioms(base, image, known_sigs)),
            index: Box::new(rewrite_expr_idioms(index, image, known_sigs)),
            elem_bits: *elem_bits,
            elem_signed: *elem_signed,
        },
        Expr::Binary { op, lhs, rhs, bits } => {
            let mut l = rewrite_expr_idioms(lhs, image, known_sigs);
            let mut r = rewrite_expr_idioms(rhs, image, known_sigs);
            if op.is_float() {
                l = try_fold_rodata_float(&l, image);
                r = try_fold_rodata_float(&r, image);
            }

            // ARM64 remainder idiom: `a - (a / b) * b` or `a - b * (a / b)` -> `a % b`!
            if *op == BinOp::Sub {
                if let Some((rem_op, a, b)) = match_div_mul_remainder(&l, &r) {
                    return Expr::Binary {
                        op: rem_op,
                        lhs: Box::new(a),
                        rhs: Box::new(b),
                        bits: *bits,
                    };
                }
            }

            // Signed division by power-of-2:
            // - x86-64: `(x + (x >> 31)) >> 1`
            // - ARM64:  `(x >= 0 ? x : x + 1) >> 1`
            if *op == BinOp::Sar {
                if let Expr::IntLit { value: shift, .. } = &r {
                    if *shift >= 1 && *shift <= 16 {
                        if let Some(div_base) = match_signed_pow2_div(&l, *shift) {
                            return Expr::Binary {
                                op: BinOp::SDiv,
                                lhs: Box::new(div_base),
                                rhs: Box::new(Expr::int(1i64 << *shift, *bits)),
                                bits: *bits,
                            };
                        }
                    }
                }
            }

            // `StringLit + 0` (from ARM64 ADRP + ADD #0 or relocation) -> `StringLit`
            if *op == BinOp::Add {
                if let (Expr::StringLit(_), Expr::IntLit { value: 0, .. }) = (&l, &r) {
                    return l;
                }
            }

            Expr::Binary {
                op: *op,
                lhs: Box::new(l),
                rhs: Box::new(r),
                bits: *bits,
            }
        }
        Expr::Compare { op, lhs, rhs } => Expr::Compare {
            op: *op,
            lhs: Box::new(rewrite_expr_idioms(lhs, image, known_sigs)),
            rhs: Box::new(rewrite_expr_idioms(rhs, image, known_sigs)),
        },
        Expr::Unary { op, expr, bits } => Expr::Unary {
            op: *op,
            expr: Box::new(rewrite_expr_idioms(expr, image, known_sigs)),
            bits: *bits,
        },
        Expr::Cast { expr, ty, is_sext } => {
            let inner = rewrite_expr_idioms(expr, image, known_sigs);
            // Strip redundant cast around ArrayIndex of same width
            if let Expr::ArrayIndex { elem_bits, .. } = &inner {
                if *elem_bits == ty.bit_width() {
                    return inner;
                }
            }
            Expr::Cast {
                expr: Box::new(inner),
                ty: ty.clone(),
                is_sext: *is_sext,
            }
        }
        Expr::Ternary {
            cond,
            then_expr,
            else_expr,
            bits,
        } => Expr::Ternary {
            cond: Box::new(rewrite_expr_idioms(cond, image, known_sigs)),
            then_expr: Box::new(rewrite_expr_idioms(then_expr, image, known_sigs)),
            else_expr: Box::new(rewrite_expr_idioms(else_expr, image, known_sigs)),
            bits: *bits,
        },
        Expr::Call {
            target,
            args,
            ret_bits,
        } => {
            let new_target = normalize_call_target(target.clone(), image, known_sigs);
            let new_args = fold_call_args(&new_target, args, image, known_sigs);
            Expr::Call {
                target: new_target,
                args: new_args,
                ret_bits: *ret_bits,
            }
        }
        Expr::AddrOf(e) => Expr::AddrOf(Box::new(rewrite_expr_idioms(e, image, known_sigs))),
        other => other.clone(),
    }
}

fn normalize_call_target(
    target: CallTarget,
    image: &BinaryImage,
    known_sigs: &HashMap<String, InferredSig>,
) -> CallTarget {
    match target {
        CallTarget::Indirect(e) => {
            let rewritten = rewrite_expr_idioms(&e, image, known_sigs);
            if let Expr::GlobalSym { name, addr } = rewritten {
                CallTarget::Direct {
                    addr,
                    name: Some(name),
                }
            } else {
                CallTarget::Indirect(Box::new(rewritten))
            }
        }
        other => other,
    }
}

/// Extracts `(base, index)` from pointer arithmetic matching an array access of `elem_bits`.
/// Handles:
/// - `base + idx * elem_bytes`
/// - `base + (idx << log2(elem_bytes))`
/// - `(base + idx * elem_bytes) + k * elem_bytes`  -> `base[idx + k]`
/// - `base + (idx * elem_bytes + k * elem_bytes)`  -> `base[idx + k]`
/// - `base + idx` when `elem_bytes == 1` (`char *` / `uint8_t *`)
/// - `base + k * elem_bytes` when `k != 0` and `base` is a variable pointer -> `base[k]`
fn extract_array_access(addr: &Expr, elem_bits: u8) -> Option<(Expr, Expr)> {
    let elem_bytes = (elem_bits as i64 / 8).max(1);

    // Flatten additive chain `t1 + t2 + ... + c_const`.
    let mut terms: Vec<Expr> = Vec::new();
    let mut const_off: i64 = 0;
    flatten_add_sub(addr, false, &mut terms, &mut const_off);

    if terms.is_empty() {
        return None;
    }

    // Look for a scaled index term (`idx * elem_bytes` or `idx << log2(elem_bytes)`).
    if elem_bytes > 1 {
        let mut scaled_pos: Option<(usize, Expr)> = None;
        for (i, t) in terms.iter().enumerate() {
            if let Some(idx) = match_scaled_index(t, elem_bytes) {
                scaled_pos = Some((i, idx));
                break;
            }
        }
        if let Some((pos, idx_expr)) = scaled_pos {
            let mut rest = terms.clone();
            rest.remove(pos);
            if rest.is_empty() && const_off > 0x1000 {
                // Constant global array address folded into `const_off` (e.g. RV64 `auipc+addi` + `idx << 2`).
                return Some((Expr::int(const_off, 64), idx_expr));
            }
            if rest.len() == 1 {
                let base = strip_noop_cast(&rest[0]);
                if matches!(base, Expr::StringLit(_)) {
                    return None;
                }
                if const_off == 0 {
                    return Some((base, idx_expr));
                } else if const_off % elem_bytes == 0 {
                    let elem_delta = const_off / elem_bytes;
                    let adj_idx = if elem_delta > 0 {
                        Expr::Binary {
                            op: BinOp::Add,
                            lhs: Box::new(idx_expr),
                            rhs: Box::new(Expr::int(elem_delta, 32)),
                            bits: 32,
                        }
                    } else {
                        Expr::Binary {
                            op: BinOp::Sub,
                            lhs: Box::new(idx_expr),
                            rhs: Box::new(Expr::int(-elem_delta, 32)),
                            bits: 32,
                        }
                    };
                    return Some((base, adj_idx));
                }
            }
        }
    } else {
        // Byte array (`char *`): `base + idx` where one term is a 64-bit pointer/param and the other is index.
        if terms.len() == 2 && const_off == 0 {
            let (a, b) = (&terms[0], &terms[1]);
            if is_likely_index_expr(b) && is_likely_base_ptr(a) {
                return Some((strip_noop_cast(a), strip_index_cast(b)));
            }
            if is_likely_index_expr(a) && is_likely_base_ptr(b) {
                return Some((strip_noop_cast(b), strip_index_cast(a)));
            }
            // Both are plain variables: prefer Param as base!
            if matches!(a, Expr::Var { id: crate::ir::VarId::Param(_), .. }) {
                return Some((a.clone(), strip_index_cast(b)));
            }
            if matches!(b, Expr::Var { id: crate::ir::VarId::Param(_), .. }) {
                return Some((b.clone(), strip_index_cast(a)));
            }
        }
    }

    None
}

fn flatten_add_sub(expr: &Expr, negate: bool, terms: &mut Vec<Expr>, const_off: &mut i64) {
    match expr {
        Expr::IntLit { value, .. } => {
            if negate {
                *const_off = const_off.wrapping_sub(*value);
            } else {
                *const_off = const_off.wrapping_add(*value);
            }
        }
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } => {
            flatten_add_sub(lhs, negate, terms, const_off);
            flatten_add_sub(rhs, negate, terms, const_off);
        }
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
            ..
        } => {
            flatten_add_sub(lhs, negate, terms, const_off);
            flatten_add_sub(rhs, !negate, terms, const_off);
        }
        other => {
            if negate {
                terms.push(Expr::Unary {
                    op: crate::ir::UnOp::Neg,
                    expr: Box::new(other.clone()),
                    bits: other.bits(),
                });
            } else {
                terms.push(other.clone());
            }
        }
    }
}

fn match_scaled_index(expr: &Expr, elem_bytes: i64) -> Option<Expr> {
    let shift_needed = if elem_bytes > 0 && (elem_bytes as u64).is_power_of_two() {
        Some(elem_bytes.trailing_zeros() as i64)
    } else {
        None
    };

    match expr {
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
            ..
        } => {
            if let Expr::IntLit { value, .. } = rhs.as_ref() {
                if *value == elem_bytes {
                    return Some(strip_index_cast(lhs));
                }
            }
            if let Expr::IntLit { value, .. } = lhs.as_ref() {
                if *value == elem_bytes {
                    return Some(strip_index_cast(rhs));
                }
            }
            None
        }
        Expr::Binary {
            op: BinOp::Shl,
            lhs,
            rhs,
            ..
        } => {
            if let (Some(sh), Expr::IntLit { value, .. }) = (shift_needed, rhs.as_ref()) {
                if *value == sh {
                    return Some(strip_index_cast(lhs));
                }
            }
            None
        }
        _ => None,
    }
}

fn strip_index_cast(expr: &Expr) -> Expr {
    match expr {
        Expr::Cast { expr: inner, .. } => strip_index_cast(inner),
        Expr::Binary {
            op: op @ (BinOp::Add | BinOp::Sub),
            lhs,
            rhs,
            bits,
        } => Expr::Binary {
            op: *op,
            lhs: Box::new(strip_index_cast(lhs)),
            rhs: Box::new(strip_index_cast(rhs)),
            bits: (*bits).min(32),
        },
        other => other.clone(),
    }
}

fn strip_noop_cast(expr: &Expr) -> Expr {
    match expr {
        Expr::Cast { expr: inner, .. } => inner.as_ref().clone(),
        other => other.clone(),
    }
}

fn is_likely_index_expr(e: &Expr) -> bool {
    matches!(e, Expr::Cast { .. })
        || matches!(e, Expr::Var { bits, .. } if *bits <= 32)
}

fn is_likely_base_ptr(e: &Expr) -> bool {
    matches!(e, Expr::Var { bits: 64, .. } | Expr::GlobalSym { .. } | Expr::StringLit(_))
}

fn match_div_mul_remainder(lhs: &Expr, rhs: &Expr) -> Option<(BinOp, Expr, Expr)> {
    let Expr::Binary {
        op: BinOp::Mul,
        lhs: m1,
        rhs: m2,
        ..
    } = rhs
    else {
        return None;
    };
    let check = |div_e: &Expr, fac: &Expr| -> Option<(BinOp, Expr, Expr)> {
        if let Expr::Binary {
            op: dop @ (BinOp::SDiv | BinOp::UDiv),
            lhs: a,
            rhs: b,
            ..
        } = div_e
        {
            if a.as_ref() == lhs && b.as_ref() == fac {
                let rem_op = if *dop == BinOp::SDiv {
                    BinOp::SRem
                } else {
                    BinOp::URem
                };
                return Some((rem_op, lhs.clone(), fac.clone()));
            }
        }
        None
    };
    check(m1, m2).or_else(|| check(m2, m1))
}

fn match_signed_pow2_div(lhs: &Expr, shift: i64) -> Option<Expr> {
    let mask = (1i64 << shift) - 1;
    // ARM64 `csinc` pattern: `(x >= 0 ? x : x + mask)`
    if let Expr::Ternary {
        cond,
        then_expr,
        else_expr,
        ..
    } = lhs
    {
        if let Expr::Compare {
            op: crate::ir::CmpOp::SGe,
            lhs: cl,
            rhs: cr,
        } = cond.as_ref()
        {
            if cl == then_expr && matches!(cr.as_ref(), Expr::IntLit { value: 0, .. }) {
                if let Expr::Binary {
                    op: BinOp::Add,
                    lhs: el,
                    rhs: er,
                    ..
                } = else_expr.as_ref()
                {
                    if el == then_expr
                        && matches!(er.as_ref(), Expr::IntLit { value, .. } if *value == mask)
                    {
                        return Some((**then_expr).clone());
                    }
                }
            }
        }
    }

    // x86-64 Pattern: `x + (x >> 31)` for shift == 1 or `x + ((x >> 31) & mask)`
    if let Expr::Binary {
        op: BinOp::Add,
        lhs: a,
        rhs: b,
        ..
    } = lhs
    {
        if shift == 1 {
            if is_sign_bit_of(b, a) {
                return Some((**a).clone());
            }
            if is_sign_bit_of(a, b) {
                return Some((**b).clone());
            }
        }
        if is_sign_masked(b, a, mask) {
            return Some((**a).clone());
        }
        if is_sign_masked(a, b, mask) {
            return Some((**b).clone());
        }
    }
    None
}

fn is_sign_bit_of(cand: &Expr, x: &Expr) -> bool {
    match cand {
        Expr::Binary {
            op: BinOp::Shr | BinOp::Sar,
            lhs,
            rhs,
            ..
        } => {
            lhs.as_ref() == x
                && matches!(rhs.as_ref(), Expr::IntLit { value: 31 | 63, .. })
        }
        _ => false,
    }
}

fn is_sign_masked(cand: &Expr, x: &Expr, mask: i64) -> bool {
    match cand {
        Expr::Binary {
            op: BinOp::BitAnd,
            lhs,
            rhs,
            ..
        } => {
            matches!(rhs.as_ref(), Expr::IntLit { value, .. } if *value == mask)
                && is_sign_bit_of(lhs, x)
        }
        _ => false,
    }
}
