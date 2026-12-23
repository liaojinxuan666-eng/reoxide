use crate::ir::abi::is_float_reg_id;
use crate::ir::{
    BinOp, CallTarget, CType, Expr, IrFunction, IrStmt, StructDef, StructField, Terminator, VarId,
};
use std::collections::{BTreeMap, BTreeSet, HashMap};

#[derive(Debug, Clone)]
struct FieldAccessHint {
    bits: u8,
    signed: bool,
    is_float: bool,
    is_self_ptr: bool,
    is_written: bool,
}

/// Analyzes pointer variables accessed via constant byte offsets, synthesizes ABI-accurate
/// C `struct` definitions (including self-referential linked-list `Node` types), and rewrites
/// raw pointer loads/stores into clean `ptr->field` accesses.
pub fn recover_structs(func: &mut IrFunction) {
    // 1. Identify pointer variables used as dynamic arrays or incremented in pointer loops
    //    (those are arrays/iterators, NOT structs!).
    let mut array_like_vars: BTreeSet<VarId> = BTreeSet::new();
    let mut field_hints: HashMap<VarId, BTreeMap<i64, FieldAccessHint>> = HashMap::new();
    let mut ptr_written: BTreeSet<VarId> = BTreeSet::new();

    for blk in func.blocks.values() {
        for st in &blk.stmts {
            match st {
                IrStmt::Assign { dst, value, .. } => {
                    // Check for pointer arithmetic stride increment (`p = p + 4` / `p = p + 8`)
                    if let Expr::Binary {
                        op: BinOp::Add | BinOp::Sub,
                        lhs,
                        rhs,
                        ..
                    } = value
                    {
                        if matches!(lhs.as_ref(), Expr::Var { id, .. } if id == dst)
                            && matches!(rhs.as_ref(), Expr::IntLit { value: c, .. } if matches!(*c, 1 | 2 | 4 | 8))
                        {
                            array_like_vars.insert(*dst);
                        }
                    }

                    // Check for self-referential linked-list chase: `p = *(void **)(p + off)`!
                    let dst_is_float = matches!(dst, VarId::Reg(r) if is_float_reg_id(*r))
                        || func.var_types.get(dst).map_or(false, |t| t.is_float());
                    if let Expr::Load { addr, bits: 64, .. } = value {
                        if let Some((base_v, off)) = extract_base_const_offset(addr) {
                            if base_v == *dst && off >= 0 {
                                let entry = field_hints
                                    .entry(base_v)
                                    .or_default()
                                    .entry(off)
                                    .or_insert(FieldAccessHint {
                                        bits: 64,
                                        signed: false,
                                        is_float: false,
                                        is_self_ptr: true,
                                        is_written: false,
                                    });
                                entry.is_self_ptr = true;
                                continue;
                            }
                        }
                    }

                    collect_expr_accesses(
                        value,
                        dst_is_float,
                        &mut array_like_vars,
                        &mut field_hints,
                    );
                }
                IrStmt::Store { addr, bits, value } => {
                    let val_is_float = expr_looks_float(value, func);
                    if let Some((base_v, off)) = extract_base_const_offset(addr) {
                        if off >= 0 {
                            ptr_written.insert(base_v);
                            let entry = field_hints
                                .entry(base_v)
                                .or_default()
                                .entry(off)
                                .or_insert(FieldAccessHint {
                                    bits: *bits,
                                    signed: true,
                                    is_float: val_is_float,
                                    is_self_ptr: false,
                                    is_written: true,
                                });
                            entry.is_written = true;
                            if val_is_float {
                                entry.is_float = true;
                            }
                        }
                    } else {
                        collect_expr_accesses(addr, false, &mut array_like_vars, &mut field_hints);
                    }
                    collect_expr_accesses(
                        value,
                        val_is_float,
                        &mut array_like_vars,
                        &mut field_hints,
                    );
                }
                IrStmt::ArrayStore {
                    base, index, value, ..
                } => {
                    if let Expr::Var { id, .. } = base {
                        array_like_vars.insert(*id);
                    }
                    collect_expr_accesses(index, false, &mut array_like_vars, &mut field_hints);
                    collect_expr_accesses(value, false, &mut array_like_vars, &mut field_hints);
                }
                IrStmt::FieldStore { base, value, .. } => {
                    collect_expr_accesses(base, false, &mut array_like_vars, &mut field_hints);
                    collect_expr_accesses(value, false, &mut array_like_vars, &mut field_hints);
                }
                IrStmt::CallStmt { args, .. } => {
                    for a in args {
                        collect_expr_accesses(a, false, &mut array_like_vars, &mut field_hints);
                    }
                }
                _ => {}
            }
        }
        match &blk.term {
            Terminator::Branch { cond, .. } => {
                collect_expr_accesses(cond, false, &mut array_like_vars, &mut field_hints);
            }
            Terminator::Switch { expr, .. } | Terminator::IndirectJump(expr) => {
                collect_expr_accesses(expr, false, &mut array_like_vars, &mut field_hints);
            }
            Terminator::Return(Some(e)) => {
                let ret_f = func.ret_type.is_float();
                collect_expr_accesses(e, ret_f, &mut array_like_vars, &mut field_hints);
            }
            _ => {}
        }
    }

    // 2. Also detect pointer aliasing (`cur = head;` where `cur` is chased via `cur = cur->next`!).
    let mut alias_pairs: Vec<(VarId, VarId)> = Vec::new();
    for blk in func.blocks.values() {
        for st in &blk.stmts {
            if let IrStmt::Assign {
                dst,
                value: Expr::Var { id: src, .. },
                ..
            } = st
            {
                if dst != src && (field_hints.contains_key(dst) || field_hints.contains_key(src)) {
                    alias_pairs.push((*dst, *src));
                }
            }
        }
    }
    // Propagate struct hints across aliases (`cur` <-> `head`) if neither is array-like.
    for (dst, src) in &alias_pairs {
        if array_like_vars.contains(dst) || array_like_vars.contains(src) {
            continue;
        }
        if let Some(d_map) = field_hints.get(dst).cloned() {
            let s_map = field_hints.entry(*src).or_default();
            for (off, hint) in d_map {
                s_map.entry(off).or_insert(hint);
            }
        }
        if let Some(s_map) = field_hints.get(src).cloned() {
            let d_map = field_hints.entry(*dst).or_default();
            for (off, hint) in s_map {
                d_map.entry(off).or_insert(hint);
            }
        }
    }

    // 3. Decide which variables qualify as struct pointers and synthesize `StructDef`s.
    let mut var_to_struct: HashMap<VarId, (String, BTreeMap<i64, (String, CType)>)> =
        HashMap::new();
    let mut synth_defs: Vec<StructDef> = Vec::new();
    let mut node_count = 0usize;
    let mut record_count = 0usize;

    // Sort candidates deterministically (Params first, then Stack/Local/Reg).
    let mut candidates: Vec<VarId> = field_hints.keys().copied().collect();
    candidates.sort();

    // Group aliased variables so `head` and `cur` share the EXACT same `StructDef`!
    let mut alias_root: HashMap<VarId, VarId> = HashMap::new();
    for (dst, src) in &alias_pairs {
        if !array_like_vars.contains(dst) && !array_like_vars.contains(src) {
            // Prefer Param as canonical root
            if matches!(src, VarId::Param(_)) {
                alias_root.insert(*dst, *src);
            } else {
                alias_root.insert(*src, *dst);
            }
        }
    }

    let mut root_struct: HashMap<VarId, (String, BTreeMap<i64, (String, CType)>)> = HashMap::new();

    for var in candidates {
        if array_like_vars.contains(&var) {
            continue;
        }
        let Some(offsets) = field_hints.get(&var) else {
            continue;
        };
        let has_self_ptr = offsets.values().any(|h| h.is_self_ptr);
        let has_nonzero_off = offsets.keys().any(|&o| o > 0);
        let qualifies = has_self_ptr || offsets.len() >= 2 || has_nonzero_off;
        if !qualifies {
            continue;
        }

        let root = alias_root.get(&var).copied().unwrap_or(var);
        if let Some(existing) = root_struct.get(&root) {
            var_to_struct.insert(var, existing.clone());
            continue;
        }

        let struct_name = if has_self_ptr {
            node_count += 1;
            if node_count == 1 {
                "Node".to_string()
            } else {
                format!("Node{node_count}")
            }
        } else {
            record_count += 1;
            format!("Struct{record_count}")
        };

        let mut field_map: BTreeMap<i64, (String, CType)> = BTreeMap::new();
        let mut fields: Vec<StructField> = Vec::new();
        let mut used_val_name = false;

        for (&off, hint) in offsets {
            let (fname, fty) = if hint.is_self_ptr {
                (
                    "next".to_string(),
                    CType::ptr(CType::Struct(format!("struct {struct_name}")), false),
                )
            } else {
                let ty = if hint.is_float {
                    CType::Float { bits: hint.bits }
                } else {
                    CType::Int {
                        bits: hint.bits,
                        signed: hint.signed,
                    }
                };
                let name = if has_self_ptr && !used_val_name && off == 0 {
                    used_val_name = true;
                    "val".to_string()
                } else {
                    format!("field_{off:x}")
                };
                (name, ty)
            };
            field_map.insert(off, (fname.clone(), fty.clone()));
            fields.push(StructField {
                offset: off,
                name: fname,
                ty: fty,
            });
        }

        synth_defs.push(StructDef {
            name: struct_name.clone(),
            fields,
        });
        root_struct.insert(root, (struct_name.clone(), field_map.clone()));
        var_to_struct.insert(var, (struct_name, field_map));
    }

    if var_to_struct.is_empty() {
        return;
    }

    // 4. Rewrite Load/Store accesses to `FieldAccess` / `FieldStore` and update `var_types` & `params`!
    for blk in func.blocks.values_mut() {
        for st in &mut blk.stmts {
            match st {
                IrStmt::Assign { value, .. } => {
                    *value = rewrite_expr_fields(value, &var_to_struct);
                }
                IrStmt::Store { addr, bits, value } => {
                    let clean_val = rewrite_expr_fields(value, &var_to_struct);
                    if let Some((base_v, off)) = extract_base_const_offset(addr) {
                        if let Some((_, fmap)) = var_to_struct.get(&base_v) {
                            if let Some((fname, _)) = fmap.get(&off) {
                                *st = IrStmt::FieldStore {
                                    base: Expr::var(base_v, 64),
                                    field: fname.clone(),
                                    is_arrow: true,
                                    bits: *bits,
                                    value: clean_val,
                                };
                                continue;
                            }
                        }
                    }
                    *addr = rewrite_expr_fields(addr, &var_to_struct);
                    *value = clean_val;
                }
                IrStmt::ArrayStore {
                    base, index, value, ..
                } => {
                    *base = rewrite_expr_fields(base, &var_to_struct);
                    *index = rewrite_expr_fields(index, &var_to_struct);
                    *value = rewrite_expr_fields(value, &var_to_struct);
                }
                IrStmt::FieldStore { base, value, .. } => {
                    *base = rewrite_expr_fields(base, &var_to_struct);
                    *value = rewrite_expr_fields(value, &var_to_struct);
                }
                IrStmt::CallStmt { target, args, .. } => {
                    if let CallTarget::Indirect(e) = target {
                        **e = rewrite_expr_fields(e, &var_to_struct);
                    }
                    for a in args {
                        *a = rewrite_expr_fields(a, &var_to_struct);
                    }
                }
                _ => {}
            }
        }
        match &mut blk.term {
            Terminator::Branch { cond, .. } => *cond = rewrite_expr_fields(cond, &var_to_struct),
            Terminator::Switch { expr, .. } | Terminator::IndirectJump(expr) => {
                *expr = rewrite_expr_fields(expr, &var_to_struct);
            }
            Terminator::Return(Some(e)) => *e = rewrite_expr_fields(e, &var_to_struct),
            _ => {}
        }
    }

    for (var, (sname, _)) in &var_to_struct {
        let is_const = !ptr_written.contains(var);
        let ptr_ty = CType::ptr(CType::Struct(sname.clone()), is_const);
        func.var_types.insert(*var, ptr_ty.clone());
        for p in &mut func.params {
            if p.id == *var {
                p.ty = ptr_ty.clone();
            }
        }
    }

    func.structs.extend(synth_defs);
}

fn extract_base_const_offset(addr: &Expr) -> Option<(VarId, i64)> {
    match addr {
        Expr::Var { id, .. } => Some((*id, 0)),
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } => {
            if let (Expr::Var { id, .. }, Expr::IntLit { value, .. }) =
                (lhs.as_ref(), rhs.as_ref())
            {
                if *value >= 0 && *value < 0x1000 {
                    return Some((*id, *value));
                }
            }
            if let (Expr::IntLit { value, .. }, Expr::Var { id, .. }) =
                (lhs.as_ref(), rhs.as_ref())
            {
                if *value >= 0 && *value < 0x1000 {
                    return Some((*id, *value));
                }
            }
            None
        }
        _ => None,
    }
}

fn collect_expr_accesses(
    expr: &Expr,
    expect_float: bool,
    array_like: &mut BTreeSet<VarId>,
    hints: &mut HashMap<VarId, BTreeMap<i64, FieldAccessHint>>,
) {
    match expr {
        Expr::ArrayIndex { base, index, .. } => {
            if let Expr::Var { id, .. } = base.as_ref() {
                array_like.insert(*id);
            }
            collect_expr_accesses(index, false, array_like, hints);
        }
        Expr::Load { addr, bits, signed } => {
            if let Some((base_v, off)) = extract_base_const_offset(addr) {
                if off >= 0 {
                    let entry = hints
                        .entry(base_v)
                        .or_default()
                        .entry(off)
                        .or_insert(FieldAccessHint {
                            bits: *bits,
                            signed: *signed,
                            is_float: expect_float,
                            is_self_ptr: false,
                            is_written: false,
                        });
                    if expect_float {
                        entry.is_float = true;
                    }
                }
            } else {
                collect_expr_accesses(addr, false, array_like, hints);
            }
        }
        Expr::Binary { op, lhs, rhs, .. } => {
            let f = op.is_float();
            collect_expr_accesses(lhs, f, array_like, hints);
            collect_expr_accesses(rhs, f, array_like, hints);
        }
        Expr::Compare { lhs, rhs, .. } => {
            collect_expr_accesses(lhs, false, array_like, hints);
            collect_expr_accesses(rhs, false, array_like, hints);
        }
        Expr::Unary { expr, .. }
        | Expr::AddrOf(expr)
        | Expr::Cast { expr, .. }
        | Expr::FieldAccess { base: expr, .. } => {
            collect_expr_accesses(expr, expect_float, array_like, hints);
        }
        Expr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            collect_expr_accesses(cond, false, array_like, hints);
            collect_expr_accesses(then_expr, expect_float, array_like, hints);
            collect_expr_accesses(else_expr, expect_float, array_like, hints);
        }
        Expr::Call { args, .. } => {
            for a in args {
                collect_expr_accesses(a, false, array_like, hints);
            }
        }
        _ => {}
    }
}

fn rewrite_expr_fields(
    expr: &Expr,
    var_to_struct: &HashMap<VarId, (String, BTreeMap<i64, (String, CType)>)>,
) -> Expr {
    match expr {
        Expr::Load { addr, bits, signed } => {
            if let Some((base_v, off)) = extract_base_const_offset(addr) {
                if let Some((_, fmap)) = var_to_struct.get(&base_v) {
                    if let Some((fname, fty)) = fmap.get(&off) {
                        return Expr::FieldAccess {
                            base: Box::new(Expr::var(base_v, 64)),
                            field: fname.clone(),
                            is_arrow: true,
                            bits: *bits,
                            is_float: fty.is_float(),
                        };
                    }
                }
            }
            Expr::Load {
                addr: Box::new(rewrite_expr_fields(addr, var_to_struct)),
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
            base: Box::new(rewrite_expr_fields(base, var_to_struct)),
            index: Box::new(rewrite_expr_fields(index, var_to_struct)),
            elem_bits: *elem_bits,
            elem_signed: *elem_signed,
        },
        Expr::FieldAccess {
            base,
            field,
            is_arrow,
            bits,
            is_float,
        } => Expr::FieldAccess {
            base: Box::new(rewrite_expr_fields(base, var_to_struct)),
            field: field.clone(),
            is_arrow: *is_arrow,
            bits: *bits,
            is_float: *is_float,
        },
        Expr::Unary { op, expr, bits } => Expr::Unary {
            op: *op,
            expr: Box::new(rewrite_expr_fields(expr, var_to_struct)),
            bits: *bits,
        },
        Expr::Binary { op, lhs, rhs, bits } => Expr::Binary {
            op: *op,
            lhs: Box::new(rewrite_expr_fields(lhs, var_to_struct)),
            rhs: Box::new(rewrite_expr_fields(rhs, var_to_struct)),
            bits: *bits,
        },
        Expr::Compare { op, lhs, rhs } => Expr::Compare {
            op: *op,
            lhs: Box::new(rewrite_expr_fields(lhs, var_to_struct)),
            rhs: Box::new(rewrite_expr_fields(rhs, var_to_struct)),
        },
        Expr::Cast { expr, ty, is_sext } => Expr::Cast {
            expr: Box::new(rewrite_expr_fields(expr, var_to_struct)),
            ty: ty.clone(),
            is_sext: *is_sext,
        },
        Expr::Ternary {
            cond,
            then_expr,
            else_expr,
            bits,
        } => Expr::Ternary {
            cond: Box::new(rewrite_expr_fields(cond, var_to_struct)),
            then_expr: Box::new(rewrite_expr_fields(then_expr, var_to_struct)),
            else_expr: Box::new(rewrite_expr_fields(else_expr, var_to_struct)),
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
                CallTarget::Indirect(e) => {
                    CallTarget::Indirect(Box::new(rewrite_expr_fields(e, var_to_struct)))
                }
            },
            args: args
                .iter()
                .map(|a| rewrite_expr_fields(a, var_to_struct))
                .collect(),
            ret_bits: *ret_bits,
        },
        Expr::AddrOf(e) => Expr::AddrOf(Box::new(rewrite_expr_fields(e, var_to_struct))),
        other => other.clone(),
    }
}

fn expr_looks_float(e: &Expr, func: &IrFunction) -> bool {
    match e {
        Expr::FloatLit { .. } => true,
        Expr::Binary { op, .. } => op.is_float(),
        Expr::Cast { ty, .. } => ty.is_float(),
        Expr::FieldAccess { is_float, .. } => *is_float,
        Expr::Var { id, .. } => {
            matches!(id, VarId::Reg(r) if is_float_reg_id(*r))
                || func.var_types.get(id).map_or(false, |t| t.is_float())
        }
        _ => false,
    }
}
