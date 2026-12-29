use crate::analysis::types::InferredSig;
use crate::cfg::build_predecessors;
use crate::ir::abi::{
    abi_for, format_arg_index, is_scanf_family, lookup_stdlib_signature,
    parse_printf_arg_is_float, AbiInfo,
};
use crate::ir::{
    BinOp, CallTarget, CmpOp, CType, Expr, FlagKind, IrFunction, IrStmt, ParamInfo, Terminator,
    VarId,
};
use crate::loader::BinaryImage;
use std::collections::{BTreeSet, HashMap};

/// Fuses transient `SetFlags` statements with subsequent `Expr::FlagCond` consumers
/// (conditional branches, `setcc`, `cmovcc`, `csel`, `cset`).
pub fn fuse_flags(func: &mut IrFunction) {
    // First record the final SetFlags of every block for cross-block flag forwarding.
    let mut exit_flags: HashMap<u64, (Expr, Expr, FlagKind)> = HashMap::new();
    for (&addr, blk) in &func.blocks {
        let mut last: Option<(Expr, Expr, FlagKind)> = None;
        for st in &blk.stmts {
            if let IrStmt::SetFlags { lhs, rhs, kind } = st {
                last = Some((lhs.clone(), rhs.clone(), *kind));
            }
        }
        if let Some(f) = last {
            exit_flags.insert(addr, f);
        }
    }

    let preds = build_predecessors(func);
    let block_addrs: Vec<u64> = func.blocks.keys().copied().collect();

    for addr in block_addrs {
        // Inherit flags from predecessor if all predecessors agree or unique pred has flags.
        let mut cur_flags: Option<(Expr, Expr, FlagKind)> = preds
            .get(&addr)
            .and_then(|ps| {
                if ps.len() == 1 {
                    exit_flags.get(&ps[0]).cloned()
                } else {
                    None
                }
            });

        let Some(blk) = func.blocks.get_mut(&addr) else {
            continue;
        };
        let mut new_stmts = Vec::with_capacity(blk.stmts.len());
        for stmt in std::mem::take(&mut blk.stmts) {
            match stmt {
                IrStmt::SetFlags { lhs, rhs, kind } => {
                    cur_flags = Some((lhs, rhs, kind));
                }
                IrStmt::Assign { dst, bits, value } => {
                    let resolved = resolve_flag_conds(&value, cur_flags.as_ref());
                    new_stmts.push(IrStmt::Assign {
                        dst,
                        bits,
                        value: resolved,
                    });
                }
                IrStmt::Store { addr, bits, value } => {
                    let resolved = resolve_flag_conds(&value, cur_flags.as_ref());
                    new_stmts.push(IrStmt::Store {
                        addr,
                        bits,
                        value: resolved,
                    });
                }
                other => new_stmts.push(other),
            }
        }
        blk.stmts = new_stmts;

        if let Terminator::Branch { cond, .. } = &mut blk.term {
            *cond = resolve_flag_conds(cond, cur_flags.as_ref());
        }
    }
}

fn resolve_flag_conds(expr: &Expr, flags: Option<&(Expr, Expr, FlagKind)>) -> Expr {
    match expr {
        Expr::FlagCond(cc) => {
            if let Some((lhs, rhs, kind)) = flags {
                let cmp_op = cc.to_cmp();
                match kind {
                    FlagKind::Cmp => Expr::Compare {
                        op: cmp_op,
                        lhs: Box::new(lhs.clone()),
                        rhs: Box::new(rhs.clone()),
                    },
                    FlagKind::Test => {
                        if lhs == rhs {
                            Expr::Compare {
                                op: cmp_op,
                                lhs: Box::new(lhs.clone()),
                                rhs: Box::new(Expr::int(0, lhs.bits())),
                            }
                        } else {
                            let bits = lhs.bits();
                            Expr::Compare {
                                op: cmp_op,
                                lhs: Box::new(Expr::Binary {
                                    op: BinOp::BitAnd,
                                    lhs: Box::new(lhs.clone()),
                                    rhs: Box::new(rhs.clone()),
                                    bits,
                                }),
                                rhs: Box::new(Expr::int(0, bits)),
                            }
                        }
                    }
                    FlagKind::Value => Expr::Compare {
                        op: cmp_op,
                        lhs: Box::new(lhs.clone()),
                        rhs: Box::new(Expr::int(0, lhs.bits())),
                    },
                }
            } else {
                Expr::Compare {
                    op: CmpOp::Ne,
                    lhs: Box::new(Expr::int(0, 32)),
                    rhs: Box::new(Expr::int(0, 32)),
                }
            }
        }
        Expr::Ternary {
            cond,
            then_expr,
            else_expr,
            bits,
        } => Expr::Ternary {
            cond: Box::new(resolve_flag_conds(cond, flags)),
            then_expr: Box::new(resolve_flag_conds(then_expr, flags)),
            else_expr: Box::new(resolve_flag_conds(else_expr, flags)),
            bits: *bits,
        },
        Expr::Unary { op, expr, bits } => Expr::Unary {
            op: *op,
            expr: Box::new(resolve_flag_conds(expr, flags)),
            bits: *bits,
        },
        Expr::Cast { expr, ty, is_sext } => Expr::Cast {
            expr: Box::new(resolve_flag_conds(expr, flags)),
            ty: ty.clone(),
            is_sext: *is_sext,
        },
        other => other.clone(),
    }
}

/// Normalizes stack pointer / frame pointer accesses into symbolic `VarId::Stack(offset)`,
/// removes prologue/epilogue stack adjustments, and eliminates callee-saved spills/restores.
/// Returns a map of `(block_addr, call_ordinal_in_block) -> sp_offset` for recovering stack-passed call args.
pub fn normalize_stack_frame(func: &mut IrFunction) -> HashMap<(u64, usize), i64> {
    let abi = abi_for(func.arch, func.is_windows_abi);
    let sp_var = VarId::Reg(abi.sp_reg);
    let fp_var = VarId::Reg(abi.fp_reg);

    // Track symbolic SP/FP offsets relative to entry SP (0) across blocks via worklist.
    // State: (sp_offset, Option<fp_offset>)
    let mut entry_state: HashMap<u64, (i64, Option<i64>)> = HashMap::new();
    entry_state.insert(func.entry, (0, None));
    let mut worklist = vec![func.entry];

    while let Some(baddr) = worklist.pop() {
        let Some(&(mut sp_off, mut fp_off)) = entry_state.get(&baddr) else {
            continue;
        };
        let Some(blk) = func.blocks.get(&baddr) else {
            continue;
        };
        for stmt in &blk.stmts {
            if let IrStmt::Assign { dst, value, .. } = stmt {
                if *dst == sp_var {
                    if let Some(new_sp) = eval_stack_ptr_expr(value, sp_var, fp_var, sp_off, fp_off)
                    {
                        sp_off = new_sp;
                    }
                } else if *dst == fp_var
                    && let Some(new_fp) = eval_stack_ptr_expr(value, sp_var, fp_var, sp_off, fp_off)
                    {
                        fp_off = Some(new_fp);
                    }
            }
        }
        for succ in blk.term.successors() {
            if func.blocks.contains_key(&succ) && !entry_state.contains_key(&succ) {
                entry_state.insert(succ, (sp_off, fp_off));
                worklist.push(succ);
            }
        }
    }

    // Track stack slots that only hold saved callee-saved registers (e.g. saved rbp/rbx/x29/x30/ra/s0).
    let mut saved_callee_slots: HashMap<i64, VarId> = HashMap::new();
    let mut call_sp_offsets: HashMap<(u64, usize), i64> = HashMap::new();

    let addrs: Vec<u64> = func.blocks.keys().copied().collect();
    for baddr in addrs {
        let (mut sp_off, mut fp_off) = entry_state.get(&baddr).copied().unwrap_or((0, None));
        let Some(blk) = func.blocks.get_mut(&baddr) else {
            continue;
        };
        let mut new_stmts = Vec::with_capacity(blk.stmts.len());
        let mut call_ordinal = 0usize;
        let is_entry = baddr == func.entry;
        let mut seen_call_in_entry = false;
        let mut written_in_entry: BTreeSet<VarId> = BTreeSet::new();

        for stmt in std::mem::take(&mut blk.stmts) {
            match stmt {
                IrStmt::Assign { dst, bits, value } => {
                    if dst == sp_var
                        && let Some(new_sp) =
                            eval_stack_ptr_expr(&value, sp_var, fp_var, sp_off, fp_off)
                        {
                            sp_off = new_sp;
                            continue; // Strip SP frame adjustments
                        }
                    if dst == fp_var
                        && let Some(new_fp) =
                            eval_stack_ptr_expr(&value, sp_var, fp_var, sp_off, fp_off)
                        {
                            fp_off = Some(new_fp);
                            continue; // Strip FP frame setup (`mov rbp, rsp`)
                        }
                    let rewritten = rewrite_stack_loads(&value, sp_var, fp_var, sp_off, fp_off);
                    // Check if this is restoring a saved callee-saved register from its spill slot.
                    if let Expr::Var {
                        id: VarId::Stack(slot),
                        ..
                    } = &rewritten
                    {
                        if saved_callee_slots.get(slot) == Some(&dst) {
                            continue;
                        }
                        if dst == fp_var || abi.link_reg.map(VarId::Reg) == Some(dst) {
                            continue;
                        }
                    }
                    if is_entry {
                        written_in_entry.insert(dst);
                    }
                    new_stmts.push(IrStmt::Assign {
                        dst,
                        bits,
                        value: rewritten,
                    });
                }
                IrStmt::Store { addr, bits, value } => {
                    let val_rewritten =
                        rewrite_stack_loads(&value, sp_var, fp_var, sp_off, fp_off);
                    if let Some(slot_off) =
                        eval_stack_ptr_expr(&addr, sp_var, fp_var, sp_off, fp_off)
                    {
                        // Is this a true prologue spill of an unmodified callee-saved register?
                        if let Expr::Var { id: src_var, .. } = &val_rewritten
                            && is_entry
                                && !seen_call_in_entry
                                && abi.is_callee_saved(*src_var)
                                && !written_in_entry.contains(src_var)
                                && !saved_callee_slots.values().any(|v| v == src_var)
                            {
                                saved_callee_slots.insert(slot_off, *src_var);
                                continue;
                            }
                        new_stmts.push(IrStmt::Assign {
                            dst: VarId::Stack(slot_off),
                            bits,
                            value: val_rewritten,
                        });
                    } else {
                        let addr_rewritten =
                            rewrite_stack_loads(&addr, sp_var, fp_var, sp_off, fp_off);
                        new_stmts.push(IrStmt::Store {
                            addr: addr_rewritten,
                            bits,
                            value: val_rewritten,
                        });
                    }
                }
                IrStmt::CallStmt {
                    target,
                    args,
                    ret_dst,
                } => {
                    if is_entry {
                        seen_call_in_entry = true;
                        if let Some((dst, _)) = ret_dst {
                            written_in_entry.insert(dst);
                        }
                    }
                    call_sp_offsets.insert((baddr, call_ordinal), sp_off);
                    call_ordinal += 1;
                    let new_args = args
                        .into_iter()
                        .map(|a| rewrite_stack_loads(&a, sp_var, fp_var, sp_off, fp_off))
                        .collect();
                    new_stmts.push(IrStmt::CallStmt {
                        target,
                        args: new_args,
                        ret_dst,
                    });
                }
                other => new_stmts.push(other),
            }
        }
        blk.stmts = new_stmts;

        match &mut blk.term {
            Terminator::Branch { cond, .. } => {
                *cond = rewrite_stack_loads(cond, sp_var, fp_var, sp_off, fp_off);
            }
            Terminator::Return(Some(e)) => {
                *e = rewrite_stack_loads(e, sp_var, fp_var, sp_off, fp_off);
            }
            _ => {}
        }
    }

    // Strip stack-canary failure blocks (`__stack_chk_fail`).
    strip_stack_canary(func);
    call_sp_offsets
}

fn eval_stack_ptr_expr(
    expr: &Expr,
    sp_var: VarId,
    fp_var: VarId,
    sp_off: i64,
    fp_off: Option<i64>,
) -> Option<i64> {
    match expr {
        Expr::Var { id, .. } if *id == sp_var => Some(sp_off),
        Expr::Var { id, .. } if *id == fp_var => fp_off,
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } => {
            if let (Some(base), Expr::IntLit { value, .. }) = (
                eval_stack_ptr_expr(lhs, sp_var, fp_var, sp_off, fp_off),
                rhs.as_ref(),
            ) {
                Some(base.wrapping_add(*value))
            } else {
                None
            }
        }
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
            ..
        } => {
            if let (Some(base), Expr::IntLit { value, .. }) = (
                eval_stack_ptr_expr(lhs, sp_var, fp_var, sp_off, fp_off),
                rhs.as_ref(),
            ) {
                Some(base.wrapping_sub(*value))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn rewrite_stack_loads(
    expr: &Expr,
    sp_var: VarId,
    fp_var: VarId,
    sp_off: i64,
    fp_off: Option<i64>,
) -> Expr {
    match expr {
        Expr::Load { addr, bits, signed } => {
            if let Some(slot_off) = eval_stack_ptr_expr(addr, sp_var, fp_var, sp_off, fp_off) {
                Expr::Var {
                    id: VarId::Stack(slot_off),
                    bits: *bits,
                }
            } else {
                Expr::Load {
                    addr: Box::new(rewrite_stack_loads(addr, sp_var, fp_var, sp_off, fp_off)),
                    bits: *bits,
                    signed: *signed,
                }
            }
        }
        // `lea rax, [rbp - 0x20]` -> `&stack_m20`
        Expr::Binary {
            op: BinOp::Add | BinOp::Sub,
            ..
        } => {
            if let Some(slot_off) = eval_stack_ptr_expr(expr, sp_var, fp_var, sp_off, fp_off) {
                Expr::AddrOf(Box::new(Expr::Var {
                    id: VarId::Stack(slot_off),
                    bits: 64,
                }))
            } else if let Expr::Binary { op, lhs, rhs, bits } = expr {
                Expr::Binary {
                    op: *op,
                    lhs: Box::new(rewrite_stack_loads(lhs, sp_var, fp_var, sp_off, fp_off)),
                    rhs: Box::new(rewrite_stack_loads(rhs, sp_var, fp_var, sp_off, fp_off)),
                    bits: *bits,
                }
            } else {
                unreachable!()
            }
        }
        Expr::Binary { op, lhs, rhs, bits } => Expr::Binary {
            op: *op,
            lhs: Box::new(rewrite_stack_loads(lhs, sp_var, fp_var, sp_off, fp_off)),
            rhs: Box::new(rewrite_stack_loads(rhs, sp_var, fp_var, sp_off, fp_off)),
            bits: *bits,
        },
        Expr::Compare { op, lhs, rhs } => Expr::Compare {
            op: *op,
            lhs: Box::new(rewrite_stack_loads(lhs, sp_var, fp_var, sp_off, fp_off)),
            rhs: Box::new(rewrite_stack_loads(rhs, sp_var, fp_var, sp_off, fp_off)),
        },
        Expr::Unary { op, expr, bits } => Expr::Unary {
            op: *op,
            expr: Box::new(rewrite_stack_loads(expr, sp_var, fp_var, sp_off, fp_off)),
            bits: *bits,
        },
        Expr::Cast { expr, ty, is_sext } => Expr::Cast {
            expr: Box::new(rewrite_stack_loads(expr, sp_var, fp_var, sp_off, fp_off)),
            ty: ty.clone(),
            is_sext: *is_sext,
        },
        Expr::Ternary {
            cond,
            then_expr,
            else_expr,
            bits,
        } => Expr::Ternary {
            cond: Box::new(rewrite_stack_loads(cond, sp_var, fp_var, sp_off, fp_off)),
            then_expr: Box::new(rewrite_stack_loads(
                then_expr, sp_var, fp_var, sp_off, fp_off,
            )),
            else_expr: Box::new(rewrite_stack_loads(
                else_expr, sp_var, fp_var, sp_off, fp_off,
            )),
            bits: *bits,
        },
        other => other.clone(),
    }
}

fn strip_stack_canary(func: &mut IrFunction) {
    // 1. Identify registers and stack slots tainted by `__stack_canary` (from fs:[0x28]).
    let mut canary_vars: BTreeSet<VarId> = BTreeSet::new();
    for blk in func.blocks.values_mut() {
        let mut reg_is_canary: BTreeSet<VarId> = BTreeSet::new();
        let mut keep = Vec::with_capacity(blk.stmts.len());
        for st in std::mem::take(&mut blk.stmts) {
            match &st {
                IrStmt::Assign {
                    dst,
                    value: Expr::GlobalSym { name, .. },
                    ..
                } if name == "__stack_canary" => {
                    reg_is_canary.insert(*dst);
                    continue;
                }
                IrStmt::Assign {
                    dst,
                    value: Expr::Var { id, .. },
                    ..
                } if reg_is_canary.contains(id) => {
                    if matches!(dst, VarId::Stack(_)) {
                        canary_vars.insert(*dst);
                    }
                    reg_is_canary.insert(*dst);
                    continue;
                }
                IrStmt::Assign { dst, .. } => {
                    reg_is_canary.remove(dst);
                }
                _ => {}
            }
            keep.push(st);
        }
        blk.stmts = keep;
    }

    if !canary_vars.is_empty() {
        for blk in func.blocks.values_mut() {
            blk.stmts.retain(|st| match st {
                IrStmt::Assign { dst, value, .. } => {
                    !canary_vars.contains(dst)
                        && !canary_vars.iter().any(|cv| value.references_var(*cv))
                }
                _ => true,
            });
        }
    }

    // 2. Strip `__stack_chk_fail` failure branches.
    let mut canary_fail_blocks: BTreeSet<u64> = BTreeSet::new();
    for (&addr, blk) in &func.blocks {
        for st in &blk.stmts {
            if let IrStmt::CallStmt {
                target:
                    CallTarget::Direct {
                        name: Some(name), ..
                    },
                ..
            } = st
                && name.contains("stack_chk_fail") {
                    canary_fail_blocks.insert(addr);
                }
        }
    }
    if canary_fail_blocks.is_empty() {
        return;
    }
    for blk in func.blocks.values_mut() {
        if let Terminator::Branch {
            true_target,
            false_target,
            ..
        } = blk.term
        {
            if canary_fail_blocks.contains(&true_target) {
                blk.term = Terminator::Jump(false_target);
            } else if canary_fail_blocks.contains(&false_target) {
                blk.term = Terminator::Jump(true_target);
            }
        }
    }
    crate::cfg::prune_unreachable(func);
}

/// Recovers ABI function parameters, outgoing call arguments, and return value presence.
pub fn recover_abi_and_calls(
    func: &mut IrFunction,
    image: &BinaryImage,
    known_sigs: &HashMap<String, InferredSig>,
    call_sp_offsets: &HashMap<(u64, usize), i64>,
) {
    let abi = abi_for(func.arch, func.is_windows_abi);

    // 1. Recover outgoing call arguments BEFORE promoting entry parameters so arg registers are visible.
    recover_call_arguments(func, image, &abi, known_sigs, call_sp_offsets);

    // 2. Detect whether the function returns a float value, an integer value, or void
    //    BEFORE inserting entry parameter init assignments (`Reg(x0) = Param(0)` would
    //    otherwise look like a write to `ret_reg` on AArch64/RV64 where arg0 == ret_reg!).
    let ret_var = VarId::Reg(abi.ret_reg);
    let float_ret_var = VarId::Reg(abi.float_ret_reg);
    let returns_float = function_returns_value(func, float_ret_var);
    let mut returns_int = function_returns_value(func, ret_var);
    if returns_int && abi.arg_regs.first().copied() == Some(abi.ret_reg)
        && only_ptr_advance_writes(func, ret_var) && (returns_float || var_is_dereferenced(func, ret_var)) {
            returns_int = false;
        }

    // 3. Detect live-in ABI argument registers (both integer and floating-point) at function entry.
    let live_in_entry = compute_entry_live_in(func, &abi);
    let mut max_int_param: Option<usize> = None;
    let mut int_widths: HashMap<usize, u8> = HashMap::new();
    for (idx, &reg_id) in abi.arg_regs.iter().enumerate() {
        if let Some(&width) = live_in_entry.get(&VarId::Reg(reg_id)) {
            max_int_param = Some(idx);
            int_widths.insert(idx, width);
        }
    }

    let mut max_fp_param: Option<usize> = None;
    let mut fp_widths: HashMap<usize, u8> = HashMap::new();
    for (idx, &reg_id) in abi.float_arg_regs.iter().enumerate() {
        if let Some(&width) = live_in_entry.get(&VarId::Reg(reg_id)) {
            max_fp_param = Some(idx);
            fp_widths.insert(idx, width);
        }
    }

    let mut init_stmts = Vec::new();
    let mut next_param_idx = 0usize;
    if let Some(max_idx) = max_int_param {
        for (idx, &reg_id) in abi.arg_regs[..=max_idx].iter().enumerate() {
            let bits = int_widths.get(&idx).copied().unwrap_or(64);
            func.params.push(ParamInfo {
                id: VarId::Param(next_param_idx),
                ty: CType::Unknown(bits),
                name: None,
            });
            init_stmts.push(IrStmt::Assign {
                dst: VarId::Reg(reg_id),
                bits,
                value: Expr::var(VarId::Param(next_param_idx), bits),
            });
            next_param_idx += 1;
        }
    }
    if let Some(max_fp) = max_fp_param {
        for (idx, &reg_id) in abi.float_arg_regs[..=max_fp].iter().enumerate() {
            let bits = fp_widths.get(&idx).copied().unwrap_or(64);
            func.params.push(ParamInfo {
                id: VarId::Param(next_param_idx),
                ty: CType::Float { bits },
                name: None,
            });
            init_stmts.push(IrStmt::Assign {
                dst: VarId::Reg(reg_id),
                bits,
                value: Expr::var(VarId::Param(next_param_idx), bits),
            });
            next_param_idx += 1;
        }
    }
    if !init_stmts.is_empty()
        && let Some(entry_blk) = func.blocks.get_mut(&func.entry) {
            init_stmts.append(&mut entry_blk.stmts);
            entry_blk.stmts = init_stmts;
        }

    // 4. Apply return type and return terminator register selection.
    if returns_float && !returns_int {
        let fbits = infer_ret_bits(func, float_ret_var);
        func.ret_type = CType::Float {
            bits: if fbits <= 32 { 32 } else { 64 },
        };
        for blk in func.blocks.values_mut() {
            if matches!(blk.term, Terminator::Return(Some(_))) {
                blk.term = Terminator::Return(Some(Expr::var(float_ret_var, fbits)));
            }
        }
    } else if !returns_int {
        for blk in func.blocks.values_mut() {
            if matches!(blk.term, Terminator::Return(Some(_))) {
                blk.term = Terminator::Return(None);
            }
        }
        func.ret_type = CType::Void;
    } else {
        let ret_bits = infer_ret_bits(func, ret_var);
        func.ret_type = CType::Unknown(ret_bits);
        for blk in func.blocks.values_mut() {
            if let Terminator::Return(Some(Expr::Var { id, bits })) = &mut blk.term
                && *id == ret_var {
                    *bits = ret_bits;
                }
        }
    }
}

/// Returns true if every write to `var` in `func` is a self-step (`var = var + const` / `var - const`),
/// which occurs on AArch64/RV64 when arg0 (`x0`/`a0`) is a pointer auto-incremented in a loop.
fn only_ptr_advance_writes(func: &IrFunction, var: VarId) -> bool {
    let mut saw_write = false;
    for blk in func.blocks.values() {
        for st in &blk.stmts {
            match st {
                IrStmt::Assign { dst, value, .. } if *dst == var => {
                    saw_write = true;
                    let is_step = matches!(
                        value,
                        Expr::Binary {
                            op: BinOp::Add | BinOp::Sub,
                            lhs,
                            rhs,
                            ..
                        } if matches!(lhs.as_ref(), Expr::Var { id, .. } if *id == var)
                            && matches!(rhs.as_ref(), Expr::IntLit { .. })
                    );
                    if !is_step {
                        return false;
                    }
                }
                IrStmt::CallStmt {
                    ret_dst: Some((dst, _)),
                    ..
                } if *dst == var => return false,
                _ => {}
            }
        }
    }
    saw_write
}

fn var_is_dereferenced(func: &IrFunction, var: VarId) -> bool {
    fn expr_derefs(e: &Expr, var: VarId) -> bool {
        match e {
            Expr::Load { addr, .. } => addr.references_var(var),
            Expr::ArrayIndex { base, .. } | Expr::FieldAccess { base, .. } => {
                base.references_var(var)
            }
            Expr::Binary { lhs, rhs, .. } | Expr::Compare { lhs, rhs, .. } => {
                expr_derefs(lhs, var) || expr_derefs(rhs, var)
            }
            Expr::Unary { expr, .. } | Expr::Cast { expr, .. } | Expr::AddrOf(expr) => {
                expr_derefs(expr, var)
            }
            Expr::Ternary {
                cond,
                then_expr,
                else_expr,
                ..
            } => expr_derefs(cond, var) || expr_derefs(then_expr, var) || expr_derefs(else_expr, var),
            Expr::Call { args, .. } => args.iter().any(|a| expr_derefs(a, var)),
            _ => false,
        }
    }
    for blk in func.blocks.values() {
        for st in &blk.stmts {
            match st {
                IrStmt::Store { addr, value, .. } => {
                    if addr.references_var(var) || expr_derefs(value, var) {
                        return true;
                    }
                }
                IrStmt::ArrayStore { base, value, .. } | IrStmt::FieldStore { base, value, .. } => {
                    if base.references_var(var) || expr_derefs(value, var) {
                        return true;
                    }
                }
                IrStmt::Assign { value, .. }
                    if expr_derefs(value, var) => {
                        return true;
                    }
                _ => {}
            }
        }
    }
    false
}

/// Promotes `-O0` entry-block stack spills (`Stack(-24) = Param(0)`) directly into `Param(0)`,
/// eliminating artificial parameter-copy local variables.
pub fn promote_entry_param_spills(func: &mut IrFunction) {
    let Some(entry_blk) = func.blocks.get(&func.entry) else {
        return;
    };

    // Collect `Stack(off) = Param(idx)` in the entry block.
    let mut spill_map: HashMap<VarId, (VarId, u8)> = HashMap::new();
    let mut used_params: BTreeSet<VarId> = BTreeSet::new();

    for st in &entry_blk.stmts {
        if let IrStmt::Assign {
            dst: dst @ VarId::Stack(_),
            bits,
            value: Expr::Var {
                id: src @ VarId::Param(_),
                ..
            },
        } = st
            && !used_params.contains(src) {
                spill_map.insert(*dst, (*src, *bits));
                used_params.insert(*src);
            }
    }

    if spill_map.is_empty() {
        return;
    }

    // Ensure no address of these stack slots is taken (`&stack_slot`), which would prevent promotion.
    let mut addr_taken: BTreeSet<VarId> = BTreeSet::new();
    for blk in func.blocks.values() {
        for st in &blk.stmts {
            collect_addr_taken_stmt(st, &mut addr_taken);
        }
    }
    spill_map.retain(|slot, _| !addr_taken.contains(slot));

    if spill_map.is_empty() {
        return;
    }

    // Update parameter widths from their spilled store widths (preserving float types!).
    for (&_slot, &(param_id, bits)) in &spill_map {
        if let VarId::Param(idx) = param_id
            && let Some(p) = func.params.get_mut(idx) {
                if p.ty.is_float() {
                    p.ty = CType::Float { bits };
                } else {
                    p.ty = CType::Unknown(bits);
                }
            }
    }

    // Rewrite every reference and assignment of the spilled stack slot to its Param(idx).
    for blk in func.blocks.values_mut() {
        let mut new_stmts = Vec::with_capacity(blk.stmts.len());
        for mut st in std::mem::take(&mut blk.stmts) {
            rewrite_vars_in_stmt(&mut st, &spill_map);
            // Drop trivial self-assignment `Param(i) = Param(i)`.
            if let IrStmt::Assign {
                dst,
                value: Expr::Var { id, .. },
                ..
            } = &st
                && dst == id {
                    continue;
                }
            new_stmts.push(st);
        }
        blk.stmts = new_stmts;
        rewrite_vars_in_term(&mut blk.term, &spill_map);
    }
}

/// Promotes non-clobbered parameter registers (`Reg(rdi) = Param(0)`) directly into `Param(0)`
/// ONLY when that parameter is NOT already promoted from a stack spill and the register isn't
/// reused as an unrelated scratch register.
pub fn promote_register_params(func: &mut IrFunction) {
    let abi = abi_for(func.arch, func.is_windows_abi);
    let has_calls = func.blocks.values().any(|b| {
        b.stmts
            .iter()
            .any(|s| matches!(s, IrStmt::CallStmt { .. }))
    });
    if has_calls {
        return;
    }

    // Check which `Param(idx)` already appear outside the entry `Reg = Param` setup (i.e. already promoted/propagated).
    let mut reg_to_param: HashMap<VarId, (VarId, u8)> = HashMap::new();
    for (idx, p) in func.params.iter().enumerate() {
        let Some(&reg_id) = abi.arg_regs.get(idx) else {
            continue;
        };
        if reg_id == abi.ret_reg {
            continue;
        }
        let reg_var = VarId::Reg(reg_id);
        let param_var = VarId::Param(idx);

        // If `param_var` is ALREADY used in the function independently of `reg_var = param_var`,
        // then `reg_var` may have been reused later as a scratch register (e.g. `edx` in `-O0`!).
        // Never alias `reg_var` back to `param_var` in that case!
        if param_used_independently(func, param_var, reg_var) {
            continue;
        }

        // Only rename if `reg_var` is initialized to `param_var` in the entry block.
        let has_entry_init = func.blocks.get(&func.entry).is_some_and(|eb| {
            eb.stmts.iter().any(|s| {
                matches!(
                    s,
                    IrStmt::Assign {
                        dst,
                        value: Expr::Var { id, .. },
                        ..
                    } if *dst == reg_var && *id == param_var
                )
            })
        });
        if has_entry_init {
            reg_to_param.insert(reg_var, (param_var, p.ty.bit_width()));
        }
    }

    if reg_to_param.is_empty() {
        return;
    }

    for blk in func.blocks.values_mut() {
        let mut new_stmts = Vec::with_capacity(blk.stmts.len());
        for mut st in std::mem::take(&mut blk.stmts) {
            rewrite_vars_in_stmt(&mut st, &reg_to_param);
            if let IrStmt::Assign {
                dst,
                value: Expr::Var { id, .. },
                ..
            } = &st
                && dst == id {
                    continue;
                }
            new_stmts.push(st);
        }
        blk.stmts = new_stmts;
        rewrite_vars_in_term(&mut blk.term, &reg_to_param);
    }
}

fn param_used_independently(func: &IrFunction, param: VarId, reg: VarId) -> bool {
    for blk in func.blocks.values() {
        for st in &blk.stmts {
            if let IrStmt::Assign {
                dst,
                value: Expr::Var { id, .. },
                ..
            } = st
                && *dst == reg && *id == param {
                    continue;
                }
            let mut vars = Vec::new();
            match st {
                IrStmt::Assign { dst, value, .. } => {
                    if *dst == param {
                        return true;
                    }
                    value.collect_vars(&mut vars);
                }
                IrStmt::Store { addr, value, .. } => {
                    addr.collect_vars(&mut vars);
                    value.collect_vars(&mut vars);
                }
                IrStmt::ArrayStore {
                    base, index, value, ..
                } => {
                    base.collect_vars(&mut vars);
                    index.collect_vars(&mut vars);
                    value.collect_vars(&mut vars);
                }
                IrStmt::CallStmt { args, .. } => {
                    for a in args {
                        a.collect_vars(&mut vars);
                    }
                }
                _ => {}
            }
            if vars.contains(&param) {
                return true;
            }
        }
        let mut tv = Vec::new();
        match &blk.term {
            Terminator::Branch { cond, .. } => cond.collect_vars(&mut tv),
            Terminator::Switch { expr, .. } | Terminator::IndirectJump(expr) => {
                expr.collect_vars(&mut tv);
            }
            Terminator::Return(Some(e)) => e.collect_vars(&mut tv),
            _ => {}
        }
        if tv.contains(&param) {
            return true;
        }
    }
    false
}

fn recover_call_arguments(
    func: &mut IrFunction,
    image: &BinaryImage,
    abi: &AbiInfo,
    known_sigs: &HashMap<String, InferredSig>,
    call_sp_offsets: &HashMap<(u64, usize), i64>,
) {
    let is_win = func.is_windows_abi;
    for (&baddr, blk) in func.blocks.iter_mut() {
        let mut recent_reg_expr: HashMap<u16, Expr> = HashMap::new();
        let mut written_since_call: BTreeSet<u16> = BTreeSet::new();
        let mut call_ordinal = 0usize;

        for st in &mut blk.stmts {
            match st {
                IrStmt::Assign {
                    dst: VarId::Reg(r),
                    value,
                    ..
                } => {
                    let resolved = resolve_simple_expr(value, &recent_reg_expr, image);
                    recent_reg_expr.insert(*r, resolved);
                    written_since_call.insert(*r);
                }
                IrStmt::CallStmt {
                    target,
                    args,
                    ret_dst,
                } => {
                    let cur_call_ord = call_ordinal;
                    call_ordinal += 1;
                    let callee_name = match target {
                        CallTarget::Direct { name, .. } => name.as_deref(),
                        CallTarget::Indirect(_) => None,
                    };

                    // Build list of argument kinds: `true` = float arg, `false` = integer/pointer arg.
                    let arg_is_float: Vec<bool> = if let Some(name) = callee_name {
                        if let Some(sig) = lookup_stdlib_signature(name) {
                            if sig.ret.is_float() {
                                *ret_dst =
                                    Some((VarId::Reg(abi.float_ret_reg), sig.ret.bit_width()));
                            }
                            let mut kinds: Vec<bool> =
                                sig.params.iter().map(|t| t.is_float()).collect();
                            if sig.variadic {
                                let fmt_idx = format_arg_index(sig.name);
                                if let Some(&fmt_reg) = abi.arg_regs.get(fmt_idx) {
                                    if let Some(Expr::StringLit(fmt)) =
                                        recent_reg_expr.get(&fmt_reg)
                                    {
                                        let fmt_kinds = parse_printf_arg_is_float(fmt);
                                        if is_scanf_family(sig.name) {
                                            // scanf variadics are always pointers (`&x`), never FP values.
                                            kinds.extend(fmt_kinds.iter().map(|_| false));
                                        } else {
                                            kinds.extend(fmt_kinds);
                                        }
                                    } else {
                                        for &r in abi.arg_regs.iter().skip(kinds.len()) {
                                            if written_since_call.contains(&r) {
                                                kinds.push(false);
                                            } else {
                                                break;
                                            }
                                        }
                                    }
                                }
                            }
                            kinds
                        } else if let Some(sig) = known_sigs.get(name) {
                            // Update call return register if callee returns float or void!
                            if sig.ret == CType::Void {
                                *ret_dst = None;
                            } else if sig.ret.is_float() {
                                *ret_dst =
                                    Some((VarId::Reg(abi.float_ret_reg), sig.ret.bit_width()));
                            }
                            sig.params.iter().map(|t| t.is_float()).collect()
                        } else {
                            let n = infer_arity_from_writes(&written_since_call, abi);
                            vec![false; n]
                        }
                    } else {
                        let n = infer_arity_from_writes(&written_since_call, abi);
                        vec![false; n]
                    };

                    args.clear();
                    let mut int_idx = 0usize;
                    let mut fp_idx = 0usize;
                    let mut stack_idx = 0i64;
                    let shadow = if is_win { 32i64 } else { 0i64 };

                    for is_fp in arg_is_float {
                        if is_fp {
                            if is_win {
                                // Win64 shares slot index between int and float regs.
                                let slot = int_idx.max(fp_idx);
                                if let Some(&r) = abi.float_arg_regs.get(slot) {
                                    let bits = recent_reg_expr
                                        .get(&r)
                                        .map(|e| e.bits())
                                        .unwrap_or(64);
                                    args.push(Expr::var(VarId::Reg(r), bits));
                                } else if let Some(&sp_at_call) =
                                    call_sp_offsets.get(&(baddr, cur_call_ord))
                                {
                                    args.push(Expr::var(
                                        VarId::Stack(sp_at_call + shadow + stack_idx * 8),
                                        64,
                                    ));
                                    stack_idx += 1;
                                }
                                int_idx = slot + 1;
                                fp_idx = slot + 1;
                            } else if let Some(&r) = abi.float_arg_regs.get(fp_idx) {
                                let bits = recent_reg_expr
                                    .get(&r)
                                    .map(|e| e.bits())
                                    .unwrap_or(64);
                                args.push(Expr::var(VarId::Reg(r), bits));
                                fp_idx += 1;
                            } else if let Some(&sp_at_call) =
                                call_sp_offsets.get(&(baddr, cur_call_ord))
                            {
                                args.push(Expr::var(
                                    VarId::Stack(sp_at_call + stack_idx * 8),
                                    64,
                                ));
                                stack_idx += 1;
                            }
                        } else {
                            if is_win {
                                let slot = int_idx.max(fp_idx);
                                if let Some(&r) = abi.arg_regs.get(slot) {
                                    let bits = recent_reg_expr
                                        .get(&r)
                                        .map(|e| e.bits())
                                        .unwrap_or(64);
                                    args.push(Expr::var(VarId::Reg(r), bits));
                                } else if let Some(&sp_at_call) =
                                    call_sp_offsets.get(&(baddr, cur_call_ord))
                                {
                                    args.push(Expr::var(
                                        VarId::Stack(sp_at_call + shadow + stack_idx * 8),
                                        32,
                                    ));
                                    stack_idx += 1;
                                }
                                int_idx = slot + 1;
                                fp_idx = slot + 1;
                            } else if let Some(&r) = abi.arg_regs.get(int_idx) {
                                let bits = recent_reg_expr
                                    .get(&r)
                                    .map(|e| e.bits())
                                    .unwrap_or(64);
                                args.push(Expr::var(VarId::Reg(r), bits));
                                int_idx += 1;
                            } else if let Some(&sp_at_call) =
                                call_sp_offsets.get(&(baddr, cur_call_ord))
                            {
                                args.push(Expr::var(
                                    VarId::Stack(sp_at_call + stack_idx * 8),
                                    32,
                                ));
                                stack_idx += 1;
                            }
                        }
                    }

                    // Caller-saved registers are clobbered by the call.
                    for &cr in abi.caller_saved {
                        recent_reg_expr.remove(&cr);
                    }
                    written_since_call.clear();
                }
                _ => {}
            }
        }
    }
}

fn infer_arity_from_writes(written: &BTreeSet<u16>, abi: &AbiInfo) -> usize {
    let mut n = 0;
    for &r in abi.arg_regs {
        if written.contains(&r) {
            n += 1;
        } else {
            break;
        }
    }
    n
}

fn resolve_simple_expr(
    expr: &Expr,
    env: &HashMap<u16, Expr>,
    image: &BinaryImage,
) -> Expr {
    match expr {
        Expr::Var {
            id: VarId::Reg(r), ..
        } => env.get(r).cloned().unwrap_or_else(|| expr.clone()),
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
            bits,
        } => {
            let l = resolve_simple_expr(lhs, env, image);
            let r = resolve_simple_expr(rhs, env, image);
            if let (Expr::IntLit { value: a, .. }, Expr::IntLit { value: b, .. }) = (&l, &r) {
                let addr = a.wrapping_add(*b) as u64;
                if let Some(s) = image.read_cstring(addr) {
                    return Expr::StringLit(s);
                }
                return Expr::int(addr as i64, *bits);
            }
            if let Expr::StringLit(_) = &l
                && let Expr::IntLit { value: 0, .. } = &r {
                    return l;
                }
            Expr::Binary {
                op: BinOp::Add,
                lhs: Box::new(l),
                rhs: Box::new(r),
                bits: *bits,
            }
        }
        Expr::IntLit { value, .. } if *value > 0 => {
            if let Some(s) = image.read_cstring(*value as u64) {
                return Expr::StringLit(s);
            }
            expr.clone()
        }
        other => other.clone(),
    }
}

/// Computes which ABI argument registers are live-in at function entry (and their widest observed read bitwidth).
fn compute_entry_live_in(func: &IrFunction, abi: &AbiInfo) -> HashMap<VarId, u8> {
    // Only the ABI integer and float argument registers (<= 16 regs) are ever queried by callers.
    const MAX_ARG_REGS: usize = 16;
    let mut tracked = [VarId::Reg(0); MAX_ARG_REGS];
    let mut n_tracked = 0usize;
    for &r in abi.arg_regs.iter().chain(abi.float_arg_regs.iter()) {
        if n_tracked < MAX_ARG_REGS {
            let v = VarId::Reg(r);
            if !tracked[..n_tracked].contains(&v) {
                tracked[n_tracked] = v;
                n_tracked += 1;
            }
        }
    }
    if n_tracked == 0 || func.blocks.is_empty() {
        return HashMap::new();
    }

    let slot_of = |v: VarId| -> Option<usize> {
        if !matches!(v, VarId::Reg(_)) {
            return None;
        }
        tracked[..n_tracked].iter().position(|&t| t == v)
    };

    let mut caller_saved_mask: u32 = 0;
    for &cr in abi.caller_saved {
        if let Some(s) = slot_of(VarId::Reg(cr)) {
            caller_saved_mask |= 1u32 << s;
        }
    }

    let n_blocks = func.blocks.len();
    let mut block_addrs = Vec::with_capacity(n_blocks);
    let mut addr_to_idx: HashMap<u64, usize> = HashMap::with_capacity(n_blocks);
    for (i, &addr) in func.blocks.keys().enumerate() {
        block_addrs.push(addr);
        addr_to_idx.insert(addr, i);
    }

    let mut use_widths: Vec<[u8; MAX_ARG_REGS]> = vec![[0u8; MAX_ARG_REGS]; n_blocks];
    let mut def_masks: Vec<u32> = vec![0u32; n_blocks];
    let mut succs: Vec<Vec<usize>> = Vec::with_capacity(n_blocks);
    let mut rvars: Vec<(VarId, u8)> = Vec::with_capacity(16);

    for (bi, &addr) in block_addrs.iter().enumerate() {
        let blk = &func.blocks[&addr];
        let mut uses = [0u8; MAX_ARG_REGS];
        let mut defs: u32 = 0;
        for st in &blk.stmts {
            rvars.clear();
            collect_stmt_reads_with_bits(st, &mut rvars);
            for &(v, b) in &rvars {
                if let Some(s) = slot_of(v)
                    && (defs & (1u32 << s)) == 0
                {
                    uses[s] = uses[s].max(b.max(1));
                }
            }
            match st {
                IrStmt::Assign { dst, .. } => {
                    if let Some(s) = slot_of(*dst) {
                        defs |= 1u32 << s;
                    }
                }
                IrStmt::CallStmt { .. } => {
                    defs |= caller_saved_mask;
                }
                _ => {}
            }
        }
        rvars.clear();
        collect_term_reads_with_bits(&blk.term, &mut rvars);
        for &(v, b) in &rvars {
            // Do not treat raw return register in Return as a live-in parameter unless also written/used as arg!
            if matches!(blk.term, Terminator::Return(_)) && v == VarId::Reg(abi.ret_reg) {
                continue;
            }
            if let Some(s) = slot_of(v)
                && (defs & (1u32 << s)) == 0
            {
                uses[s] = uses[s].max(b.max(1));
            }
        }
        use_widths[bi] = uses;
        def_masks[bi] = defs;
        succs.push(
            blk.term
                .successors()
                .into_iter()
                .filter_map(|s| addr_to_idx.get(&s).copied())
                .collect(),
        );
    }

    let mut live_in: Vec<[u8; MAX_ARG_REGS]> = vec![[0u8; MAX_ARG_REGS]; n_blocks];
    let mut changed = true;
    while changed {
        changed = false;
        for bi in (0..n_blocks).rev() {
            let mut out = [0u8; MAX_ARG_REGS];
            for &si in &succs[bi] {
                let s_in = &live_in[si];
                for s in 0..n_tracked {
                    if s_in[s] > out[s] {
                        out[s] = s_in[s];
                    }
                }
            }
            let defs = def_masks[bi];
            let mut new_in = use_widths[bi];
            for s in 0..n_tracked {
                if (defs & (1u32 << s)) == 0 && out[s] > new_in[s] {
                    new_in[s] = out[s];
                }
            }
            if live_in[bi] != new_in {
                live_in[bi] = new_in;
                changed = true;
            }
        }
    }

    let mut result = HashMap::with_capacity(n_tracked);
    if let Some(&entry_idx) = addr_to_idx.get(&func.entry) {
        for (s, &v) in tracked[..n_tracked].iter().enumerate() {
            let w = live_in[entry_idx][s];
            if w > 0 {
                result.insert(v, w);
            }
        }
    }
    result
}

/// Determines whether a function actually returns a value (rather than being `void`).
/// A function returns a value iff on some path into a `Return` block, `ret_var` was written
/// and NOT already consumed as a temporary operand (e.g. in a comparison or store) afterward.
fn function_returns_value(func: &IrFunction, ret_var: VarId) -> bool {
    let preds = build_predecessors(func);

    // Track per-block whether `ret_var` is "freshly produced and unconsumed" at block exit.
    // State: None = unknown/unchanged, Some(true) = unconsumed return def, Some(false) = consumed/clobbered.
    let eval_block = |blk: &crate::ir::IrBlock, mut state: bool| -> bool {
        for st in &blk.stmts {
            let mut reads = Vec::new();
            collect_stmt_reads_with_bits(st, &mut reads);
            let reads_ret = reads.iter().any(|(v, _)| *v == ret_var);
            match st {
                IrStmt::Assign { dst, .. } if *dst == ret_var => {
                    // Self-update (`eax += x`) or fresh assignment produces an unconsumed value in ret_var.
                    state = true;
                }
                IrStmt::CallStmt {
                    ret_dst: Some((dst, _)),
                    target: ct,
                    ..
                } if *dst == ret_var => {
                    let is_void = matches!(
                        ct,
                        CallTarget::Direct { name: Some(n), .. }
                            if lookup_stdlib_signature(n).map(|s| s.ret == CType::Void).unwrap_or(false)
                    );
                    state = !is_void;
                }
                _ => {
                    if reads_ret {
                        // `ret_var` was consumed as an operand (e.g. `store` or `assign` to another var)!
                        state = false;
                    }
                }
            }
        }
        // If the block's branch condition consumed `ret_var` (e.g. `cmp i, eax; jl loop` in `bubble_sort`!),
        // then `ret_var` was a scratch temp, NOT a return value!
        let mut t_reads = Vec::new();
        match &blk.term {
            Terminator::Branch { cond, .. } => collect_expr_reads_with_bits(cond, &mut t_reads),
            Terminator::Switch { expr, .. } | Terminator::IndirectJump(expr) => {
                collect_expr_reads_with_bits(expr, &mut t_reads);
            }
            _ => {}
        }
        if t_reads.iter().any(|(v, _)| *v == ret_var) {
            state = false;
        }
        state
    };

    // Fixed-point forward propagation of `has_unconsumed_ret`.
    let mut exit_state: HashMap<u64, bool> = HashMap::new();
    let mut changed = true;
    while changed {
        changed = false;
        for (&addr, blk) in &func.blocks {
            let in_state = if addr == func.entry {
                false
            } else {
                preds
                    .get(&addr)
                    .map(|ps| ps.iter().any(|p| exit_state.get(p).copied().unwrap_or(false)))
                    .unwrap_or(false)
            };
            let out_state = eval_block(blk, in_state);
            if exit_state.get(&addr).copied() != Some(out_state) {
                exit_state.insert(addr, out_state);
                changed = true;
            }
        }
    }

    for (&addr, blk) in &func.blocks {
        if matches!(blk.term, Terminator::Return(_))
            && exit_state.get(&addr).copied().unwrap_or(false) {
                return true;
            }
    }
    false
}

/// Returns all stack offsets whose address (`&stack_slot`) is taken anywhere in the function.
pub fn find_addr_taken_stack_offsets(func: &IrFunction) -> Vec<i64> {
    let mut taken: BTreeSet<VarId> = BTreeSet::new();
    for blk in func.blocks.values() {
        for st in &blk.stmts {
            collect_addr_taken_stmt(st, &mut taken);
        }
    }
    taken
        .into_iter()
        .filter_map(|v| match v {
            VarId::Stack(off) => Some(off),
            _ => None,
        })
        .collect()
}

fn infer_ret_bits(func: &IrFunction, ret_var: VarId) -> u8 {
    let mut width = None;
    for blk in func.blocks.values() {
        if matches!(blk.term, Terminator::Return(Some(_))) {
            for st in blk.stmts.iter().rev() {
                match st {
                    IrStmt::Assign { dst, bits, .. } if *dst == ret_var => {
                        width = Some(width.map_or(*bits, |w: u8| w.max(*bits)));
                        break;
                    }
                    IrStmt::CallStmt {
                        target: CallTarget::Direct { name: Some(n), .. },
                        ..
                    } => {
                        if let Some(sig) = lookup_stdlib_signature(n) {
                            let b = sig.ret.bit_width();
                            if b > 0 {
                                width = Some(width.map_or(b, |w: u8| w.max(b)));
                            }
                        }
                        break;
                    }
                    _ => {}
                }
            }
        }
    }
    width.unwrap_or(32)
}

fn collect_expr_reads_with_bits(e: &Expr, out: &mut Vec<(VarId, u8)>) {
    match e {
        Expr::Var { id, bits } => out.push((*id, *bits)),
        Expr::AddrOf(x) | Expr::Unary { expr: x, .. } | Expr::Cast { expr: x, .. } => {
            collect_expr_reads_with_bits(x, out);
        }
        Expr::Load { addr, .. } => collect_expr_reads_with_bits(addr, out),
        Expr::ArrayIndex { base, index, .. } => {
            collect_expr_reads_with_bits(base, out);
            collect_expr_reads_with_bits(index, out);
        }
        Expr::Binary { lhs, rhs, .. } | Expr::Compare { lhs, rhs, .. } => {
            collect_expr_reads_with_bits(lhs, out);
            collect_expr_reads_with_bits(rhs, out);
        }
        Expr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            collect_expr_reads_with_bits(cond, out);
            collect_expr_reads_with_bits(then_expr, out);
            collect_expr_reads_with_bits(else_expr, out);
        }
        Expr::Call { target, args, .. } => {
            if let CallTarget::Indirect(x) = target {
                collect_expr_reads_with_bits(x, out);
            }
            for a in args {
                collect_expr_reads_with_bits(a, out);
            }
        }
        _ => {}
    }
}

fn collect_stmt_reads_with_bits(st: &IrStmt, out: &mut Vec<(VarId, u8)>) {
    match st {
        IrStmt::Assign { value, .. } => collect_expr_reads_with_bits(value, out),
        IrStmt::Store { addr, value, .. } => {
            collect_expr_reads_with_bits(addr, out);
            collect_expr_reads_with_bits(value, out);
        }
        IrStmt::ArrayStore {
            base, index, value, ..
        } => {
            collect_expr_reads_with_bits(base, out);
            collect_expr_reads_with_bits(index, out);
            collect_expr_reads_with_bits(value, out);
        }
        IrStmt::FieldStore { base, value, .. } => {
            collect_expr_reads_with_bits(base, out);
            collect_expr_reads_with_bits(value, out);
        }
        IrStmt::SetFlags { lhs, rhs, .. } => {
            collect_expr_reads_with_bits(lhs, out);
            collect_expr_reads_with_bits(rhs, out);
        }
        IrStmt::CallStmt { target, args, .. } => {
            if let CallTarget::Indirect(e) = target {
                collect_expr_reads_with_bits(e, out);
            }
            for a in args {
                collect_expr_reads_with_bits(a, out);
            }
        }
        IrStmt::Nop => {}
    }
}

fn collect_term_reads_with_bits(term: &Terminator, out: &mut Vec<(VarId, u8)>) {
    match term {
        Terminator::Branch { cond, .. } => collect_expr_reads_with_bits(cond, out),
        Terminator::Switch { expr, .. } | Terminator::IndirectJump(expr) => {
            collect_expr_reads_with_bits(expr, out);
        }
        Terminator::Return(Some(e)) => collect_expr_reads_with_bits(e, out),
        _ => {}
    }
}

fn collect_addr_taken_expr(e: &Expr, out: &mut BTreeSet<VarId>) {
    match e {
        Expr::AddrOf(inner) => {
            if let Expr::Var { id, .. } = inner.as_ref() {
                out.insert(*id);
            }
            collect_addr_taken_expr(inner, out);
        }
        Expr::Unary { expr, .. } | Expr::Cast { expr, .. } | Expr::Load { addr: expr, .. } => {
            collect_addr_taken_expr(expr, out);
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
            collect_addr_taken_expr(base, out);
            collect_addr_taken_expr(index, out);
        }
        Expr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            collect_addr_taken_expr(cond, out);
            collect_addr_taken_expr(then_expr, out);
            collect_addr_taken_expr(else_expr, out);
        }
        Expr::Call { args, .. } => {
            for a in args {
                collect_addr_taken_expr(a, out);
            }
        }
        _ => {}
    }
}

fn collect_addr_taken_stmt(st: &IrStmt, out: &mut BTreeSet<VarId>) {
    match st {
        IrStmt::Assign { value, .. } => collect_addr_taken_expr(value, out),
        IrStmt::Store { addr, value, .. } => {
            collect_addr_taken_expr(addr, out);
            collect_addr_taken_expr(value, out);
        }
        IrStmt::ArrayStore {
            base, index, value, ..
        } => {
            collect_addr_taken_expr(base, out);
            collect_addr_taken_expr(index, out);
            collect_addr_taken_expr(value, out);
        }
        IrStmt::CallStmt { args, .. } => {
            for a in args {
                collect_addr_taken_expr(a, out);
            }
        }
        _ => {}
    }
}

fn rewrite_vars_in_expr(e: &mut Expr, map: &HashMap<VarId, (VarId, u8)>) {
    match e {
        Expr::Var { id, bits } => {
            if let Some(&(new_id, _)) = map.get(id) {
                *id = new_id;
                let _ = bits;
            }
        }
        Expr::AddrOf(x) | Expr::Unary { expr: x, .. } | Expr::Cast { expr: x, .. } => {
            rewrite_vars_in_expr(x, map);
        }
        Expr::Load { addr, .. } => rewrite_vars_in_expr(addr, map),
        Expr::ArrayIndex { base, index, .. } => {
            rewrite_vars_in_expr(base, map);
            rewrite_vars_in_expr(index, map);
        }
        Expr::Binary { lhs, rhs, .. } | Expr::Compare { lhs, rhs, .. } => {
            rewrite_vars_in_expr(lhs, map);
            rewrite_vars_in_expr(rhs, map);
        }
        Expr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            rewrite_vars_in_expr(cond, map);
            rewrite_vars_in_expr(then_expr, map);
            rewrite_vars_in_expr(else_expr, map);
        }
        Expr::Call { target, args, .. } => {
            if let CallTarget::Indirect(x) = target {
                rewrite_vars_in_expr(x, map);
            }
            for a in args {
                rewrite_vars_in_expr(a, map);
            }
        }
        _ => {}
    }
}

fn rewrite_vars_in_stmt(st: &mut IrStmt, map: &HashMap<VarId, (VarId, u8)>) {
    match st {
        IrStmt::Assign { dst, value, .. } => {
            rewrite_vars_in_expr(value, map);
            if let Some(&(new_id, _)) = map.get(dst) {
                *dst = new_id;
            }
        }
        IrStmt::Store { addr, value, .. } => {
            rewrite_vars_in_expr(addr, map);
            rewrite_vars_in_expr(value, map);
        }
        IrStmt::ArrayStore {
            base, index, value, ..
        } => {
            rewrite_vars_in_expr(base, map);
            rewrite_vars_in_expr(index, map);
            rewrite_vars_in_expr(value, map);
        }
        IrStmt::CallStmt {
            target,
            args,
            ret_dst,
        } => {
            if let CallTarget::Indirect(x) = target {
                rewrite_vars_in_expr(x, map);
            }
            for a in args {
                rewrite_vars_in_expr(a, map);
            }
            if let Some((dst, _)) = ret_dst
                && let Some(&(new_id, _)) = map.get(dst) {
                    *dst = new_id;
                }
        }
        _ => {}
    }
}

fn rewrite_vars_in_term(term: &mut Terminator, map: &HashMap<VarId, (VarId, u8)>) {
    match term {
        Terminator::Branch { cond, .. } => rewrite_vars_in_expr(cond, map),
        Terminator::Switch { expr, .. } | Terminator::IndirectJump(expr) => {
            rewrite_vars_in_expr(expr, map);
        }
        Terminator::Return(Some(e)) => rewrite_vars_in_expr(e, map),
        _ => {}
    }
}
