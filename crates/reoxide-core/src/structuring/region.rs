use crate::cfg::dom::{DomInfo, NaturalLoop};
use crate::ir::{BinOp, CmpOp, Expr, IrFunction, IrStmt, Terminator, VarId};
use crate::structuring::{body_always_exits, CStmt};
use std::collections::{HashMap, HashSet, VecDeque};

#[derive(Clone, Copy)]
struct LoopContext {
    header: u64,
    exit: Option<u64>,
}

/// Converts a function's IR CFG into a clean, high-level structured C AST,
/// eliminating `goto`s and synthesizing `for`, `while`, `do-while`, `if`/`else if`,
/// `switch`, short-circuit `&&`/`||`, and idiomatic compound operators.
pub fn structure_function(func: &IrFunction) -> Vec<CStmt> {
    let dom = DomInfo::compute(func);
    let mut visited = HashSet::with_capacity(func.blocks.len());
    let mut ast = structure_region(func, &dom, func.entry, None, None, &mut visited, 0);

    // Strip provisional block labels unless targeted by an emitted `goto`, before AST refinements run.
    let mut goto_targets = HashSet::new();
    collect_goto_targets(&ast, &mut goto_targets);
    prune_unused_labels(&mut ast, &goto_targets);

    // Run high-level AST refinements to fixed point for idiomatic human-like C.
    for _ in 0..4 {
        ast = refine_stmts(ast, func);
    }
    // Strip redundant trailing `return;` at the very end of a void function.
    if func.ret_type == crate::ir::CType::Void && matches!(ast.last(), Some(CStmt::Return(None))) {
        ast.pop();
    }
    ast
}

fn collect_goto_targets(stmts: &[CStmt], out: &mut HashSet<u64>) {
    for st in stmts {
        match st {
            CStmt::Goto(addr) => {
                out.insert(*addr);
            }
            CStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_goto_targets(then_body, out);
                collect_goto_targets(else_body, out);
            }
            CStmt::While { body, .. } | CStmt::DoWhile { body, .. } | CStmt::For { body, .. } => {
                collect_goto_targets(body, out);
            }
            CStmt::Switch { cases, default, .. } => {
                for (_, b) in cases {
                    collect_goto_targets(b, out);
                }
                if let Some(d) = default {
                    collect_goto_targets(d, out);
                }
            }
            _ => {}
        }
    }
}

fn prune_unused_labels(stmts: &mut Vec<CStmt>, targets: &HashSet<u64>) {
    stmts.retain(|st| !matches!(st, CStmt::Label(addr) if !targets.contains(addr)));
    for st in stmts.iter_mut() {
        match st {
            CStmt::If {
                then_body,
                else_body,
                ..
            } => {
                prune_unused_labels(then_body, targets);
                prune_unused_labels(else_body, targets);
            }
            CStmt::While { body, .. } | CStmt::DoWhile { body, .. } | CStmt::For { body, .. } => {
                prune_unused_labels(body, targets);
            }
            CStmt::Switch { cases, default, .. } => {
                for (_, b) in cases {
                    prune_unused_labels(b, targets);
                }
                if let Some(d) = default {
                    prune_unused_labels(d, targets);
                }
            }
            _ => {}
        }
    }
}

fn structure_region(
    func: &IrFunction,
    dom: &DomInfo,
    start: u64,
    stop: Option<u64>,
    loop_ctx: Option<LoopContext>,
    visited: &mut HashSet<u64>,
    depth: usize,
) -> Vec<CStmt> {
    let mut out = Vec::new();
    let mut cur = start;

    if depth > 128 {
        out.push(CStmt::Goto(cur));
        return out;
    }

    loop {
        if Some(cur) == stop {
            break;
        }
        if let Some(lc) = loop_ctx {
            if cur == lc.header {
                out.push(CStmt::Continue);
                break;
            }
            if Some(cur) == lc.exit {
                out.push(CStmt::Break);
                break;
            }
        }
        let Some(blk) = func.blocks.get(&cur) else {
            break;
        };

        // Check if `cur` is a natural loop header we haven't entered yet!
        if let Some(lp) = dom.loop_at(cur) {
            let entering_new_loop = loop_ctx.is_none_or(|lc| lc.header != cur);
            if entering_new_loop && !visited.contains(&cur) {
                visited.insert(cur);
                out.push(CStmt::Label(cur));
                let (loop_stmt, next_after) =
                    structure_loop(func, dom, lp, stop, visited, depth + 1);
                out.push(loop_stmt);
                if let Some(next_b) = next_after {
                    cur = next_b;
                    continue;
                } else {
                    break;
                }
            }
        }

        // Prevent infinite recursion and exponential duplication on shared/irreducible blocks.
        if !visited.insert(cur) {
            // Duplicate tiny terminal blocks (e.g. `return 0;` or panic calls) cleanly instead of emitting a goto.
            if is_tiny_terminal_block(blk) {
                emit_block_stmts(&blk.stmts, &mut out);
                if let Terminator::Return(ref e) = blk.term {
                    out.push(CStmt::Return(e.clone()));
                }
            } else {
                out.push(CStmt::Goto(cur));
            }
            break;
        }
        out.push(CStmt::Label(cur));

        // Check for short-circuit `&&` / `||` branch chains before emitting block statements.
        if let Some((combined_cond, true_t, false_t, consumed)) =
            try_collapse_short_circuit(func, cur, &blk.term)
        {
            emit_block_stmts(&blk.stmts, &mut out);
            for cb in consumed {
                visited.insert(cb);
            }
            let merge =
                find_branch_merge(func, dom, cur, true_t, false_t, stop, loop_ctx, visited);
            emit_structured_branch(
                func,
                dom,
                combined_cond,
                true_t,
                false_t,
                merge,
                stop,
                loop_ctx,
                visited,
                depth,
                &mut out,
            );
            if let Some(m) = merge
                && Some(m) != stop
                && loop_ctx.is_none_or(|lc| m != lc.header && Some(m) != lc.exit)
            {
                cur = m;
                continue;
            }
            break;
        }

        emit_block_stmts(&blk.stmts, &mut out);

        match &blk.term {
            Terminator::Jump(target) => {
                cur = *target;
            }
            Terminator::Branch {
                cond,
                true_target,
                false_target,
            } => {
                let merge = find_branch_merge(
                    func,
                    dom,
                    cur,
                    *true_target,
                    *false_target,
                    stop,
                    loop_ctx,
                    visited,
                );
                emit_structured_branch(
                    func,
                    dom,
                    cond.clone(),
                    *true_target,
                    *false_target,
                    merge,
                    stop,
                    loop_ctx,
                    visited,
                    depth,
                    &mut out,
                );
                if let Some(m) = merge
                    && Some(m) != stop
                    && loop_ctx.is_none_or(|lc| m != lc.header && Some(m) != lc.exit)
                {
                    cur = m;
                    continue;
                }
                break;
            }
            Terminator::Switch {
                expr,
                cases,
                default,
            } => {
                let merge = dom.immediate_post_dom(cur);
                let branch_stop = merge.or(stop);
                // Group case values that jump to the exact same target block (`case 6: case 7:`).
                let mut target_order: Vec<u64> = Vec::new();
                let mut target_vals: HashMap<u64, Vec<i64>> = HashMap::new();
                for &(val, target) in cases {
                    if !target_vals.contains_key(&target) {
                        target_order.push(target);
                    }
                    target_vals.entry(target).or_default().push(val);
                }

                let mut grouped: Vec<(Vec<i64>, Vec<CStmt>)> = Vec::new();
                for target in target_order {
                    let vals = target_vals.remove(&target).unwrap_or_default();
                    let body = structure_region(
                        func,
                        dom,
                        target,
                        branch_stop,
                        loop_ctx,
                        visited,
                        depth + 1,
                    );
                    grouped.push((vals, body));
                }
                let def_body = default.and_then(|d| {
                    if Some(d) == merge {
                        None
                    } else {
                        let b = structure_region(
                            func,
                            dom,
                            d,
                            branch_stop,
                            loop_ctx,
                            visited,
                            depth + 1,
                        );
                        Some(b)
                    }
                });
                out.push(CStmt::Switch {
                    expr: expr.clone(),
                    cases: grouped,
                    default: def_body,
                });
                if let Some(m) = merge
                    && Some(m) != stop
                    && loop_ctx.is_none_or(|lc| m != lc.header && Some(m) != lc.exit)
                {
                    cur = m;
                    continue;
                }
                break;
            }
            Terminator::Return(val) => {
                out.push(CStmt::Return(val.clone()));
                break;
            }
            Terminator::IndirectJump(_) | Terminator::Unreachable => {
                break;
            }
        }
    }

    out
}

fn structure_loop(
    func: &IrFunction,
    dom: &DomInfo,
    lp: &NaturalLoop,
    outer_stop: Option<u64>,
    visited: &mut HashSet<u64>,
    depth: usize,
) -> (CStmt, Option<u64>) {
    let h = lp.header;
    let header_blk = &func.blocks[&h];

    // Pick canonical loop exit outside loop body.
    let loop_exit = pick_loop_exit(func, dom, lp, outer_stop);
    let inner_ctx = LoopContext {
        header: h,
        exit: loop_exit,
    };

    // Case 1: Single-block do-while loop (`h` branches directly back to `h` or exits!).
    if lp.body.len() == 1
        && let Terminator::Branch {
            cond,
            true_target,
            false_target,
        } = &header_blk.term
        {
            if *true_target == h && Some(*false_target) == loop_exit {
                let mut body = Vec::new();
                emit_block_stmts(&header_blk.stmts, &mut body);
                return (
                    CStmt::DoWhile {
                        body,
                        cond: cond.clone(),
                    },
                    loop_exit,
                );
            }
            if *false_target == h && Some(*true_target) == loop_exit {
                let mut body = Vec::new();
                emit_block_stmts(&header_blk.stmts, &mut body);
                return (
                    CStmt::DoWhile {
                        body,
                        cond: cond.negate_cond(),
                    },
                    loop_exit,
                );
            }
        }

    // Case 2: Classic pre-tested `while` loop (`h` has no stmts and branches into body vs exit).
    if header_blk.stmts.is_empty()
        && let Terminator::Branch {
            cond,
            true_target,
            false_target,
        } = &header_blk.term
        {
            if lp.body.contains(true_target) && !lp.body.contains(false_target) {
                let body = structure_region(
                    func,
                    dom,
                    *true_target,
                    Some(h),
                    Some(inner_ctx),
                    visited,
                    depth + 1,
                );
                return (
                    CStmt::While {
                        cond: cond.clone(),
                        body,
                    },
                    Some(*false_target),
                );
            }
            if lp.body.contains(false_target) && !lp.body.contains(true_target) {
                let body = structure_region(
                    func,
                    dom,
                    *false_target,
                    Some(h),
                    Some(inner_ctx),
                    visited,
                    depth + 1,
                );
                return (
                    CStmt::While {
                        cond: cond.negate_cond(),
                        body,
                    },
                    Some(*true_target),
                );
            }
        }

    // Case 3: Multi-block post-tested `do-while` loop (unique latch ending in cond branch to `h` vs `loop_exit`).
    if lp.latches.len() == 1 && lp.latches[0] != h {
        let latch = lp.latches[0];
        if let Some(latch_blk) = func.blocks.get(&latch)
            && let Terminator::Branch {
                cond,
                true_target,
                false_target,
            } = &latch_blk.term
            {
                let (is_dowhile, loop_cond) =
                    if *true_target == h && Some(*false_target) == loop_exit {
                        (true, cond.clone())
                    } else if *false_target == h && Some(*true_target) == loop_exit {
                        (true, cond.negate_cond())
                    } else {
                        (false, cond.clone())
                    };
                if is_dowhile {
                    // Structure from `h` stopping at `latch`, then append `latch`'s statements!
                    let mut body = Vec::new();
                    emit_block_stmts(&header_blk.stmts, &mut body);
                    match &header_blk.term {
                        Terminator::Jump(next) => {
                            let rest = structure_region(
                                func,
                                dom,
                                *next,
                                Some(latch),
                                Some(inner_ctx),
                                visited,
                                depth + 1,
                            );
                            body.extend(rest);
                        }
                        Terminator::Branch {
                            cond: hc,
                            true_target: ht,
                            false_target: hf,
                        } => {
                            let merge = find_branch_merge(
                                func,
                                dom,
                                h,
                                *ht,
                                *hf,
                                Some(latch),
                                Some(inner_ctx),
                                visited,
                            );
                            emit_structured_branch(
                                func,
                                dom,
                                hc.clone(),
                                *ht,
                                *hf,
                                merge,
                                Some(latch),
                                Some(inner_ctx),
                                visited,
                                depth + 1,
                                &mut body,
                            );
                            if let Some(m) = merge
                                && m != latch
                                && Some(m) != loop_exit
                                && m != h
                            {
                                body.extend(structure_region(
                                    func,
                                    dom,
                                    m,
                                    Some(latch),
                                    Some(inner_ctx),
                                    visited,
                                    depth + 1,
                                ));
                            }
                        }
                        _ => {}
                    }
                    visited.insert(latch);
                    emit_block_stmts(&latch_blk.stmts, &mut body);
                    return (
                        CStmt::DoWhile {
                            body,
                            cond: loop_cond,
                        },
                        loop_exit,
                    );
                }
            }
    }

    // Case 4: General loop -> `while (1)` with structured body + `break` / `continue`.
    let mut body = Vec::new();
    emit_block_stmts(&header_blk.stmts, &mut body);
    match &header_blk.term {
        Terminator::Jump(next) => {
            body.extend(structure_region(
                func,
                dom,
                *next,
                Some(h),
                Some(inner_ctx),
                visited,
                depth + 1,
            ));
        }
        Terminator::Branch {
            cond,
            true_target,
            false_target,
        } => {
            if !lp.body.contains(false_target) && lp.body.contains(true_target) {
                body.push(CStmt::If {
                    cond: cond.negate_cond(),
                    then_body: vec![CStmt::Break],
                    else_body: vec![],
                });
                body.extend(structure_region(
                    func,
                    dom,
                    *true_target,
                    Some(h),
                    Some(inner_ctx),
                    visited,
                    depth + 1,
                ));
            } else if !lp.body.contains(true_target) && lp.body.contains(false_target) {
                body.push(CStmt::If {
                    cond: cond.clone(),
                    then_body: vec![CStmt::Break],
                    else_body: vec![],
                });
                body.extend(structure_region(
                    func,
                    dom,
                    *false_target,
                    Some(h),
                    Some(inner_ctx),
                    visited,
                    depth + 1,
                ));
            } else {
                let merge = find_branch_merge(
                    func,
                    dom,
                    h,
                    *true_target,
                    *false_target,
                    Some(h),
                    Some(inner_ctx),
                    visited,
                );
                emit_structured_branch(
                    func,
                    dom,
                    cond.clone(),
                    *true_target,
                    *false_target,
                    merge,
                    Some(h),
                    Some(inner_ctx),
                    visited,
                    depth + 1,
                    &mut body,
                );
                if let Some(m) = merge
                    && m != h
                    && Some(m) != loop_exit
                {
                    body.extend(structure_region(
                        func,
                        dom,
                        m,
                        Some(h),
                        Some(inner_ctx),
                        visited,
                        depth + 1,
                    ));
                }
            }
        }
        Terminator::Return(val) => {
            body.push(CStmt::Return(val.clone()));
        }
        _ => {}
    }

    (
        CStmt::While {
            cond: Expr::int(1, 32),
            body,
        },
        loop_exit,
    )
}

fn pick_loop_exit(
    func: &IrFunction,
    dom: &DomInfo,
    lp: &NaturalLoop,
    outer_stop: Option<u64>,
) -> Option<u64> {
    if lp.exits.is_empty() {
        return outer_stop;
    }
    if lp.exits.len() == 1 {
        return lp.exits.iter().next().copied();
    }
    // Prefer the header's own exit successor!
    if let Some(hblk) = func.blocks.get(&lp.header) {
        for s in hblk.term.successors() {
            if lp.exits.contains(&s) {
                return Some(s);
            }
        }
    }
    // Prefer the latch's own exit successor!
    for &l in &lp.latches {
        if let Some(lblk) = func.blocks.get(&l) {
            for s in lblk.term.successors() {
                if lp.exits.contains(&s) {
                    return Some(s);
                }
            }
        }
    }
    if let Some(ipd) = dom.immediate_post_dom(lp.header)
        && !lp.body.contains(&ipd)
    {
        return Some(ipd);
    }
    lp.exits.iter().next().copied()
}

#[allow(clippy::too_many_arguments)]
fn find_branch_merge(
    func: &IrFunction,
    dom: &DomInfo,
    cur: u64,
    t: u64,
    f: u64,
    stop: Option<u64>,
    loop_ctx: Option<LoopContext>,
    visited: &HashSet<u64>,
) -> Option<u64> {
    if t == f {
        return Some(t);
    }
    if Some(t) == stop || Some(f) == stop {
        return stop;
    }
    if let Some(lc) = loop_ctx {
        if t == lc.header || f == lc.header {
            return Some(lc.header);
        }
        if Some(t) == lc.exit || Some(f) == lc.exit {
            return lc.exit;
        }
    }
    // Immediate post-dominator is the canonical merge point!
    if let Some(ipd) = dom.immediate_post_dom(cur) {
        // Don't pick a merge outside a loop if we're structuring inside a loop.
        if let Some(lc) = loop_ctx
            && let Some(lp) = dom.loop_at(lc.header)
            && !lp.body.contains(&ipd)
        {
            return lc.exit;
        }
        if func.blocks.contains_key(&ipd) {
            return Some(ipd);
        }
    }
    // Fallback when one arm can panic/return early (making ipdom == VIRTUAL_EXIT):
    // find the earliest common non-terminal continuation reachable from both arms.
    if let Some(m) = find_common_merge_fallback(func, dom, t, f, stop, loop_ctx, visited) {
        return Some(m);
    }
    stop
}

fn find_common_merge_fallback(
    func: &IrFunction,
    dom: &DomInfo,
    t: u64,
    f: u64,
    stop: Option<u64>,
    loop_ctx: Option<LoopContext>,
    visited: &HashSet<u64>,
) -> Option<u64> {
    const MAX_SCAN: usize = 256;
    let loop_body = loop_ctx.and_then(|lc| dom.loop_at(lc.header)).map(|lp| &lp.body);
    let is_boundary = |b: u64| -> bool {
        Some(b) == stop
            || visited.contains(&b)
            || loop_ctx.is_some_and(|lc| b == lc.header || Some(b) == lc.exit)
            || loop_body.is_some_and(|body| !body.contains(&b))
    };
    if is_boundary(t) || is_boundary(f) {
        return None;
    }
    // Fast-path O(1) rejection for early-return / panic branches (no successors -> cannot merge).
    let has_succs = |b: u64| {
        func.blocks.get(&b).is_some_and(|blk| {
            !matches!(
                blk.term,
                Terminator::Return(_) | Terminator::Unreachable | Terminator::IndirectJump(_)
            )
        })
    };
    if !has_succs(t) || !has_succs(f) {
        return None;
    }

    let collect_reach = |start: u64| -> HashSet<u64> {
        let mut seen = HashSet::new();
        let mut q = VecDeque::new();
        seen.insert(start);
        q.push_back(start);
        while let Some(u) = q.pop_front() {
            if seen.len() >= MAX_SCAN {
                break;
            }
            if let Some(blk) = func.blocks.get(&u) {
                for s in blk.term.successors() {
                    if !is_boundary(s) && func.blocks.contains_key(&s) && seen.insert(s) {
                        q.push_back(s);
                    }
                }
            }
        }
        seen
    };

    let reach_t = collect_reach(t);
    let reach_f = collect_reach(f);

    let mut candidates: Vec<(usize, u64)> = reach_t
        .intersection(&reach_f)
        .copied()
        .filter(|&m| {
            func.blocks
                .get(&m)
                .is_some_and(|blk| !is_tiny_terminal_block(blk))
        })
        .map(|m| (dom.rpo_index(m).unwrap_or(usize::MAX), m))
        .collect();
    if candidates.is_empty() {
        return None;
    }
    if stop.is_none() {
        return candidates.into_iter().min_by_key(|&(r, _)| r).map(|(_, m)| m);
    }

    candidates.sort_unstable_by_key(|&(r, _)| r);
    let Some(s_stop) = stop else {
        return Some(candidates[0].1);
    };

    let can_bypass = |start: u64, m: u64| -> bool {
        if start == m {
            return false;
        }
        let mut seen = HashSet::new();
        let mut q = VecDeque::new();
        seen.insert(start);
        q.push_back(start);
        while let Some(u) = q.pop_front() {
            if seen.len() >= MAX_SCAN {
                return true;
            }
            if let Some(b) = func.blocks.get(&u) {
                for nxt in b.term.successors() {
                    if nxt == s_stop {
                        return true;
                    }
                    if nxt == m || is_boundary(nxt) {
                        continue;
                    }
                    if func.blocks.contains_key(&nxt) && seen.insert(nxt) {
                        q.push_back(nxt);
                    }
                }
            }
        }
        false
    };

    // Only probe the earliest few RPO join points (avoiding O(|reach| * MAX_SCAN) work).
    candidates.iter().take(4).map(|&(_, m)| m).find(|&m| !can_bypass(t, m) && !can_bypass(f, m))
}

#[allow(clippy::too_many_arguments)]
fn emit_structured_branch(
    func: &IrFunction,
    dom: &DomInfo,
    cond: Expr,
    true_target: u64,
    false_target: u64,
    merge: Option<u64>,
    stop: Option<u64>,
    loop_ctx: Option<LoopContext>,
    visited: &mut HashSet<u64>,
    depth: usize,
    out: &mut Vec<CStmt>,
) {
    let branch_stop = merge.or(stop);

    // If `true_target == merge`, invert condition so `then` has the real body and `else` is empty!
    if Some(true_target) == merge && Some(false_target) != merge {
        let then_body = structure_region(
            func,
            dom,
            false_target,
            branch_stop,
            loop_ctx,
            visited,
            depth + 1,
        );
        out.push(CStmt::If {
            cond: cond.negate_cond(),
            then_body,
            else_body: vec![],
        });
        return;
    }

    if Some(false_target) == merge && Some(true_target) != merge {
        let then_body = structure_region(
            func,
            dom,
            true_target,
            branch_stop,
            loop_ctx,
            visited,
            depth + 1,
        );
        out.push(CStmt::If {
            cond,
            then_body,
            else_body: vec![],
        });
        return;
    }

    // Both branches have real code; share `visited` so every block is structured at most once (O(V+E)).
    let then_body = structure_region(
        func,
        dom,
        true_target,
        branch_stop,
        loop_ctx,
        visited,
        depth + 1,
    );
    let else_body = structure_region(
        func,
        dom,
        false_target,
        branch_stop,
        loop_ctx,
        visited,
        depth + 1,
    );

    if then_body.is_empty() && !else_body.is_empty() {
        out.push(CStmt::If {
            cond: cond.negate_cond(),
            then_body: else_body,
            else_body: vec![],
        });
    } else if !then_body.is_empty() || !else_body.is_empty() {
        out.push(CStmt::If {
            cond,
            then_body,
            else_body,
        });
    }
}

/// Collapses two-block short-circuit `&&` and `||` branch chains into a single boolean condition.
fn try_collapse_short_circuit(
    func: &IrFunction,
    _cur: u64,
    term: &Terminator,
) -> Option<(Expr, u64, u64, Vec<u64>)> {
    let Terminator::Branch {
        cond: c1,
        true_target: t1,
        false_target: f1,
    } = term
    else {
        return None;
    };

    // Pattern 1: `t1` is a pure-branch block sharing `f1` (=> `c1 && c2`) or sharing `t2`!
    if let Some(b2) = func.blocks.get(t1)
        && b2.stmts.is_empty()
            && let Terminator::Branch {
                cond: c2,
                true_target: t2,
                false_target: f2,
            } = &b2.term
            {
                if *f2 == *f1 {
                    let combined = Expr::Binary {
                        op: BinOp::LogAnd,
                        lhs: Box::new(c1.clone()),
                        rhs: Box::new(c2.clone()),
                        bits: 8,
                    };
                    return Some((combined, *t2, *f1, vec![*t1]));
                }
                if *t2 == *f1 {
                    let combined = Expr::Binary {
                        op: BinOp::LogAnd,
                        lhs: Box::new(c1.clone()),
                        rhs: Box::new(c2.negate_cond()),
                        bits: 8,
                    };
                    return Some((combined, *f2, *f1, vec![*t1]));
                }
            }

    // Pattern 2: `f1` is a pure-branch block sharing `t1` (=> `c1 || c2`)!
    if let Some(b2) = func.blocks.get(f1)
        && b2.stmts.is_empty()
            && let Terminator::Branch {
                cond: c2,
                true_target: t2,
                false_target: f2,
            } = &b2.term
            {
                if *t2 == *t1 {
                    let combined = Expr::Binary {
                        op: BinOp::LogOr,
                        lhs: Box::new(c1.clone()),
                        rhs: Box::new(c2.clone()),
                        bits: 8,
                    };
                    return Some((combined, *t1, *f2, vec![*f1]));
                }
                if *f2 == *t1 {
                    let combined = Expr::Binary {
                        op: BinOp::LogOr,
                        lhs: Box::new(c1.clone()),
                        rhs: Box::new(c2.negate_cond()),
                        bits: 8,
                    };
                    return Some((combined, *t1, *t2, vec![*f1]));
                }
            }

    None
}

fn is_tiny_terminal_block(blk: &crate::ir::IrBlock) -> bool {
    matches!(blk.term, Terminator::Return(_) | Terminator::Unreachable) && blk.stmts.len() <= 2
}

fn emit_block_stmts(stmts: &[IrStmt], out: &mut Vec<CStmt>) {
    for st in stmts {
        match st {
            IrStmt::Assign { dst, value, .. } => {
                out.push(CStmt::Assign {
                    dst: *dst,
                    value: value.clone(),
                });
            }
            IrStmt::Store { addr, bits, value } => {
                out.push(CStmt::Store {
                    addr: addr.clone(),
                    bits: *bits,
                    value: value.clone(),
                });
            }
            IrStmt::ArrayStore {
                base, index, value, ..
            } => {
                out.push(CStmt::ArrayStore {
                    base: base.clone(),
                    index: index.clone(),
                    value: value.clone(),
                });
            }
            IrStmt::FieldStore {
                base,
                field,
                is_arrow,
                value,
                ..
            } => {
                out.push(CStmt::FieldStore {
                    base: base.clone(),
                    field: field.clone(),
                    is_arrow: *is_arrow,
                    value: value.clone(),
                });
            }
            IrStmt::CallStmt {
                target,
                args,
                ret_dst,
            } => {
                let call = Expr::Call {
                    target: target.clone(),
                    args: args.clone(),
                    ret_bits: ret_dst.map_or(0, |(_, b)| b),
                };
                if let Some((dst, _)) = ret_dst {
                    out.push(CStmt::Assign {
                        dst: *dst,
                        value: call,
                    });
                } else {
                    out.push(CStmt::ExprStmt(call));
                }
            }
            IrStmt::SetFlags { .. } | IrStmt::Nop => {}
        }
    }
}

// ============================================================================
// High-Level AST Refinements: Turning Structured AST into Idiomatic Human C!
// ============================================================================

fn refine_stmts(stmts: Vec<CStmt>, func: &IrFunction) -> Vec<CStmt> {
    // 1. Recursively refine children and convert individual statements to compound ops / ++/--.
    let mut list: Vec<CStmt> = Vec::with_capacity(stmts.len());
    for st in stmts {
        match refine_single_stmt(st, func) {
            Refined::One(s) => list.push(s),
            Refined::Many(ms) => list.extend(ms),
            Refined::None => {}
        }
    }

    // 2. Collapse GCC/Clang guarded `do-while` loops.
    list = collapse_guarded_early_return_loops(list);

    // 3. Synthesize `for (init; cond; step)` loops from `init; while (cond) { body; step; }`!
    list = synthesize_for_loops(list);

    // 4. Recognize `if / else if / else if` chains on the same variable -> `switch (x)`!
    list = list
        .into_iter()
        .map(try_convert_if_chain_to_switch)
        .collect();

    // 4.5. Fold `v = expr; v op= rhs;` -> `v = expr op rhs;` (e.g. `res = factorial(n-1); res *= n;`).
    list = collapse_assign_compound(list);

    // 5. Sink `return tmp;` into `if/else` or `switch` branches when every branch assigns `tmp`!
    list = sink_trailing_return(list);

    // 6. Collapse `tmp = expr; return tmp;` into `return expr;`!
    list = collapse_assign_return(list);

    list
}

fn collapse_assign_compound(stmts: Vec<CStmt>) -> Vec<CStmt> {
    let mut out: Vec<CStmt> = Vec::with_capacity(stmts.len());
    let mut q: VecDeque<CStmt> = stmts.into();
    while let Some(first) = q.pop_front() {
        let can_fold = matches!(
            (&first, q.front()),
            (
                CStmt::Assign { dst: d1, .. },
                Some(CStmt::CompoundAssign {
                    dst: d2,
                    value: e2,
                    ..
                })
            ) if d1 == d2 && !e2.references_var(*d1)
        );
        if can_fold {
            if let (
                CStmt::Assign { dst, value: e1 },
                Some(CStmt::CompoundAssign { op, value: e2, .. }),
            ) = (first, q.pop_front())
            {
                let bits = e1.bits().max(e2.bits());
                out.push(CStmt::Assign {
                    dst,
                    value: Expr::Binary {
                        op,
                        lhs: Box::new(e1),
                        rhs: Box::new(e2),
                        bits,
                    },
                });
            }
            continue;
        }
        out.push(first);
    }
    out
}

enum Refined {
    None,
    One(CStmt),
    Many(Vec<CStmt>),
}

fn refine_single_stmt(stmt: CStmt, func: &IrFunction) -> Refined {
    match stmt {
        // Compound assignment & ++ / -- synthesis!
        CStmt::Assign { dst, value } => {
            // Drop trivial self-assignment `x = x` or `x = (T)x`
            match &value {
                Expr::Var { id, .. } if *id == dst => return Refined::None,
                Expr::Cast { expr, .. }
                    if matches!(expr.as_ref(), Expr::Var { id, .. } if *id == dst) =>
                {
                    return Refined::None;
                }
                _ => {}
            }

            // Check pointer stride adjustment (`p = p + sizeof(T)` -> `p++`)
            let ptr_elem_bytes = func
                .var_types
                .get(&dst)
                .and_then(|t| t.pointee())
                .map(|inner| inner.byte_size() as i64);

            if let Expr::Binary { op, lhs, rhs, .. } = &value {
                let is_self_lhs = matches!(lhs.as_ref(), Expr::Var { id, .. } if *id == dst);
                let is_self_rhs = matches!(rhs.as_ref(), Expr::Var { id, .. } if *id == dst);

                if is_self_lhs {
                    if let Expr::IntLit { value: c, .. } = rhs.as_ref() {
                        let unit = ptr_elem_bytes.unwrap_or(1);
                        if *op == BinOp::Add && *c == unit {
                            return Refined::One(CStmt::IncDec { dst, is_inc: true });
                        }
                        if *op == BinOp::Sub && *c == unit {
                            return Refined::One(CStmt::IncDec { dst, is_inc: false });
                        }
                        if *op == BinOp::Add && unit > 1 && *c % unit == 0 {
                            return Refined::One(CStmt::CompoundAssign {
                                dst,
                                op: BinOp::Add,
                                value: Expr::int(*c / unit, 32),
                            });
                        }
                    }
                    if matches!(
                        op,
                        BinOp::Add
                            | BinOp::Sub
                            | BinOp::Mul
                            | BinOp::SDiv
                            | BinOp::UDiv
                            | BinOp::SRem
                            | BinOp::URem
                            | BinOp::FAdd
                            | BinOp::FSub
                            | BinOp::FMul
                            | BinOp::FDiv
                            | BinOp::BitAnd
                            | BinOp::BitOr
                            | BinOp::BitXor
                            | BinOp::Shl
                            | BinOp::Shr
                            | BinOp::Sar
                    ) {
                        return Refined::One(CStmt::CompoundAssign {
                            dst,
                            op: *op,
                            value: (**rhs).clone(),
                        });
                    }
                } else if is_self_rhs && op.is_commutative() {
                    return Refined::One(CStmt::CompoundAssign {
                        dst,
                        op: *op,
                        value: (**lhs).clone(),
                    });
                }
            }
            Refined::One(CStmt::Assign { dst, value })
        }

        CStmt::If {
            mut cond,
            mut then_body,
            mut else_body,
        } => {
            then_body = refine_stmts(then_body, func);
            else_body = refine_stmts(else_body, func);

            // Drop empty `if (pure_cond) {}`
            if then_body.is_empty() && else_body.is_empty() && !cond.has_side_effects() {
                return Refined::None;
            }
            // Flip `if (cond) {} else { B }` -> `if (!cond) { B }`
            if then_body.is_empty() && !else_body.is_empty() {
                return Refined::One(CStmt::If {
                    cond: cond.negate_cond(),
                    then_body: else_body,
                    else_body: vec![],
                });
            }

            // Flip `if (a != b) { ... } else { ... }` -> `if (a == b) { ... } else { ... }`!
            // Also flip when `else_body` is a short base-case/return while `then_body` is larger or nested `if`.
            if !else_body.is_empty() {
                let is_ne = matches!(cond, Expr::Compare { op: CmpOp::Ne, .. });
                let prefer_else_first = !matches!(else_body[0], CStmt::If { .. })
                    && (is_ne
                        || (then_body.len() == 1 && matches!(then_body[0], CStmt::If { .. }))
                        || (else_body.len() == 1
                            && matches!(else_body[0], CStmt::Return(_))
                            && then_body.len() > 1));
                if prefer_else_first {
                    cond = cond.negate_cond();
                    std::mem::swap(&mut then_body, &mut else_body);
                }
            }

            // Classic GCC/Clang loop inversion: `if (cond) { do { body } while (cond); }` -> `while (cond) { body }`!
            if else_body.is_empty() && then_body.len() == 1
                && let CStmt::DoWhile {
                    body,
                    cond: dw_cond,
                } = &then_body[0]
                    && *dw_cond == cond {
                        return Refined::One(CStmt::While {
                            cond,
                            body: body.clone(),
                        });
                    }

            // Flatten `else` after early return / break / continue to avoid staircase indentation!
            if !else_body.is_empty() && body_always_exits(&then_body) {
                let is_else_if_chain = else_body.len() == 1
                    && matches!(&else_body[0], CStmt::If { else_body: eb, .. } if !eb.is_empty());
                if !is_else_if_chain {
                    let mut out = Vec::with_capacity(1 + else_body.len());
                    out.push(CStmt::If {
                        cond,
                        then_body,
                        else_body: vec![],
                    });
                    out.extend(else_body);
                    return Refined::Many(out);
                }
            }

            Refined::One(CStmt::If {
                cond,
                then_body,
                else_body,
            })
        }

        CStmt::While { cond, body } => {
            let mut body = refine_stmts(body, func);
            // Strip redundant trailing `continue;` at the very end of loop body.
            while matches!(body.last(), Some(CStmt::Continue)) {
                body.pop();
            }

            // Simplify `while (1)` when top or bottom has a simple break guard!
            if matches!(cond, Expr::IntLit { value: 1, .. }) {
                if let Some(CStmt::If {
                    cond: exit_c,
                    then_body,
                    else_body,
                }) = body.first()
                    && else_body.is_empty()
                        && then_body.len() == 1
                        && matches!(then_body[0], CStmt::Break)
                    {
                        let new_cond = exit_c.negate_cond();
                        let rest = body.into_iter().skip(1).collect();
                        return Refined::One(CStmt::While {
                            cond: new_cond,
                            body: rest,
                        });
                    }
                if let Some(CStmt::If {
                    cond: exit_c,
                    then_body,
                    else_body,
                }) = body.last()
                    && else_body.is_empty()
                        && then_body.len() == 1
                        && matches!(then_body[0], CStmt::Break)
                    {
                        let new_cond = exit_c.negate_cond();
                        body.pop();
                        return Refined::One(CStmt::DoWhile {
                            body,
                            cond: new_cond,
                        });
                    }
            }

            Refined::One(CStmt::While { cond, body })
        }

        CStmt::DoWhile { body, cond } => {
            let mut body = refine_stmts(body, func);
            while matches!(body.last(), Some(CStmt::Continue)) {
                body.pop();
            }
            Refined::One(CStmt::DoWhile { body, cond })
        }

        CStmt::For {
            init,
            cond,
            step,
            body,
        } => {
            let mut body = refine_stmts(body, func);
            while matches!(body.last(), Some(CStmt::Continue)) {
                body.pop();
            }
            Refined::One(CStmt::For {
                init,
                cond,
                step,
                body,
            })
        }

        CStmt::Switch {
            expr,
            cases,
            default,
        } => {
            let cases = cases
                .into_iter()
                .map(|(vals, b)| (vals, refine_stmts(b, func)))
                .collect();
            let default = default.map(|b| refine_stmts(b, func));
            Refined::One(CStmt::Switch {
                expr,
                cases,
                default,
            })
        }

        other => Refined::One(other),
    }
}

/// Synthesizes `for (init; cond; step)` from:
/// - `i = init; while (cond_using_i) { body...; step_i; }`
/// - `if (bound_guard) { i = 0; do { body...; i++; } while (i < bound); }`
fn synthesize_for_loops(stmts: Vec<CStmt>) -> Vec<CStmt> {
    let mut out: Vec<CStmt> = Vec::with_capacity(stmts.len());
    let mut q: VecDeque<CStmt> = stmts.into();
    while let Some(first) = q.pop_front() {
        // Pattern 1: `init` immediately followed by `while (cond) { ...; step; }`
        let p1_match = matches!(
            (assigned_var(&first), q.front()),
            (Some(init_var), Some(CStmt::While { cond, body }))
                if cond.references_var(init_var)
                    && body.last().is_some_and(|last| {
                        step_var(last) == Some(init_var)
                            && !contains_continue(&body[..body.len() - 1])
                    })
        );
        if p1_match {
            if let Some(CStmt::While { cond, mut body }) = q.pop_front()
                && let Some(step_stmt) = body.pop()
            {
                out.push(CStmt::For {
                    init: Some(Box::new(first)),
                    cond,
                    step: Some(Box::new(step_stmt)),
                    body,
                });
            }
            continue;
        }

        // Pattern 2: `while (cond) { body...; step; }` where `init` appeared 1-2 statements earlier
        // (e.g., `sum = 0; i = 0; while (i < n)` — handled by Pattern 1, OR `i = 0; sum = 0; while (i < n)`!)
        let p2_pos = if let CStmt::While { cond, body } = &first
            && let Some(last) = body.last()
            && let Some(sv) = step_var(last)
            && cond.references_var(sv)
            && !contains_continue(&body[..body.len() - 1])
        {
            find_recent_init(&out, sv)
        } else {
            None
        };
        if let Some(pos) = p2_pos {
            if let CStmt::While { cond, mut body } = first
                && let Some(step_stmt) = body.pop()
            {
                let init_stmt = out.remove(pos);
                out.push(CStmt::For {
                    init: Some(Box::new(init_stmt)),
                    cond,
                    step: Some(Box::new(step_stmt)),
                    body,
                });
            }
            continue;
        }

        // Pattern 3: GCC/Clang `-O1`/`-O2` guarded loop:
        // `if (n > 0) { sum = 0; i = 0; do { ...; i++; } while (i < n); }` or
        // `if (n > 0) { i = 0; do { ...; i++; } while (i < n); }`
        let p3_match = matches!(
            &first,
            CStmt::If {
                cond: guard_c,
                then_body,
                else_body,
            } if else_body.is_empty()
                && then_body.len() == 2
                && matches!(
                    (&then_body[0], &then_body[1]),
                    (
                        CStmt::Assign {
                            dst: init_v,
                            value: Expr::IntLit { value: 0, .. },
                        },
                        CStmt::DoWhile {
                            body: dw_body,
                            cond: dw_cond,
                        },
                    ) if guard_matches_zero_started_loop(guard_c, dw_cond, *init_v)
                        && dw_body.last().is_some_and(|last| {
                            step_var(last) == Some(*init_v)
                                && !contains_continue(&dw_body[..dw_body.len() - 1])
                        })
                )
        );
        if p3_match {
            if let CStmt::If { mut then_body, .. } = first {
                let mut it = then_body.drain(..);
                if let (Some(init_stmt), Some(CStmt::DoWhile { mut body, cond })) =
                    (it.next(), it.next())
                    && let Some(step_stmt) = body.pop()
                {
                    out.push(CStmt::For {
                        init: Some(Box::new(init_stmt)),
                        cond,
                        step: Some(Box::new(step_stmt)),
                        body,
                    });
                }
            }
            continue;
        }

        out.push(first);
    }
    out
}

/// Recognizes GCC/Clang `-O1`/`-O2` loop-peeled early return:
/// ```c
/// if (n <= 0) { return 0; }
/// sum = 0;
/// i = 0;
/// do { sum += arr[i]; i++; } while (i < n);
/// return sum;
/// ```
/// and collapses it directly into:
/// ```c
/// sum = 0;
/// for (i = 0; i < n; i++) { sum += arr[i]; }
/// return sum;
/// ```
fn collapse_guarded_early_return_loops(stmts: Vec<CStmt>) -> Vec<CStmt> {
    if stmts.len() < 4 {
        return stmts;
    }
    // Pattern A: `if (n <= 0) return C;` followed by `acc = C; i = 0; do { body; i++; } while (i < n); return acc;`
    for k in 0..stmts.len() {
        let CStmt::If {
            cond: guard_cond,
            then_body,
            else_body,
        } = &stmts[k]
        else {
            continue;
        };
        if !else_body.is_empty() || then_body.len() != 1 {
            continue;
        }
        let CStmt::Return(Some(early_ret_val)) = &then_body[0] else {
            continue;
        };

        // Pattern A0 (GCC -O2 while-loop inversion, e.g. `list_sum`):
        // `if (head == NULL) return sum; do { body } while (head != NULL); return sum;`
        // -> `while (head != NULL) { body } return sum;`!
        if k + 2 < stmts.len()
            && let (
                CStmt::DoWhile {
                    body: dw_body,
                    cond: dw_cond,
                },
                CStmt::Return(Some(final_ret)),
            ) = (&stmts[k + 1], &stmts[k + 2])
                && early_ret_val == final_ret && guard_cond.negate_cond() == *dw_cond {
                    let mut result = Vec::new();
                    result.extend_from_slice(&stmts[..k]);
                    result.push(CStmt::While {
                        cond: dw_cond.clone(),
                        body: dw_body.clone(),
                    });
                    result.extend_from_slice(&stmts[k + 2..]);
                    return result;
                }
        // Find the `DoWhile` within next 1..=3 statements.
        let mut dw_idx = None;
        for (j, st) in stmts
            .iter()
            .enumerate()
            .take((k + 4).min(stmts.len()))
            .skip(k + 1)
        {
            if matches!(st, CStmt::DoWhile { .. }) {
                dw_idx = Some(j);
                break;
            }
            if !matches!(st, CStmt::Assign { .. }) {
                break;
            }
        }
        let Some(j) = dw_idx else { continue };
        let CStmt::DoWhile {
            body: dw_body,
            cond: dw_cond,
        } = &stmts[j]
        else {
            continue;
        };
        // Check that `stmts[j + 1]` is `return acc;` and one of `stmts[k+1..j]` initializes `acc = early_ret_val`!
        let Some(CStmt::Return(Some(Expr::Var { id: ret_var, .. }))) = stmts.get(j + 1) else {
            continue;
        };
        let mut acc_init_matches = false;
        let mut zero_init_idx: Option<(usize, VarId)> = None;
        for (m, st) in stmts.iter().enumerate().take(j).skip(k + 1) {
            if let CStmt::Assign { dst, value } = st {
                if dst == ret_var && value == early_ret_val {
                    acc_init_matches = true;
                }
                if matches!(value, Expr::IntLit { value: 0, .. })
                    && guard_matches_zero_started_loop(&guard_cond.negate_cond(), dw_cond, *dst)
                {
                    zero_init_idx = Some((m, *dst));
                }
            }
        }
        if !acc_init_matches {
            continue;
        }
        let Some((init_pos, idx_var)) = zero_init_idx else {
            continue;
        };
        let Some(last) = dw_body.last() else {
            continue;
        };
        if step_var(last) != Some(idx_var) || contains_continue(&dw_body[..dw_body.len() - 1]) {
            continue;
        }

        // Collapse! Drop the early-return guard, keep other inits, emit clean `for` loop!
        let mut result = Vec::new();
        result.extend_from_slice(&stmts[..k]);
        for (m, st) in stmts.iter().enumerate().take(j).skip(k + 1) {
            if m != init_pos {
                result.push(st.clone());
            }
        }
        result.push(CStmt::For {
            init: Some(Box::new(stmts[init_pos].clone())),
            cond: dw_cond.clone(),
            step: Some(Box::new(last.clone())),
            body: dw_body[..dw_body.len() - 1].to_vec(),
        });
        result.extend_from_slice(&stmts[j + 1..]);
        return result;
    }
    stmts
}

/// Checks if `guard` (e.g. `n > 0`) implies `0 < n` (matching `dw_cond` like `i < n` or `i != n`).
fn guard_matches_zero_started_loop(guard: &Expr, dw_cond: &Expr, idx_var: VarId) -> bool {
    let Expr::Compare {
        op: dw_op,
        lhs: dw_l,
        rhs: dw_r,
    } = dw_cond
    else {
        return false;
    };
    if !matches!(dw_l.as_ref(), Expr::Var { id, .. } if *id == idx_var) {
        return false;
    }
    if !matches!(dw_op, CmpOp::SLt | CmpOp::ULt | CmpOp::Ne) {
        return false;
    }
    let bound = dw_r.as_ref();
    if let Expr::Compare { op: gop, lhs, rhs } = guard
        && lhs.as_ref() == bound && matches!(rhs.as_ref(), Expr::IntLit { value: 0, .. }) {
            return matches!(gop, CmpOp::SGt | CmpOp::UGt | CmpOp::Ne);
        }
    false
}

/// Converts chains of `if (x == c1) ... else if (x == c2) ... else if (x == c3) ...` into `switch (x)`.
fn try_convert_if_chain_to_switch(stmt: CStmt) -> CStmt {
    // Fast read-only check before taking ownership so non-switchable `if` subtrees are never cloned.
    let mut target_expr: Option<Expr> = None;
    let mut case_count = 0usize;
    let mut probe = Some(&stmt);
    while let Some(node) = probe.take() {
        let CStmt::If {
            cond, else_body, ..
        } = node
        else {
            return stmt;
        };
        let Some((e, _)) = extract_equality_cases(cond) else {
            return stmt;
        };
        match &target_expr {
            None => target_expr = Some(e),
            Some(prev) if *prev != e => return stmt,
            _ => {}
        }
        case_count += 1;
        if else_body.len() == 1 && matches!(else_body[0], CStmt::If { .. }) {
            probe = Some(&else_body[0]);
        }
    }

    let Some(expr) = target_expr else {
        return stmt;
    };
    if case_count < 3 {
        return stmt;
    }

    // Confirmed switchable chain: move bodies directly without cloning.
    let mut cases: Vec<(Vec<i64>, Vec<CStmt>)> = Vec::with_capacity(case_count);
    let mut default: Option<Vec<CStmt>> = None;
    let mut cur = Some(stmt);
    while let Some(CStmt::If {
        cond,
        then_body,
        else_body,
    }) = cur.take()
    {
        if let Some((_, vals)) = extract_equality_cases(&cond) {
            cases.push((vals, then_body));
        }
        if else_body.len() == 1 && matches!(else_body[0], CStmt::If { .. }) {
            cur = else_body.into_iter().next();
        } else if !else_body.is_empty() {
            default = Some(else_body);
        }
    }

    CStmt::Switch {
        expr,
        cases,
        default,
    }
}

fn extract_equality_cases(cond: &Expr) -> Option<(Expr, Vec<i64>)> {
    match cond {
        Expr::Compare {
            op: CmpOp::Eq,
            lhs,
            rhs,
        } => {
            if let Expr::IntLit { value, .. } = rhs.as_ref()
                && !lhs.has_side_effects() {
                    return Some(((**lhs).clone(), vec![*value]));
                }
            None
        }
        Expr::Binary {
            op: BinOp::LogOr,
            lhs,
            rhs,
            ..
        } => {
            let (e1, mut v1) = extract_equality_cases(lhs)?;
            let (e2, v2) = extract_equality_cases(rhs)?;
            if e1 == e2 {
                v1.extend(v2);
                Some((e1, v1))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn assigned_var(st: &CStmt) -> Option<VarId> {
    match st {
        CStmt::Assign { dst, .. } => Some(*dst),
        _ => None,
    }
}

fn step_var(st: &CStmt) -> Option<VarId> {
    match st {
        CStmt::IncDec { dst, .. } | CStmt::CompoundAssign { dst, .. } => Some(*dst),
        CStmt::Assign { dst, value } if value.references_var(*dst) => Some(*dst),
        _ => None,
    }
}

fn find_recent_init(out: &[CStmt], var: VarId) -> Option<usize> {
    let start = out.len().saturating_sub(3);
    for idx in (start..out.len()).rev() {
        if let CStmt::Assign { dst, value } = &out[idx]
            && *dst == var && !value.has_side_effects() {
                // Ensure statements between `idx+1..out.len()` don't reference or overwrite `var` or read/clobber `value`!
                let mut init_deps = Vec::new();
                value.collect_vars(&mut init_deps);
                let safe = out[idx + 1..].iter().all(|between| {
                    match between {
                        CStmt::Assign { dst: d, value: v } => {
                            *d != var
                                && !v.references_var(var)
                                && !init_deps.contains(d)
                                && !(value.reads_memory() && v.has_side_effects())
                        }
                        _ => false,
                    }
                });
                if safe {
                    return Some(idx);
                }
            }
    }
    None
}

fn contains_continue(stmts: &[CStmt]) -> bool {
    for s in stmts {
        match s {
            CStmt::Continue => return true,
            CStmt::If {
                then_body,
                else_body,
                ..
            }
                if (contains_continue(then_body) || contains_continue(else_body)) => {
                    return true;
                }
            _ => {}
        }
    }
    false
}

/// Collapses `v = expr; return v;` at the end of a statement list into `return expr;`.
fn collapse_assign_return(mut stmts: Vec<CStmt>) -> Vec<CStmt> {
    if stmts.len() >= 2 {
        let len = stmts.len();
        if let (
            CStmt::Assign { dst, value },
            CStmt::Return(Some(Expr::Var { id, .. })),
        ) = (&stmts[len - 2], &stmts[len - 1])
            && dst == id {
                let ret_expr = value.clone();
                stmts.pop();
                stmts.pop();
                stmts.push(CStmt::Return(Some(ret_expr)));
            }
    }
    stmts
}

/// Sinks a trailing `return v;` into every branch of a preceding `if/else` or `switch`
/// when every branch ends by assigning to `v` (or already returns).
fn sink_trailing_return(mut stmts: Vec<CStmt>) -> Vec<CStmt> {
    if stmts.len() < 2 {
        return stmts;
    }
    let len = stmts.len();
    let CStmt::Return(Some(Expr::Var { id: ret_var, .. })) = stmts[len - 1] else {
        return stmts;
    };

    let can_sink = match &stmts[len - 2] {
        CStmt::If {
            then_body,
            else_body,
            ..
        } if !else_body.is_empty() => {
            branch_assigns_or_exits(then_body, ret_var)
                && branch_assigns_or_exits(else_body, ret_var)
        }
        CStmt::Switch {
            cases,
            default: Some(def),
            ..
        } => {
            cases.iter().all(|(_, b)| branch_assigns_or_exits(b, ret_var))
                && branch_assigns_or_exits(def, ret_var)
        }
        _ => false,
    };

    if can_sink {
        stmts.pop(); // remove trailing `return ret_var;`
        if let Some(last) = stmts.last_mut() {
            rewrite_branch_to_return(last, ret_var);
        }
    }
    stmts
}

fn branch_assigns_or_exits(body: &[CStmt], ret_var: VarId) -> bool {
    match body.last() {
        Some(CStmt::Return(_)) => true,
        Some(CStmt::Assign { dst, .. }) if *dst == ret_var => true,
        Some(CStmt::If {
            then_body,
            else_body,
            ..
        }) if !else_body.is_empty() => {
            branch_assigns_or_exits(then_body, ret_var)
                && branch_assigns_or_exits(else_body, ret_var)
        }
        Some(CStmt::Switch {
            cases,
            default: Some(def),
            ..
        }) => {
            cases.iter().all(|(_, b)| branch_assigns_or_exits(b, ret_var))
                && branch_assigns_or_exits(def, ret_var)
        }
        _ => false,
    }
}

fn rewrite_branch_to_return(stmt: &mut CStmt, ret_var: VarId) {
    match stmt {
        CStmt::If {
            then_body,
            else_body,
            ..
        } => {
            rewrite_body_tail_to_return(then_body, ret_var);
            rewrite_body_tail_to_return(else_body, ret_var);
        }
        CStmt::Switch { cases, default, .. } => {
            for (_, b) in cases {
                rewrite_body_tail_to_return(b, ret_var);
            }
            if let Some(d) = default {
                rewrite_body_tail_to_return(d, ret_var);
            }
        }
        _ => {}
    }
}

fn rewrite_body_tail_to_return(body: &mut Vec<CStmt>, ret_var: VarId) {
    match body.last_mut() {
        Some(CStmt::Assign { dst, value }) if *dst == ret_var => {
            let expr = value.clone();
            body.pop();
            body.push(CStmt::Return(Some(expr)));
        }
        Some(s @ (CStmt::If { .. } | CStmt::Switch { .. })) => {
            rewrite_branch_to_return(s, ret_var);
        }
        _ => {}
    }
}

