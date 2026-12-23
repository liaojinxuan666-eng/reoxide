pub mod dom;

use crate::arch::{disassemble_range, DecodedInsn, FlowKind};
use crate::error::{Error, Result};
use crate::ir::abi::abi_for;
use crate::ir::{CallTarget, Expr, IrBlock, IrFunction, IrStmt, Terminator, VarId};
use crate::loader::BinaryImage;
use std::collections::{BTreeMap, BTreeSet};

/// Builds a raw lifted `IrFunction` (with Basic Blocks and Terminators) from a function span.
pub fn build_ir_function(
    image: &BinaryImage,
    name: &str,
    start_addr: u64,
    size: u64,
) -> Result<IrFunction> {
    let insns = disassemble_range(image, start_addr, size)?;
    build_ir_from_insns(image, name, start_addr, size, &insns)
}

pub fn build_ir_from_insns(
    image: &BinaryImage,
    name: &str,
    start_addr: u64,
    size: u64,
    insns: &[DecodedInsn],
) -> Result<IrFunction> {
    if insns.is_empty() {
        return Err(Error::AnalysisError(format!(
            "no instructions decoded for function `{name}` at {start_addr:#x}"
        )));
    }
    let end_addr = start_addr + size;
    let abi = abi_for(image.arch, image.is_windows_abi);

    // Collect valid instruction start addresses.
    let valid_addrs: BTreeSet<u64> = insns.iter().map(|i| i.addr).collect();

    // Trim trailing compiler alignment padding (nop / int3 / zero bytes) after final terminator.
    let mut active_len = insns.len();
    while active_len > 1 {
        let last = &insns[active_len - 1];
        let is_pad = last.is_nop
            || last.mnemonic == "int3"
            || (last.mnemonic == "db" && last.bytes == [0])
            || (last.mnemonic == "add" && last.bytes == [0, 0]);
        if is_pad {
            active_len -= 1;
        } else {
            break;
        }
    }
    let insns = &insns[..active_len];

    // Identify basic block leaders.
    let mut leaders: BTreeSet<u64> = BTreeSet::new();
    leaders.insert(insns[0].addr);
    for (idx, insn) in insns.iter().enumerate() {
        match &insn.flow {
            FlowKind::Jump(target) => {
                if *target >= start_addr && *target < end_addr && valid_addrs.contains(target) {
                    leaders.insert(*target);
                }
                if idx + 1 < insns.len() {
                    leaders.insert(insns[idx + 1].addr);
                }
            }
            FlowKind::CondBranch { target, .. } => {
                if *target >= start_addr && *target < end_addr && valid_addrs.contains(target) {
                    leaders.insert(*target);
                }
                if idx + 1 < insns.len() {
                    leaders.insert(insns[idx + 1].addr);
                }
            }
            FlowKind::Return | FlowKind::IndirectJump(_) | FlowKind::Trap => {
                if idx + 1 < insns.len() {
                    leaders.insert(insns[idx + 1].addr);
                }
            }
            FlowKind::Fallthrough | FlowKind::Call => {}
        }
    }

    let mut func = IrFunction::new(
        name.to_string(),
        start_addr,
        end_addr,
        image.arch,
        image.is_windows_abi,
        insns[0].addr,
    );

    let mut cur_addr = insns[0].addr;
    let mut cur_stmts: Vec<IrStmt> = Vec::new();

    for (idx, insn) in insns.iter().enumerate() {
        if idx > 0 && leaders.contains(&insn.addr) && cur_addr != insn.addr {
            // Previous block fell through to this leader.
            if !func.blocks.contains_key(&cur_addr) {
                func.blocks.insert(
                    cur_addr,
                    IrBlock {
                        addr: cur_addr,
                        stmts: std::mem::take(&mut cur_stmts),
                        term: Terminator::Jump(insn.addr),
                    },
                );
            }
            cur_addr = insn.addr;
        }

        if !insn.is_nop {
            cur_stmts.extend(insn.ir.iter().cloned());
        }

        let next_insn_addr = insns.get(idx + 1).map(|n| n.addr);
        match &insn.flow {
            FlowKind::Jump(target) => {
                if *target >= start_addr && *target < end_addr && valid_addrs.contains(target) {
                    func.blocks.insert(
                        cur_addr,
                        IrBlock {
                            addr: cur_addr,
                            stmts: std::mem::take(&mut cur_stmts),
                            term: Terminator::Jump(*target),
                        },
                    );
                } else {
                    // External jump -> treat as tail call!
                    let sym_name = image.symbol_at(*target).map(|s| s.name.clone());
                    cur_stmts.push(IrStmt::CallStmt {
                        target: CallTarget::Direct {
                            addr: *target,
                            name: sym_name,
                        },
                        args: vec![],
                        ret_dst: Some((VarId::Reg(abi.ret_reg), 64)),
                    });
                    func.blocks.insert(
                        cur_addr,
                        IrBlock {
                            addr: cur_addr,
                            stmts: std::mem::take(&mut cur_stmts),
                            term: Terminator::Return(Some(Expr::var(
                                VarId::Reg(abi.ret_reg),
                                64,
                            ))),
                        },
                    );
                }
                if let Some(na) = next_insn_addr {
                    cur_addr = na;
                }
            }
            FlowKind::CondBranch { target, cond } => {
                let fall = next_insn_addr.unwrap_or(insn.next_addr());
                if *target >= start_addr && *target < end_addr && valid_addrs.contains(target) {
                    func.blocks.insert(
                        cur_addr,
                        IrBlock {
                            addr: cur_addr,
                            stmts: std::mem::take(&mut cur_stmts),
                            term: Terminator::Branch {
                                cond: cond.clone(),
                                true_target: *target,
                                false_target: fall,
                            },
                        },
                    );
                } else {
                    func.blocks.insert(
                        cur_addr,
                        IrBlock {
                            addr: cur_addr,
                            stmts: std::mem::take(&mut cur_stmts),
                            term: Terminator::Jump(fall),
                        },
                    );
                }
                if let Some(na) = next_insn_addr {
                    cur_addr = na;
                }
            }
            FlowKind::Return => {
                func.blocks.insert(
                    cur_addr,
                    IrBlock {
                        addr: cur_addr,
                        stmts: std::mem::take(&mut cur_stmts),
                        term: Terminator::Return(Some(Expr::var(VarId::Reg(abi.ret_reg), 64))),
                    },
                );
                if let Some(na) = next_insn_addr {
                    cur_addr = na;
                }
            }
            FlowKind::IndirectJump(expr) => {
                func.blocks.insert(
                    cur_addr,
                    IrBlock {
                        addr: cur_addr,
                        stmts: std::mem::take(&mut cur_stmts),
                        term: Terminator::IndirectJump(expr.clone()),
                    },
                );
                if let Some(na) = next_insn_addr {
                    cur_addr = na;
                }
            }
            FlowKind::Trap => {
                func.blocks.insert(
                    cur_addr,
                    IrBlock {
                        addr: cur_addr,
                        stmts: std::mem::take(&mut cur_stmts),
                        term: Terminator::Unreachable,
                    },
                );
                if let Some(na) = next_insn_addr {
                    cur_addr = na;
                }
            }
            FlowKind::Fallthrough | FlowKind::Call => {
                if idx + 1 == insns.len() {
                    func.blocks.insert(
                        cur_addr,
                        IrBlock {
                            addr: cur_addr,
                            stmts: std::mem::take(&mut cur_stmts),
                            term: Terminator::Return(None),
                        },
                    );
                }
            }
        }
    }

    // Prune unreachable dead blocks unless an IndirectJump needs jump-table switch recovery first.
    let has_indirect_jump = func
        .blocks
        .values()
        .any(|b| matches!(b.term, Terminator::IndirectJump(_)));
    if !has_indirect_jump {
        prune_unreachable(&mut func);
    }

    Ok(func)
}

pub fn prune_unreachable(func: &mut IrFunction) {
    let mut visited = BTreeSet::new();
    let mut stack = vec![func.entry];
    while let Some(b) = stack.pop() {
        if !visited.insert(b) {
            continue;
        }
        if let Some(blk) = func.blocks.get(&b) {
            for s in blk.term.successors() {
                if func.blocks.contains_key(&s) {
                    stack.push(s);
                }
            }
        }
    }
    func.blocks.retain(|addr, _| visited.contains(addr));
}

/// Formats the CFG as a Graphviz DOT graph.
pub fn format_cfg_dot(func: &IrFunction) -> String {
    let mut out = String::new();
    out.push_str(&format!("digraph \"{}\" {{\n", func.name));
    out.push_str("  node [shape=box, fontname=\"monospace\"];\n");
    for (addr, blk) in &func.blocks {
        out.push_str(&format!(
            "  bb_{addr:x} [label=\"bb_{addr:x}\\n({} stmts)\"];\n",
            blk.stmts.len()
        ));
        match &blk.term {
            Terminator::Jump(t) => {
                out.push_str(&format!("  bb_{addr:x} -> bb_{t:x};\n"));
            }
            Terminator::Branch {
                true_target,
                false_target,
                ..
            } => {
                out.push_str(&format!(
                    "  bb_{addr:x} -> bb_{true_target:x} [label=\"T\", color=\"green\"];\n"
                ));
                out.push_str(&format!(
                    "  bb_{addr:x} -> bb_{false_target:x} [label=\"F\", color=\"red\"];\n"
                ));
            }
            Terminator::Switch { cases, default, .. } => {
                for (val, t) in cases {
                    out.push_str(&format!(
                        "  bb_{addr:x} -> bb_{t:x} [label=\"case {val}\"];\n"
                    ));
                }
                if let Some(d) = default {
                    out.push_str(&format!(
                        "  bb_{addr:x} -> bb_{d:x} [label=\"default\"];\n"
                    ));
                }
            }
            _ => {}
        }
    }
    out.push_str("}\n");
    out
}

/// Builds a predecessor map for every block in the function.
pub fn build_predecessors(func: &IrFunction) -> BTreeMap<u64, Vec<u64>> {
    let mut preds: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
    for &addr in func.blocks.keys() {
        preds.entry(addr).or_default();
    }
    for (&addr, blk) in &func.blocks {
        for s in blk.term.successors() {
            if let Some(v) = preds.get_mut(&s) {
                if !v.contains(&addr) {
                    v.push(addr);
                }
            }
        }
    }
    preds
}
