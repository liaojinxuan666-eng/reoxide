use crate::cfg::build_predecessors;
use crate::ir::{BinOp, CmpOp, Expr, IrBlock, IrFunction, IrStmt, Terminator, VarId};
use crate::loader::BinaryImage;

/// Recovers `switch` statements compiled to jump tables across x86-64, AArch64, and RISC-V 64:
/// - x86-64 / RV64 PIC 32-bit relative tables (`base + sext32(table[idx])`)
/// - AArch64 / arm64e compressed 8-bit & 16-bit shifted tables (`base + (zext(table[idx]) << 2)`)
/// - Absolute 64-bit pointer tables (`*(uint64_t *)(table + idx * 8)`)
pub fn recover_jump_table_switches(func: &mut IrFunction, image: &BinaryImage) -> bool {
    let preds = build_predecessors(func);
    let mut recovered_any = false;

    let candidate_blocks: Vec<u64> = func
        .blocks
        .iter()
        .filter_map(|(&addr, blk)| {
            if matches!(blk.term, Terminator::IndirectJump(_)) {
                Some(addr)
            } else {
                None
            }
        })
        .collect();

    for jtab_addr in candidate_blocks {
        let Some(jblk) = func.blocks.get(&jtab_addr) else {
            continue;
        };
        let Terminator::IndirectJump(ref jump_expr) = jblk.term else {
            continue;
        };

        // Fold intra-block sequential in-place updates (critical for RV64 `r10 = ...; ijmp r10`).
        let folded_jump = fold_jump_expr_backward(jump_expr, &jblk.stmts);
        let Some(jtab_info) = extract_jump_table_pattern(&folded_jump) else {
            continue;
        };

        // Find the range-check guard predecessor block (`if ((uint)(x - min) > max_idx) goto default`).
        let pred_list = preds.get(&jtab_addr).cloned().unwrap_or_default();
        let guard_info = pred_list.iter().find_map(|&paddr| {
            let pblk = func.blocks.get(&paddr)?;
            let Terminator::Branch {
                cond,
                true_target,
                false_target,
            } = &pblk.term
            else {
                return None;
            };
            let (check_cond, default_target) = if *false_target == jtab_addr {
                (cond.clone(), *true_target)
            } else if *true_target == jtab_addr {
                (cond.negate_cond(), *false_target)
            } else {
                return None;
            };
            extract_range_guard(&check_cond, &jtab_info.index_expr, pblk)
                .map(|(switch_expr, min_val, count)| (paddr, switch_expr, min_val, count, default_target))
        });

        let Some((guard_addr, switch_expr, min_val, count, default_target)) = guard_info else {
            continue;
        };

        // Read jump-table entries from `.rodata` in BinaryImage!
        if count == 0 || count > 512 {
            continue;
        }
        let mut cases: Vec<(i64, u64)> = Vec::new();
        let mut valid_count = 0usize;

        for k in 0..count {
            let entry_va = jtab_info
                .table_va
                .wrapping_add((k as u64) * (jtab_info.elem_bytes as u64));
            let target_va = match jtab_info.elem_bytes {
                1 => {
                    let Some(b) = image.read_bytes(entry_va, 1) else {
                        break;
                    };
                    let off = if jtab_info.signed_entry {
                        (b[0] as i8 as i64) << jtab_info.entry_shift
                    } else {
                        (b[0] as u64 as i64) << jtab_info.entry_shift
                    };
                    (jtab_info.base_va as i64).wrapping_add(off) as u64
                }
                2 => {
                    let Some(b) = image.read_bytes(entry_va, 2) else {
                        break;
                    };
                    let raw = u16::from_le_bytes([b[0], b[1]]);
                    let off = if jtab_info.signed_entry {
                        (raw as i16 as i64) << jtab_info.entry_shift
                    } else {
                        (raw as u64 as i64) << jtab_info.entry_shift
                    };
                    (jtab_info.base_va as i64).wrapping_add(off) as u64
                }
                4 => {
                    let Some(b) = image.read_bytes(entry_va, 4) else {
                        break;
                    };
                    let rel = (i32::from_le_bytes([b[0], b[1], b[2], b[3]]) as i64)
                        << jtab_info.entry_shift;
                    (jtab_info.base_va as i64).wrapping_add(rel) as u64
                }
                8 => {
                    let Some(abs_va) = image.read_u64(entry_va) else {
                        break;
                    };
                    abs_va
                }
                _ => break,
            };

            if target_va < func.addr || target_va >= func.func_end {
                break;
            }
            if !func.blocks.contains_key(&target_va) {
                break;
            }
            valid_count += 1;
            if target_va != default_target {
                cases.push((min_val + k as i64, target_va));
            }
        }

        if valid_count < 2 || cases.is_empty() {
            continue;
        }

        // Replace `guard_blk`'s range-check Branch directly with `Terminator::Switch`!
        if let Some(gblk) = func.blocks.get_mut(&guard_addr) {
            gblk.term = Terminator::Switch {
                expr: switch_expr,
                cases,
                default: Some(default_target),
            };
            recovered_any = true;
        }
    }

    recovered_any
}

fn fold_jump_expr_backward(jump_expr: &Expr, stmts: &[IrStmt]) -> Expr {
    let mut cur = jump_expr.clone();
    let mut steps = 0usize;
    for st in stmts.iter().rev() {
        if steps >= 12 {
            break;
        }
        if let IrStmt::Assign { dst, value, .. } = st {
            if cur.references_var(*dst) {
                cur = cur.substitute(*dst, value);
                steps += 1;
            }
        }
    }
    cur
}

struct JumpTablePattern {
    table_va: u64,
    base_va: u64,
    index_expr: Expr,
    elem_bytes: u8,
    entry_shift: u8,
    signed_entry: bool,
}

/// Matches:
/// 1. PIC relative 32-bit jump table (`x86-64`, `RV64`, `ARM64`):
///    - `base_va + (long)(*(int32_t *)(table_va + idx * 4))`
///    - `base_va + (sext32(load32(table_va + idx * 4)) << 2)`
/// 2. Compressed 8-bit / 16-bit shifted jump table (`ARM64` / `arm64e`):
///    - `base_va + (zext(load8(table_va + idx)) << 2)`
///    - `base_va + (zext(load16(table_va + idx * 2)) << 2)`
/// 3. Absolute 64-bit pointer table:
///    - `*(uint64_t *)(table_va + idx * 8)`
fn extract_jump_table_pattern(expr: &Expr) -> Option<JumpTablePattern> {
    // Pattern 1 & 2: Relative jump table `base_va + (load(table_va + scaled_idx) << shift)`
    if let Expr::Binary {
        op: BinOp::Add,
        lhs,
        rhs,
        ..
    } = expr
    {
        if let Some(p) = match_pic_add(lhs, rhs).or_else(|| match_pic_add(rhs, lhs)) {
            return Some(p);
        }
    }

    // Pattern 3: Absolute 64-bit table `load64(table_va + idx * 8)`
    if let Some((table_va, idx_expr, _)) = match_table_load(expr, 64) {
        return Some(JumpTablePattern {
            table_va,
            base_va: 0,
            index_expr: idx_expr,
            elem_bytes: 8,
            entry_shift: 0,
            signed_entry: false,
        });
    }

    None
}

fn match_pic_add(const_side: &Expr, load_side: &Expr) -> Option<JumpTablePattern> {
    let base_va = extract_const_addr(const_side)?;
    let (inner, entry_shift) = match strip_casts(load_side) {
        Expr::Binary {
            op: BinOp::Shl,
            lhs,
            rhs,
            ..
        } => {
            if let Expr::IntLit { value: sh, .. } = rhs.as_ref() {
                if *sh >= 0 && *sh <= 3 {
                    (strip_casts(lhs), *sh as u8)
                } else {
                    (strip_casts(load_side), 0)
                }
            } else {
                (strip_casts(load_side), 0)
            }
        }
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
            ..
        } => {
            if let Expr::IntLit { value: 4, .. } = rhs.as_ref() {
                (strip_casts(lhs), 2)
            } else if let Expr::IntLit { value: 4, .. } = lhs.as_ref() {
                (strip_casts(rhs), 2)
            } else {
                (strip_casts(load_side), 0)
            }
        }
        other => (other, 0),
    };

    for bits in [32u8, 8u8, 16u8] {
        if let Some((table_va, idx_expr, signed_entry)) = match_table_load(inner, bits) {
            return Some(JumpTablePattern {
                table_va,
                base_va,
                index_expr: idx_expr,
                elem_bytes: bits / 8,
                entry_shift,
                signed_entry,
            });
        }
    }
    None
}

fn match_table_load(expr: &Expr, expected_bits: u8) -> Option<(u64, Expr, bool)> {
    match expr {
        Expr::ArrayIndex {
            base,
            index,
            elem_bits,
            elem_signed,
        } if *elem_bits == expected_bits => {
            let table_va = extract_const_addr(base)?;
            Some((table_va, strip_casts(index).clone(), *elem_signed))
        }
        Expr::Load { addr, bits, signed } if *bits == expected_bits => {
            let elem_bytes = (expected_bits as i64) / 8;
            if let Expr::Binary {
                op: BinOp::Add,
                lhs,
                rhs,
                ..
            } = addr.as_ref()
            {
                if elem_bytes == 1 {
                    if let Some(tva) = extract_const_addr(lhs) {
                        return Some((tva, strip_casts(rhs).clone(), *signed));
                    }
                    if let Some(tva) = extract_const_addr(rhs) {
                        return Some((tva, strip_casts(lhs).clone(), *signed));
                    }
                } else {
                    if let (Some(tva), Some(idx)) = (
                        extract_const_addr(lhs),
                        extract_scaled(rhs, elem_bytes),
                    ) {
                        return Some((tva, idx, *signed));
                    }
                    if let (Some(tva), Some(idx)) = (
                        extract_const_addr(rhs),
                        extract_scaled(lhs, elem_bytes),
                    ) {
                        return Some((tva, idx, *signed));
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn extract_const_addr(e: &Expr) -> Option<u64> {
    match strip_casts(e) {
        Expr::IntLit { value, .. } if *value > 0 => Some(*value as u64),
        Expr::GlobalSym { addr, .. } if *addr > 0 => Some(*addr),
        _ => None,
    }
}

fn extract_scaled(e: &Expr, scale: i64) -> Option<Expr> {
    match strip_casts(e) {
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
            ..
        } => {
            if matches!(rhs.as_ref(), Expr::IntLit { value, .. } if *value == scale) {
                return Some(strip_casts(lhs).clone());
            }
            if matches!(lhs.as_ref(), Expr::IntLit { value, .. } if *value == scale) {
                return Some(strip_casts(rhs).clone());
            }
            None
        }
        Expr::Binary {
            op: BinOp::Shl,
            lhs,
            rhs,
            ..
        } if scale > 0 && (scale as u64).is_power_of_two() => {
            let sh = scale.trailing_zeros() as i64;
            if matches!(rhs.as_ref(), Expr::IntLit { value, .. } if *value == sh) {
                return Some(strip_casts(lhs).clone());
            }
            None
        }
        _ => None,
    }
}

fn strip_casts(mut e: &Expr) -> &Expr {
    while let Expr::Cast { expr, .. } = e {
        e = expr;
    }
    e
}

fn same_var_or_expr(a: &Expr, b: &Expr) -> bool {
    match (strip_casts(a), strip_casts(b)) {
        (Expr::Var { id: va, .. }, Expr::Var { id: vb, .. }) => va == vb,
        (x, y) => x == y,
    }
}

/// Extracts `(original_switch_expr, min_val, entry_count)` from a range guard condition that jumps to default:
/// - `idx > max_k` (unsigned `ja`/`b.hi`) or `max_k < idx` (RV64 `bltu`) -> `(idx, 0, max_k + 1)`
/// - `idx >= count` or `count <= idx` -> `(idx, 0, count)`
/// - `(x - min_val) > max_k` or `r8 = x - min_val; r8 > max_k` -> `(x, min_val, max_k + 1)`
fn extract_range_guard(cond: &Expr, jtab_idx: &Expr, guard_blk: &IrBlock) -> Option<(Expr, i64, usize)> {
    let Expr::Compare { op, lhs, rhs } = cond else {
        return None;
    };

    // Normalize both `lhs > bound` and flipped `bound < lhs` (emitted by RV64 `bltu`)!
    let (tested_expr, bound, count) = if let Expr::IntLit { value: b, .. } = rhs.as_ref() {
        if *b < 0 || *b > 512 {
            return None;
        }
        let c = match op {
            CmpOp::UGt | CmpOp::SGt => (*b as usize) + 1,
            CmpOp::UGe | CmpOp::SGe => *b as usize,
            _ => return None,
        };
        (strip_casts(lhs), *b, c)
    } else if let Expr::IntLit { value: b, .. } = lhs.as_ref() {
        if *b < 0 || *b > 512 {
            return None;
        }
        let c = match op {
            CmpOp::ULt | CmpOp::SLt => (*b as usize) + 1,
            CmpOp::ULe | CmpOp::SLe => *b as usize,
            _ => return None,
        };
        (strip_casts(rhs), *b, c)
    } else {
        return None;
    };
    let _ = bound;

    let clean_idx = strip_casts(jtab_idx);

    // Helper: split `(x - min_v)` or `(x + (-min_v))` into `(x, min_v)`.
    let split_offset = |e: &Expr| -> Option<(Expr, i64)> {
        match strip_casts(e) {
            Expr::Binary {
                op: BinOp::Sub,
                lhs: base,
                rhs: off,
                ..
            } => {
                if let Expr::IntLit { value: min_v, .. } = off.as_ref() {
                    return Some((strip_casts(base).clone(), *min_v));
                }
                None
            }
            Expr::Binary {
                op: BinOp::Add,
                lhs: base,
                rhs: off,
                ..
            } => {
                if let Expr::IntLit { value: neg_min, .. } = off.as_ref() {
                    return Some((strip_casts(base).clone(), -*neg_min));
                }
                None
            }
            _ => None,
        }
    };

    if let Some((base, min_v)) = split_offset(tested_expr) {
        if same_var_or_expr(clean_idx, tested_expr) || same_var_or_expr(clean_idx, &base) {
            return Some((base, min_v, count));
        }
    }

    // Direct match: `r8 > max_k` where `jtab_idx` is also `r8` (or `r8` was defined as `x - min_v` in `guard_blk`!).
    if same_var_or_expr(tested_expr, clean_idx) {
        if let Some((base, min_v)) = split_offset(clean_idx) {
            return Some((base, min_v, count));
        }
        if let Expr::Var { id: v, .. } = tested_expr {
            if let Some(def_rhs) = find_last_def_in_block(guard_blk, *v) {
                if let Some((base, min_v)) = split_offset(def_rhs) {
                    if matches!(base, Expr::Var { id, .. } if id == *v) {
                        // In-place subtract (`a0 = a0 - 1`): at terminator `a0` already holds `orig - min_v`,
                        // so `orig` is `a0 + min_v` (which simplifies back to `arg0` during dataflow!).
                        let restored = Expr::Binary {
                            op: BinOp::Add,
                            lhs: Box::new(tested_expr.clone()),
                            rhs: Box::new(Expr::int(min_v, tested_expr.bits())),
                            bits: tested_expr.bits(),
                        };
                        return Some((restored, min_v, count));
                    }
                    return Some((base, min_v, count));
                }
            }
        }
        return Some((tested_expr.clone(), 0, count));
    }

    None
}

fn find_last_def_in_block(blk: &IrBlock, var: VarId) -> Option<&Expr> {
    for st in blk.stmts.iter().rev() {
        if let IrStmt::Assign { dst, value, .. } = st {
            if *dst == var {
                return Some(value);
            }
        }
    }
    None
}

