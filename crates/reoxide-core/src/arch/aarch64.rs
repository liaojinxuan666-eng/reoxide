use crate::arch::{DecodedInsn, FlowKind};
use crate::error::Result;
use crate::ir::abi::{ARM64_LR, ARM64_SP, ARM64_V0};
use crate::ir::{BinOp, CallTarget, CType, CmpOp, CondCode, Expr, FlagKind, IrStmt, UnOp, VarId};
use crate::loader::BinaryImage;

fn reg_name(r: u16, is64: bool, sp_allowed: bool) -> String {
    if r == 31 {
        if sp_allowed {
            return if is64 { "sp".into() } else { "wsp".into() };
        } else {
            return if is64 { "xzr".into() } else { "wzr".into() };
        }
    }
    if is64 {
        format!("x{r}")
    } else {
        format!("w{r}")
    }
}

fn fp_reg_name(r: u16, bits: u8) -> String {
    if bits <= 32 {
        format!("s{r}")
    } else {
        format!("d{r}")
    }
}

fn read_fp_reg(r: u16, bits: u8) -> Expr {
    Expr::var(VarId::Reg(ARM64_V0 + r), bits)
}

fn write_fp_reg(r: u16, bits: u8, value: Expr) -> IrStmt {
    IrStmt::Assign {
        dst: VarId::Reg(ARM64_V0 + r),
        bits,
        value,
    }
}

/// Decodes ARMv8 8-bit floating-point immediate (`VFPExpandImm`) into `f64`.
fn decode_vfp_imm8(imm8: u32) -> f64 {
    let sign = if ((imm8 >> 7) & 1) != 0 { -1.0 } else { 1.0 };
    let b6 = (imm8 >> 6) & 1;
    let exp_bits = (((b6 ^ 1) << 2) | ((imm8 >> 4) & 3)) as i32;
    let exp = exp_bits - 3;
    let frac = (imm8 & 0xF) as f64;
    sign * (1.0 + frac / 16.0) * 2.0f64.powi(exp)
}

fn read_reg(r: u16, bits: u8, sp_allowed: bool) -> Expr {
    if r == 31 && !sp_allowed {
        Expr::int(0, bits)
    } else {
        Expr::var(VarId::Reg(r), bits)
    }
}

fn write_reg_opt(r: u16, bits: u8, sp_allowed: bool, value: Expr) -> Option<IrStmt> {
    if r == 31 && !sp_allowed {
        None
    } else {
        Some(IrStmt::Assign {
            dst: VarId::Reg(r),
            bits,
            value,
        })
    }
}

fn sign_extend(val: u64, bits: u32) -> i64 {
    let shift = 64 - bits;
    ((val << shift) as i64) >> shift
}

fn cond_info(cond: u32) -> (&'static str, CondCode) {
    match cond & 0xF {
        0x0 => ("eq", CondCode::Eq),
        0x1 => ("ne", CondCode::Ne),
        0x2 => ("hs", CondCode::UGe),
        0x3 => ("lo", CondCode::ULt),
        0x4 => ("mi", CondCode::Neg),
        0x5 => ("pl", CondCode::NotNeg),
        0x6 => ("vs", CondCode::Ne),
        0x7 => ("vc", CondCode::Eq),
        0x8 => ("hi", CondCode::UGt),
        0x9 => ("ls", CondCode::ULe),
        0xA => ("ge", CondCode::SGe),
        0xB => ("lt", CondCode::SLt),
        0xC => ("gt", CondCode::SGt),
        0xD => ("le", CondCode::SLe),
        _ => ("al", CondCode::Eq),
    }
}

fn decode_bitmask_imm(sf: bool, n: u32, imms: u32, immr: u32) -> Option<u64> {
    let len = if n != 0 {
        6
    } else {
        let inv = (!imms) & 0x3F;
        if inv == 0 {
            return None;
        }
        5 - inv.leading_zeros().saturating_sub(26)
    };
    if len < 1 || (!sf && len == 6) {
        return None;
    }
    let levels = (1u32 << len) - 1;
    let s = imms & levels;
    let r = immr & levels;
    let esize = 1u32 << len;
    if s == levels {
        return None;
    }
    let welem = if s + 1 >= 64 {
        u64::MAX
    } else {
        (1u64 << (s + 1)) - 1
    };
    let elem_mask = if esize >= 64 {
        u64::MAX
    } else {
        (1u64 << esize) - 1
    };
    let rotated = if r == 0 {
        welem
    } else {
        ((welem >> r) | (welem << (esize - r))) & elem_mask
    };
    let mut result = 0u64;
    let reg_bits = if sf { 64 } else { 32 };
    let mut pos = 0;
    while pos < reg_bits {
        result |= rotated << pos;
        pos += esize;
    }
    Some(result)
}

pub fn disassemble(image: &BinaryImage, base_addr: u64, code: &[u8]) -> Result<Vec<DecodedInsn>> {
    let mut out = Vec::new();
    let mut off = 0usize;
    while off + 4 <= code.len() {
        let addr = base_addr + off as u64;
        let word = u32::from_le_bytes([code[off], code[off + 1], code[off + 2], code[off + 3]]);
        out.push(decode_one(image, addr, word, &code[off..off + 4]));
        off += 4;
    }
    Ok(out)
}

fn decode_one(image: &BinaryImage, addr: u64, w: u32, raw: &[u8]) -> DecodedInsn {
    let make = |mnemonic: &str,
                operands: String,
                flow: FlowKind,
                ir: Vec<IrStmt>,
                is_nop: bool| DecodedInsn {
        addr,
        bytes: raw.to_vec(),
        mnemonic: mnemonic.to_string(),
        operands,
        flow,
        ir,
        is_nop,
    };

    // NOP, BTI, and HINT-space PAC instructions (PACIASP, PACIBSP, AUTIASP, AUTIBSP, XPACLRI, etc.)
    if (w & 0xFFFF_F01F) == 0xD503_201F {
        let (mnem, ops) = match w {
            0xD503_201F => ("nop", ""),
            0xD503_20FF => ("xpaclri", ""),
            0xD503_211F => ("pacia1716", ""),
            0xD503_215F => ("pacib1716", ""),
            0xD503_219F => ("autia1716", ""),
            0xD503_21DF => ("autib1716", ""),
            0xD503_231F => ("paciaz", ""),
            0xD503_233F => ("paciasp", ""),
            0xD503_235F => ("pacibz", ""),
            0xD503_237F => ("pacibsp", ""),
            0xD503_239F => ("autiaz", ""),
            0xD503_23BF => ("autiasp", ""),
            0xD503_23DF => ("autibz", ""),
            0xD503_23FF => ("autibsp", ""),
            0xD503_241F => ("bti", ""),
            0xD503_245F => ("bti", "c"),
            0xD503_249F => ("bti", "j"),
            0xD503_24DF => ("bti", "jc"),
            _ => ("hint", ""),
        };
        return make(mnem, ops.to_string(), FlowKind::Fallthrough, vec![], true);
    }

    // ARMv8.3 PAC 1-source / 2-source data-processing:
    // PACIA/B/DA/DB, AUTIA/B/DA/DB, PACIZA/B/DZA/B, AUTIZA/B/DZA/B, XPACI, XPACD
    // Transparent to C pointer values in IR (signing/authenticating/stripping does not change logical address).
    if (w & 0xFFFF_8000) == 0xDAC1_0000 {
        let op = (w >> 10) & 0x1F;
        let rn = ((w >> 5) & 0x1F) as u16;
        let rd = (w & 0x1F) as u16;
        let decoded = match op {
            0x00 => Some(("pacia", true)),
            0x01 => Some(("pacib", true)),
            0x02 => Some(("pacda", true)),
            0x03 => Some(("pacdb", true)),
            0x04 => Some(("autia", true)),
            0x05 => Some(("autib", true)),
            0x06 => Some(("autda", true)),
            0x07 => Some(("autdb", true)),
            0x08 if rn == 31 => Some(("paciza", false)),
            0x09 if rn == 31 => Some(("pacizb", false)),
            0x0A if rn == 31 => Some(("pacdza", false)),
            0x0B if rn == 31 => Some(("pacdzb", false)),
            0x0C if rn == 31 => Some(("autiza", false)),
            0x0D if rn == 31 => Some(("autizb", false)),
            0x0E if rn == 31 => Some(("autdza", false)),
            0x0F if rn == 31 => Some(("autdzb", false)),
            0x10 if rn == 31 => Some(("xpaci", false)),
            0x11 if rn == 31 => Some(("xpacd", false)),
            _ => None,
        };
        if let Some((mnem, has_mod)) = decoded {
            let ops = if has_mod {
                format!("{}, {}", reg_name(rd, true, false), reg_name(rn, true, true))
            } else {
                reg_name(rd, true, false)
            };
            return make(mnem, ops, FlowKind::Fallthrough, vec![], true);
        }
    }

    // PACGA Xd, Xn, Xm (Generic pointer authentication code)
    if (w & 0xFFE0_FC00) == 0x9AC0_3000 {
        let rm = ((w >> 16) & 0x1F) as u16;
        let rn = ((w >> 5) & 0x1F) as u16;
        let rd = (w & 0x1F) as u16;
        let call_ir = if rd != 31 {
            vec![IrStmt::Assign {
                dst: VarId::Reg(rd),
                bits: 64,
                value: Expr::Call {
                    target: CallTarget::Direct {
                        addr: 0,
                        name: Some("__pacga".into()),
                    },
                    args: vec![read_reg(rn, 64, false), read_reg(rm, 64, true)],
                    ret_bits: 64,
                },
            }]
        } else {
            vec![]
        };
        return make(
            "pacga",
            format!(
                "{}, {}, {}",
                reg_name(rd, true, false),
                reg_name(rn, true, false),
                reg_name(rm, true, true)
            ),
            FlowKind::Fallthrough,
            call_ir,
            false,
        );
    }

    // Authenticated returns: RETAA / RETAB / ERETAA / ERETAB
    if matches!(w, 0xD65F_0BFF | 0xD65F_0FFF | 0xD69F_0BFF | 0xD69F_0FFF) {
        let mnem = match w {
            0xD65F_0BFF => "retaa",
            0xD65F_0FFF => "retab",
            0xD69F_0BFF => "eretaa",
            _ => "eretab",
        };
        return make(mnem, String::new(), FlowKind::Return, vec![], false);
    }

    // Authenticated indirect branches: BRAAZ / BRABZ / BRAA / BRAB
    if (w & 0xFFFF_FC1F) == 0xD61F_081F || (w & 0xFFFF_FC1F) == 0xD61F_0C1F {
        let is_b = ((w >> 10) & 1) != 0;
        let rn = ((w >> 5) & 0x1F) as u16;
        return make(
            if is_b { "brabz" } else { "braaz" },
            reg_name(rn, true, false),
            FlowKind::IndirectJump(Expr::var(VarId::Reg(rn), 64)),
            vec![],
            false,
        );
    }
    if (w & 0xFFFF_FC00) == 0xD71F_0800 || (w & 0xFFFF_FC00) == 0xD71F_0C00 {
        let is_b = ((w >> 10) & 1) != 0;
        let rn = ((w >> 5) & 0x1F) as u16;
        let rm = (w & 0x1F) as u16;
        return make(
            if is_b { "brab" } else { "braa" },
            format!("{}, {}", reg_name(rn, true, false), reg_name(rm, true, true)),
            FlowKind::IndirectJump(Expr::var(VarId::Reg(rn), 64)),
            vec![],
            false,
        );
    }

    // Authenticated indirect calls: BLRAAZ / BLRABZ / BLRAA / BLRAB
    if (w & 0xFFFF_FC1F) == 0xD63F_081F || (w & 0xFFFF_FC1F) == 0xD63F_0C1F {
        let is_b = ((w >> 10) & 1) != 0;
        let rn = ((w >> 5) & 0x1F) as u16;
        return make(
            if is_b { "blrabz" } else { "blraaz" },
            reg_name(rn, true, false),
            FlowKind::Call,
            vec![IrStmt::CallStmt {
                target: CallTarget::Indirect(Box::new(Expr::var(VarId::Reg(rn), 64))),
                args: vec![],
                ret_dst: Some((VarId::Reg(0), 64)),
            }],
            false,
        );
    }
    if (w & 0xFFFF_FC00) == 0xD73F_0800 || (w & 0xFFFF_FC00) == 0xD73F_0C00 {
        let is_b = ((w >> 10) & 1) != 0;
        let rn = ((w >> 5) & 0x1F) as u16;
        let rm = (w & 0x1F) as u16;
        return make(
            if is_b { "blrab" } else { "blraa" },
            format!("{}, {}", reg_name(rn, true, false), reg_name(rm, true, true)),
            FlowKind::Call,
            vec![IrStmt::CallStmt {
                target: CallTarget::Indirect(Box::new(Expr::var(VarId::Reg(rn), 64))),
                args: vec![],
                ret_dst: Some((VarId::Reg(0), 64)),
            }],
            false,
        );
    }

    // RET / BR / BLR
    if (w & 0xFFFF_FC1F) == 0xD65F_0000 {
        let rn = ((w >> 5) & 0x1F) as u16;
        let ops = if rn == ARM64_LR {
            String::new()
        } else {
            reg_name(rn, true, false)
        };
        return make("ret", ops, FlowKind::Return, vec![], false);
    }
    if (w & 0xFFFF_FC1F) == 0xD61F_0000 {
        let rn = ((w >> 5) & 0x1F) as u16;
        return make(
            "br",
            reg_name(rn, true, false),
            FlowKind::IndirectJump(Expr::var(VarId::Reg(rn), 64)),
            vec![],
            false,
        );
    }
    if (w & 0xFFFF_FC1F) == 0xD63F_0000 {
        let rn = ((w >> 5) & 0x1F) as u16;
        return make(
            "blr",
            reg_name(rn, true, false),
            FlowKind::Call,
            vec![IrStmt::CallStmt {
                target: CallTarget::Indirect(Box::new(Expr::var(VarId::Reg(rn), 64))),
                args: vec![],
                ret_dst: Some((VarId::Reg(0), 64)),
            }],
            false,
        );
    }

    // Unconditional Branch B (000101) / BL (100101)
    let top6 = w >> 26;
    if top6 == 0b000101 || top6 == 0b100101 {
        let is_call = top6 == 0b100101;
        let imm26 = sign_extend((w & 0x03FF_FFFF) as u64, 26) << 2;
        let mut target = (addr as i64).wrapping_add(imm26) as u64;
        let mut sym_name = image.symbol_at(target).map(|s| s.name.clone());
        if let Some(rel) = image.relocation_at(addr) {
            sym_name = Some(rel.symbol_name.clone());
            if let Some(ta) = rel.target_addr {
                target = ta;
            }
        }
        let op_str = match &sym_name {
            Some(n) => format!("{target:#x} <{n}>"),
            None => format!("{target:#x}"),
        };
        if is_call {
            return make(
                "bl",
                op_str,
                FlowKind::Call,
                vec![IrStmt::CallStmt {
                    target: CallTarget::Direct {
                        addr: target,
                        name: sym_name,
                    },
                    args: vec![],
                    ret_dst: Some((VarId::Reg(0), 64)),
                }],
                false,
            );
        } else {
            return make("b", op_str, FlowKind::Jump(target), vec![], false);
        }
    }

    // Conditional Branch B.cond
    if (w & 0xFF00_0010) == 0x5400_0000 {
        let imm19 = sign_extend(((w >> 5) & 0x7FFFF) as u64, 19) << 2;
        let target = (addr as i64).wrapping_add(imm19) as u64;
        let (suffix, cc) = cond_info(w & 0xF);
        return make(
            &format!("b.{suffix}"),
            format!("{target:#x}"),
            FlowKind::CondBranch {
                target,
                cond: Expr::FlagCond(cc),
            },
            vec![],
            false,
        );
    }

    // CBZ / CBNZ
    if (w & 0x7E00_0000) == 0x3400_0000 {
        let is64 = (w >> 31) != 0;
        let bits = if is64 { 64 } else { 32 };
        let is_nz = ((w >> 24) & 1) != 0;
        let imm19 = sign_extend(((w >> 5) & 0x7FFFF) as u64, 19) << 2;
        let target = (addr as i64).wrapping_add(imm19) as u64;
        let rt = (w & 0x1F) as u16;
        let cond = Expr::Compare {
            op: if is_nz { CmpOp::Ne } else { CmpOp::Eq },
            lhs: Box::new(read_reg(rt, bits, false)),
            rhs: Box::new(Expr::int(0, bits)),
        };
        return make(
            if is_nz { "cbnz" } else { "cbz" },
            format!("{}, {target:#x}", reg_name(rt, is64, false)),
            FlowKind::CondBranch { target, cond },
            vec![],
            false,
        );
    }

    // TBZ / TBNZ
    if (w & 0x7E00_0000) == 0x3600_0000 {
        let is_nz = ((w >> 24) & 1) != 0;
        let bit = (((w >> 31) & 1) << 5) | ((w >> 19) & 0x1F);
        let is64 = bit >= 32;
        let bits = if is64 { 64 } else { 32 };
        let imm14 = sign_extend(((w >> 5) & 0x3FFF) as u64, 14) << 2;
        let target = (addr as i64).wrapping_add(imm14) as u64;
        let rt = (w & 0x1F) as u16;
        let masked = Expr::Binary {
            op: BinOp::BitAnd,
            lhs: Box::new(read_reg(rt, bits, false)),
            rhs: Box::new(Expr::int(1i64 << bit, bits)),
            bits,
        };
        let cond = Expr::Compare {
            op: if is_nz { CmpOp::Ne } else { CmpOp::Eq },
            lhs: Box::new(masked),
            rhs: Box::new(Expr::int(0, bits)),
        };
        return make(
            if is_nz { "tbnz" } else { "tbz" },
            format!("{}, #{bit}, {target:#x}", reg_name(rt, is64, false)),
            FlowKind::CondBranch { target, cond },
            vec![],
            false,
        );
    }

    // ADR / ADRP
    if (w & 0x1F00_0000) == 0x1000_0000 {
        let is_page = (w >> 31) != 0;
        let rd = (w & 0x1F) as u16;
        let immlo = ((w >> 29) & 0x3) as u64;
        let immhi = ((w >> 5) & 0x7FFFF) as u64;
        let imm21 = sign_extend((immhi << 2) | immlo, 21);
        let mut target = if is_page {
            ((addr & !0xFFF) as i64).wrapping_add(imm21 << 12) as u64
        } else {
            (addr as i64).wrapping_add(imm21) as u64
        };
        let mut val_expr = Expr::int(target as i64, 64);
        if let Some(rel) = image.relocation_at(addr) {
            if let Some(ta) = rel.target_addr {
                target = ta;
                if let Some(s) = image.read_cstring(ta) {
                    val_expr = Expr::StringLit(s);
                } else {
                    val_expr = Expr::int(ta as i64, 64);
                }
            } else {
                val_expr = Expr::GlobalSym {
                    name: rel.symbol_name.clone(),
                    addr: 0,
                };
            }
        } else if let Some(s) = image.read_cstring(target) {
            val_expr = Expr::StringLit(s);
        }
        let ir = write_reg_opt(rd, 64, false, val_expr).into_iter().collect();
        return make(
            if is_page { "adrp" } else { "adr" },
            format!("{}, {target:#x}", reg_name(rd, true, false)),
            FlowKind::Fallthrough,
            ir,
            false,
        );
    }

    // ADD / ADDS / SUB / SUBS (immediate): bits[28:24] == 10001
    if (w & 0x1F00_0000) == 0x1100_0000 {
        let is64 = (w >> 31) != 0;
        let bits = if is64 { 64 } else { 32 };
        let is_sub = ((w >> 30) & 1) != 0;
        let sets_flags = ((w >> 29) & 1) != 0;
        let shift12 = ((w >> 22) & 3) == 1;
        let imm12 = ((w >> 10) & 0xFFF) as i64;
        let imm = if shift12 { imm12 << 12 } else { imm12 };
        let rn = ((w >> 5) & 0x1F) as u16;
        let rd = (w & 0x1F) as u16;

        let lhs = read_reg(rn, bits, true);
        let rhs = Expr::int(imm, bits);

        if is_sub && sets_flags && rd == 31 {
            return make(
                "cmp",
                format!("{}, #{imm:#x}", reg_name(rn, is64, true)),
                FlowKind::Fallthrough,
                vec![IrStmt::SetFlags {
                    lhs,
                    rhs,
                    kind: FlagKind::Cmp,
                }],
                false,
            );
        }
        if !is_sub && !sets_flags && imm == 0 && (rd == 31 || rn == 31) {
            let ir = write_reg_opt(rd, bits, true, lhs).into_iter().collect();
            return make(
                "mov",
                format!("{}, {}", reg_name(rd, is64, true), reg_name(rn, is64, true)),
                FlowKind::Fallthrough,
                ir,
                false,
            );
        }

        let op = if is_sub { BinOp::Sub } else { BinOp::Add };
        let mnem = match (is_sub, sets_flags) {
            (false, false) => "add",
            (false, true) => "adds",
            (true, false) => "sub",
            (true, true) => "subs",
        };
        let res = if imm == 0 {
            lhs.clone()
        } else {
            Expr::Binary {
                op,
                lhs: Box::new(lhs.clone()),
                rhs: Box::new(rhs.clone()),
                bits,
            }
        };
        let mut ir = Vec::new();
        if let Some(st) = write_reg_opt(rd, bits, !sets_flags, res.clone()) {
            ir.push(st);
        }
        if sets_flags {
            if rd == 31 && is_sub {
                ir.push(IrStmt::SetFlags {
                    lhs,
                    rhs,
                    kind: FlagKind::Cmp,
                });
            } else {
                let flg_val = if rd != 31 {
                    Expr::var(VarId::Reg(rd), bits)
                } else {
                    res
                };
                ir.push(IrStmt::SetFlags {
                    lhs: flg_val,
                    rhs: Expr::int(0, bits),
                    kind: FlagKind::Value,
                });
            }
        }
        return make(
            mnem,
            format!(
                "{}, {}, #{imm:#x}",
                reg_name(rd, is64, !sets_flags),
                reg_name(rn, is64, true)
            ),
            FlowKind::Fallthrough,
            ir,
            false,
        );
    }

    // MOVN / MOVZ / MOVK (bits[28:23] == 100101)
    if (w & 0x1F80_0000) == 0x1280_0000 {
        let is64 = (w >> 31) != 0;
        let bits = if is64 { 64 } else { 32 };
        let opc = (w >> 29) & 3;
        let hw = ((w >> 21) & 3) * 16;
        let imm16 = ((w >> 5) & 0xFFFF) as u64;
        let rd = (w & 0x1F) as u16;
        let shifted = imm16 << hw;
        let (mnem, val) = match opc {
            0 => {
                let v = if is64 {
                    (!shifted) as i64
                } else {
                    (!(shifted as u32)) as i32 as i64
                };
                ("movn", Expr::int(v, bits))
            }
            2 => ("movz", Expr::int(shifted as i64, bits)),
            3 => {
                let mask = !(0xFFFFu64 << hw);
                let prev = Expr::Binary {
                    op: BinOp::BitAnd,
                    lhs: Box::new(read_reg(rd, bits, false)),
                    rhs: Box::new(Expr::int(mask as i64, bits)),
                    bits,
                };
                (
                    "movk",
                    Expr::Binary {
                        op: BinOp::BitOr,
                        lhs: Box::new(prev),
                        rhs: Box::new(Expr::int(shifted as i64, bits)),
                        bits,
                    },
                )
            }
            _ => ("mov?", Expr::int(shifted as i64, bits)),
        };
        let ir = write_reg_opt(rd, bits, false, val).into_iter().collect();
        return make(
            mnem,
            format!("{}, #{imm16:#x}, lsl #{hw}", reg_name(rd, is64, false)),
            FlowKind::Fallthrough,
            ir,
            false,
        );
    }

    // Logical immediate: AND/ORR/EOR/ANDS (bits[28:23] == 100100)
    if (w & 0x1F80_0000) == 0x1200_0000 {
        let is64 = (w >> 31) != 0;
        let bits = if is64 { 64 } else { 32 };
        let opc = (w >> 29) & 3;
        let n = (w >> 22) & 1;
        let immr = (w >> 16) & 0x3F;
        let imms = (w >> 10) & 0x3F;
        let rn = ((w >> 5) & 0x1F) as u16;
        let rd = (w & 0x1F) as u16;
        if let Some(imm) = decode_bitmask_imm(is64, n, imms, immr) {
            let (mnem, binop, sets_flags) = match opc {
                0 => ("and", BinOp::BitAnd, false),
                1 => ("orr", BinOp::BitOr, false),
                2 => ("eor", BinOp::BitXor, false),
                3 => ("ands", BinOp::BitAnd, true),
                _ => unreachable!(),
            };
            let lhs = read_reg(rn, bits, false);
            let rhs = Expr::int(imm as i64, bits);
            if sets_flags && rd == 31 {
                return make(
                    "tst",
                    format!("{}, #{imm:#x}", reg_name(rn, is64, false)),
                    FlowKind::Fallthrough,
                    vec![IrStmt::SetFlags {
                        lhs,
                        rhs,
                        kind: FlagKind::Test,
                    }],
                    false,
                );
            }
            let val = if opc == 1 && rn == 31 {
                rhs.clone() // ORR Xd, XZR, #imm => MOV Xd, #imm
            } else {
                Expr::Binary {
                    op: binop,
                    lhs: Box::new(lhs.clone()),
                    rhs: Box::new(rhs.clone()),
                    bits,
                }
            };
            let mut ir: Vec<IrStmt> = write_reg_opt(rd, bits, !sets_flags, val.clone())
                .into_iter()
                .collect();
            if sets_flags {
                ir.push(IrStmt::SetFlags {
                    lhs,
                    rhs,
                    kind: FlagKind::Test,
                });
            }
            return make(
                mnem,
                format!(
                    "{}, {}, #{imm:#x}",
                    reg_name(rd, is64, !sets_flags),
                    reg_name(rn, is64, false)
                ),
                FlowKind::Fallthrough,
                ir,
                false,
            );
        }
    }

    // Bitfield: SBFM (0), BFM (1), UBFM (2) — shifts & sign/zero extensions (bits[28:23] == 100110)
    if (w & 0x1F80_0000) == 0x1300_0000 {
        let is64 = (w >> 31) != 0;
        let bits = if is64 { 64 } else { 32 };
        let opc = (w >> 29) & 3;
        let immr = (w >> 16) & 0x3F;
        let imms = (w >> 10) & 0x3F;
        let rn = ((w >> 5) & 0x1F) as u16;
        let rd = (w & 0x1F) as u16;
        let reg_max = if is64 { 63 } else { 31 };

        // SXTW / SXTH / SXTB / UXTB / UXTH
        if opc == 0 && immr == 0 && matches!(imms, 7 | 15 | 31) {
            let src_bits = (imms + 1) as u8;
            let mnem = match src_bits {
                8 => "sxtb",
                16 => "sxth",
                _ => "sxtw",
            };
            let val = Expr::Cast {
                expr: Box::new(read_reg(rn, src_bits, false)),
                ty: CType::Int { bits, signed: true },
                is_sext: true,
            };
            let ir = write_reg_opt(rd, bits, false, val).into_iter().collect();
            return make(
                mnem,
                format!("{}, {}", reg_name(rd, is64, false), reg_name(rn, false, false)),
                FlowKind::Fallthrough,
                ir,
                false,
            );
        }
        if opc == 2 && immr == 0 && matches!(imms, 7 | 15) {
            let src_bits = (imms + 1) as u8;
            let mnem = if src_bits == 8 { "uxtb" } else { "uxth" };
            let val = Expr::Cast {
                expr: Box::new(read_reg(rn, src_bits, false)),
                ty: CType::Int {
                    bits,
                    signed: false,
                },
                is_sext: false,
            };
            let ir = write_reg_opt(rd, bits, false, val).into_iter().collect();
            return make(
                mnem,
                format!("{}, {}", reg_name(rd, is64, false), reg_name(rn, false, false)),
                FlowKind::Fallthrough,
                ir,
                false,
            );
        }
        // LSL: UBFM with imms + 1 == immr
        if opc == 2 && imms != reg_max && (imms + 1) == immr {
            let sh = (reg_max + 1) - immr;
            let val = Expr::Binary {
                op: BinOp::Shl,
                lhs: Box::new(read_reg(rn, bits, false)),
                rhs: Box::new(Expr::int(sh as i64, 8)),
                bits,
            };
            let ir = write_reg_opt(rd, bits, false, val).into_iter().collect();
            return make(
                "lsl",
                format!(
                    "{}, {}, #{sh}",
                    reg_name(rd, is64, false),
                    reg_name(rn, is64, false)
                ),
                FlowKind::Fallthrough,
                ir,
                false,
            );
        }
        // LSR (UBFM imms == reg_max) / ASR (SBFM imms == reg_max)
        if (opc == 2 || opc == 0) && imms == reg_max {
            let sh = immr;
            let (mnem, op) = if opc == 0 {
                ("asr", BinOp::Sar)
            } else {
                ("lsr", BinOp::Shr)
            };
            let val = Expr::Binary {
                op,
                lhs: Box::new(read_reg(rn, bits, false)),
                rhs: Box::new(Expr::int(sh as i64, 8)),
                bits,
            };
            let ir = write_reg_opt(rd, bits, false, val).into_iter().collect();
            return make(
                mnem,
                format!(
                    "{}, {}, #{sh}",
                    reg_name(rd, is64, false),
                    reg_name(rn, is64, false)
                ),
                FlowKind::Fallthrough,
                ir,
                false,
            );
        }
    }

    // Logical shifted register: AND/ORR/EOR/ANDS (bits[28:24] == 01010)
    if (w & 0x1F00_0000) == 0x0A00_0000 {
        let is64 = (w >> 31) != 0;
        let bits = if is64 { 64 } else { 32 };
        let opc = (w >> 29) & 3;
        let shift_type = (w >> 22) & 3;
        let n_inv = ((w >> 21) & 1) != 0;
        let rm = ((w >> 16) & 0x1F) as u16;
        let imm6 = (w >> 10) & 0x3F;
        let rn = ((w >> 5) & 0x1F) as u16;
        let rd = (w & 0x1F) as u16;

        let mut rhs = apply_shift(read_reg(rm, bits, false), shift_type, imm6, bits);
        if n_inv {
            rhs = Expr::Unary {
                op: UnOp::BitNot,
                expr: Box::new(rhs),
                bits,
            };
        }
        // MOV Rd, Rm is ORR Rd, XZR, Rm (opc=1, n=0, rn=31, imm6=0)
        if opc == 1 && !n_inv && rn == 31 && imm6 == 0 {
            let ir = write_reg_opt(rd, bits, false, rhs).into_iter().collect();
            return make(
                "mov",
                format!("{}, {}", reg_name(rd, is64, false), reg_name(rm, is64, false)),
                FlowKind::Fallthrough,
                ir,
                false,
            );
        }
        // MVN Rd, Rm is ORN Rd, XZR, Rm
        if opc == 1 && n_inv && rn == 31 && imm6 == 0 {
            let ir = write_reg_opt(rd, bits, false, rhs).into_iter().collect();
            return make(
                "mvn",
                format!("{}, {}", reg_name(rd, is64, false), reg_name(rm, is64, false)),
                FlowKind::Fallthrough,
                ir,
                false,
            );
        }

        let lhs = read_reg(rn, bits, false);
        let (mnem, binop, sets_flags) = match opc {
            0 => ("and", BinOp::BitAnd, false),
            1 => ("orr", BinOp::BitOr, false),
            2 => ("eor", BinOp::BitXor, false),
            3 => ("ands", BinOp::BitAnd, true),
            _ => unreachable!(),
        };
        if sets_flags && rd == 31 {
            return make(
                "tst",
                format!("{}, {}", reg_name(rn, is64, false), reg_name(rm, is64, false)),
                FlowKind::Fallthrough,
                vec![IrStmt::SetFlags {
                    lhs,
                    rhs,
                    kind: FlagKind::Test,
                }],
                false,
            );
        }
        let val = Expr::Binary {
            op: binop,
            lhs: Box::new(lhs.clone()),
            rhs: Box::new(rhs.clone()),
            bits,
        };
        let mut ir: Vec<IrStmt> = write_reg_opt(rd, bits, false, val).into_iter().collect();
        if sets_flags {
            ir.push(IrStmt::SetFlags {
                lhs,
                rhs,
                kind: FlagKind::Test,
            });
        }
        return make(
            mnem,
            format!(
                "{}, {}, {}",
                reg_name(rd, is64, false),
                reg_name(rn, is64, false),
                reg_name(rm, is64, false)
            ),
            FlowKind::Fallthrough,
            ir,
            false,
        );
    }

    // ADD/ADDS/SUB/SUBS shifted/extended register (bits[28:24] == 01011)
    if (w & 0x1F00_0000) == 0x0B00_0000 {
        let is64 = (w >> 31) != 0;
        let bits = if is64 { 64 } else { 32 };
        let is_sub = ((w >> 30) & 1) != 0;
        let sets_flags = ((w >> 29) & 1) != 0;
        let is_ext = ((w >> 21) & 1) != 0;
        let rm = ((w >> 16) & 0x1F) as u16;
        let rn = ((w >> 5) & 0x1F) as u16;
        let rd = (w & 0x1F) as u16;

        let lhs = read_reg(rn, bits, is_ext);
        let rhs = if is_ext {
            let opt = (w >> 13) & 7;
            let imm3 = (w >> 10) & 7;
            let rm_bits = if (opt & 3) == 3 { 64 } else { 32 };
            let base_m = read_reg(rm, rm_bits, false);
            let ext_m = if is64 && rm_bits == 32 {
                Expr::Cast {
                    expr: Box::new(base_m),
                    ty: CType::Int {
                        bits: 64,
                        signed: (opt & 4) != 0,
                    },
                    is_sext: (opt & 4) != 0,
                }
            } else {
                base_m
            };
            if imm3 > 0 {
                Expr::Binary {
                    op: BinOp::Shl,
                    lhs: Box::new(ext_m),
                    rhs: Box::new(Expr::int(imm3 as i64, 8)),
                    bits,
                }
            } else {
                ext_m
            }
        } else {
            let shift_type = (w >> 22) & 3;
            let imm6 = (w >> 10) & 0x3F;
            apply_shift(read_reg(rm, bits, false), shift_type, imm6, bits)
        };

        if is_sub && sets_flags && rd == 31 {
            return make(
                "cmp",
                format!("{}, {}", reg_name(rn, is64, is_ext), reg_name(rm, is64, false)),
                FlowKind::Fallthrough,
                vec![IrStmt::SetFlags {
                    lhs,
                    rhs,
                    kind: FlagKind::Cmp,
                }],
                false,
            );
        }
        // NEG Rd, Rm is SUB Rd, XZR, Rm
        if is_sub && !sets_flags && !is_ext && rn == 31 {
            let val = Expr::Unary {
                op: UnOp::Neg,
                expr: Box::new(rhs),
                bits,
            };
            let ir = write_reg_opt(rd, bits, false, val).into_iter().collect();
            return make(
                "neg",
                format!("{}, {}", reg_name(rd, is64, false), reg_name(rm, is64, false)),
                FlowKind::Fallthrough,
                ir,
                false,
            );
        }

        let op = if is_sub { BinOp::Sub } else { BinOp::Add };
        let mnem = match (is_sub, sets_flags) {
            (false, false) => "add",
            (false, true) => "adds",
            (true, false) => "sub",
            (true, true) => "subs",
        };
        let res = Expr::Binary {
            op,
            lhs: Box::new(lhs.clone()),
            rhs: Box::new(rhs.clone()),
            bits,
        };
        let mut ir: Vec<IrStmt> = write_reg_opt(rd, bits, is_ext && !sets_flags, res.clone())
            .into_iter()
            .collect();
        if sets_flags {
            ir.push(IrStmt::SetFlags {
                lhs: if is_sub { lhs } else { res },
                rhs: if is_sub { rhs } else { Expr::int(0, bits) },
                kind: if is_sub { FlagKind::Cmp } else { FlagKind::Value },
            });
        }
        return make(
            mnem,
            format!(
                "{}, {}, {}",
                reg_name(rd, is64, is_ext && !sets_flags),
                reg_name(rn, is64, is_ext),
                reg_name(rm, is64, false)
            ),
            FlowKind::Fallthrough,
            ir,
            false,
        );
    }

    // Conditional Select: CSEL / CSINC / CSINV / CSNEG (bits[28:21] == 11010100)
    if (w & 0x1FE0_0800) == 0x1A80_0000 {
        let is64 = (w >> 31) != 0;
        let bits = if is64 { 64 } else { 32 };
        let op_bit = (w >> 30) & 1;
        let o2 = (w >> 10) & 1;
        let rm = ((w >> 16) & 0x1F) as u16;
        let cond_raw = (w >> 12) & 0xF;
        let rn = ((w >> 5) & 0x1F) as u16;
        let rd = (w & 0x1F) as u16;
        let (csuf, cc) = cond_info(cond_raw);

        // CSET Rd, cond is CSINC Rd, XZR, XZR, invert(cond)
        if op_bit == 0 && o2 == 1 && rn == 31 && rm == 31 {
            let (inv_suf, inv_cc) = cond_info(cond_raw ^ 1);
            let ir = write_reg_opt(rd, bits, false, Expr::FlagCond(inv_cc))
                .into_iter()
                .collect();
            return make(
                "cset",
                format!("{}, {inv_suf}", reg_name(rd, is64, false)),
                FlowKind::Fallthrough,
                ir,
                false,
            );
        }

        let then_e = read_reg(rn, bits, false);
        let base_else = read_reg(rm, bits, false);
        let else_e = match (op_bit, o2) {
            (0, 0) => base_else,
            (0, 1) => Expr::Binary {
                op: BinOp::Add,
                lhs: Box::new(base_else),
                rhs: Box::new(Expr::int(1, bits)),
                bits,
            },
            (1, 0) => Expr::Unary {
                op: UnOp::BitNot,
                expr: Box::new(base_else),
                bits,
            },
            _ => Expr::Unary {
                op: UnOp::Neg,
                expr: Box::new(base_else),
                bits,
            },
        };
        let ternary = Expr::Ternary {
            cond: Box::new(Expr::FlagCond(cc)),
            then_expr: Box::new(then_e),
            else_expr: Box::new(else_e),
            bits,
        };
        let mnem = match (op_bit, o2) {
            (0, 0) => "csel",
            (0, 1) => "csinc",
            (1, 0) => "csinv",
            _ => "csneg",
        };
        let ir = write_reg_opt(rd, bits, false, ternary).into_iter().collect();
        return make(
            mnem,
            format!(
                "{}, {}, {}, {csuf}",
                reg_name(rd, is64, false),
                reg_name(rn, is64, false),
                reg_name(rm, is64, false)
            ),
            FlowKind::Fallthrough,
            ir,
            false,
        );
    }

    // Data-processing 2-source: UDIV/SDIV/LSLV/LSRV/ASRV (bits[28:21] == 11010110)
    if (w & 0x5FE0_0000) == 0x1AC0_0000 {
        let is64 = (w >> 31) != 0;
        let bits = if is64 { 64 } else { 32 };
        let rm = ((w >> 16) & 0x1F) as u16;
        let opcode = (w >> 10) & 0x3F;
        let rn = ((w >> 5) & 0x1F) as u16;
        let rd = (w & 0x1F) as u16;
        let decoded = match opcode {
            0x02 => Some(("udiv", BinOp::UDiv)),
            0x03 => Some(("sdiv", BinOp::SDiv)),
            0x08 => Some(("lsl", BinOp::Shl)),
            0x09 => Some(("lsr", BinOp::Shr)),
            0x0A => Some(("asr", BinOp::Sar)),
            _ => None,
        };
        if let Some((mnem, op)) = decoded {
            let val = Expr::Binary {
                op,
                lhs: Box::new(read_reg(rn, bits, false)),
                rhs: Box::new(read_reg(rm, bits, false)),
                bits,
            };
            let ir = write_reg_opt(rd, bits, false, val).into_iter().collect();
            return make(
                mnem,
                format!(
                    "{}, {}, {}",
                    reg_name(rd, is64, false),
                    reg_name(rn, is64, false),
                    reg_name(rm, is64, false)
                ),
                FlowKind::Fallthrough,
                ir,
                false,
            );
        }
    }

    // MADD / MSUB / MUL (bits[28:24] == 11011, op31 == 000)
    if (w & 0x7FE0_0000) == 0x1B00_0000 {
        let is64 = (w >> 31) != 0;
        let bits = if is64 { 64 } else { 32 };
        let rm = ((w >> 16) & 0x1F) as u16;
        let is_sub = ((w >> 15) & 1) != 0;
        let ra = ((w >> 10) & 0x1F) as u16;
        let rn = ((w >> 5) & 0x1F) as u16;
        let rd = (w & 0x1F) as u16;
        let prod = Expr::Binary {
            op: BinOp::Mul,
            lhs: Box::new(read_reg(rn, bits, false)),
            rhs: Box::new(read_reg(rm, bits, false)),
            bits,
        };
        let (mnem, val) = if ra == 31 && !is_sub {
            ("mul", prod)
        } else {
            let op = if is_sub { BinOp::Sub } else { BinOp::Add };
            (
                if is_sub { "msub" } else { "madd" },
                Expr::Binary {
                    op,
                    lhs: Box::new(read_reg(ra, bits, false)),
                    rhs: Box::new(prod),
                    bits,
                },
            )
        };
        let ir = write_reg_opt(rd, bits, false, val).into_iter().collect();
        return make(
            mnem,
            format!(
                "{}, {}, {}",
                reg_name(rd, is64, false),
                reg_name(rn, is64, false),
                reg_name(rm, is64, false)
            ),
            FlowKind::Fallthrough,
            ir,
            false,
        );
    }

    // === ARMv8.3 Authenticated Load: LDRAA / LDRAB ===
    // 11111000 M S 1 imm9[8:0] W 1 Rn[4:0] Rt[4:0]
    if (w & 0xFF20_0400) == 0xF820_0400 {
        let is_b = ((w >> 23) & 1) != 0;
        let s_bit = ((w >> 22) & 1) as u64;
        let imm9 = ((w >> 12) & 0x1FF) as u64;
        let simm10 = sign_extend((s_bit << 9) | imm9, 10) * 8;
        let writeback = ((w >> 11) & 1) != 0;
        let rn = ((w >> 5) & 0x1F) as u16;
        let rt = (w & 0x1F) as u16;
        let base = read_reg(rn, 64, true);
        let eff_addr = if simm10 == 0 {
            base
        } else {
            Expr::Binary {
                op: BinOp::Add,
                lhs: Box::new(base),
                rhs: Box::new(Expr::int(simm10, 64)),
                bits: 64,
            }
        };
        let mut ir = Vec::new();
        if writeback && simm10 != 0 {
            ir.push(IrStmt::Assign {
                dst: VarId::Reg(rn),
                bits: 64,
                value: eff_addr.clone(),
            });
        }
        if let Some(st) = write_reg_opt(
            rt,
            64,
            false,
            Expr::Load {
                addr: Box::new(eff_addr),
                bits: 64,
                signed: true,
            },
        ) {
            ir.push(st);
        }
        let mem_str = if simm10 == 0 && !writeback {
            format!("[{}]", reg_name(rn, true, true))
        } else if writeback {
            format!("[{}, #{simm10}]!", reg_name(rn, true, true))
        } else {
            format!("[{}, #{simm10}]", reg_name(rn, true, true))
        };
        return make(
            if is_b { "ldrab" } else { "ldraa" },
            format!("{}, {mem_str}", reg_name(rt, true, false)),
            FlowKind::Fallthrough,
            ir,
            false,
        );
    }

    // === AArch64 Scalar Floating-Point Instructions ===

    // MOVI Dd, #0 (zero double register, emitted by Clang for `0.0`)
    if (w & 0xFFFF_FFE0) == 0x2F00_E400 {
        let rd = (w & 0x1F) as u16;
        return make(
            "movi",
            format!("{}, #0", fp_reg_name(rd, 64)),
            FlowKind::Fallthrough,
            vec![write_fp_reg(rd, 64, Expr::FloatLit { value: 0.0, bits: 64 })],
            false,
        );
    }

    // FP Data-processing (3 source): FMADD / FMSUB / FNMADD / FNMSUB
    if (w & 0xFF00_0000) == 0x1F00_0000 {
        let ftype = (w >> 22) & 3;
        if ftype <= 1 {
            let bits = if ftype == 1 { 64 } else { 32 };
            let o1 = (w >> 21) & 1;
            let rm = ((w >> 16) & 0x1F) as u16;
            let o0 = (w >> 15) & 1;
            let ra = ((w >> 10) & 0x1F) as u16;
            let rn = ((w >> 5) & 0x1F) as u16;
            let rd = (w & 0x1F) as u16;
            let prod = Expr::Binary {
                op: BinOp::FMul,
                lhs: Box::new(read_fp_reg(rn, bits)),
                rhs: Box::new(read_fp_reg(rm, bits)),
                bits,
            };
            let acc = read_fp_reg(ra, bits);
            let (mnem, val) = match (o1, o0) {
                (0, 0) => (
                    "fmadd",
                    Expr::Binary {
                        op: BinOp::FAdd,
                        lhs: Box::new(acc),
                        rhs: Box::new(prod),
                        bits,
                    },
                ),
                (0, 1) => (
                    "fmsub",
                    Expr::Binary {
                        op: BinOp::FSub,
                        lhs: Box::new(acc),
                        rhs: Box::new(prod),
                        bits,
                    },
                ),
                (1, 0) => (
                    "fnmadd",
                    Expr::Unary {
                        op: UnOp::Neg,
                        expr: Box::new(Expr::Binary {
                            op: BinOp::FAdd,
                            lhs: Box::new(acc),
                            rhs: Box::new(prod),
                            bits,
                        }),
                        bits,
                    },
                ),
                _ => (
                    "fnmsub",
                    Expr::Binary {
                        op: BinOp::FSub,
                        lhs: Box::new(prod),
                        rhs: Box::new(acc),
                        bits,
                    },
                ),
            };
            return make(
                mnem,
                format!(
                    "{}, {}, {}, {}",
                    fp_reg_name(rd, bits),
                    fp_reg_name(rn, bits),
                    fp_reg_name(rm, bits),
                    fp_reg_name(ra, bits)
                ),
                FlowKind::Fallthrough,
                vec![write_fp_reg(rd, bits, val)],
                false,
            );
        }
    }

    // FP Data-processing (2 source): FMUL / FDIV / FADD / FSUB / FMAX / FMIN / FMAXNM / FMINNM
    if (w & 0xFF20_0C00) == 0x1E20_0800 {
        let ftype = (w >> 22) & 3;
        let opc = (w >> 12) & 0xF;
        if ftype <= 1 {
            let bits = if ftype == 1 { 64 } else { 32 };
            let rm = ((w >> 16) & 0x1F) as u16;
            let rn = ((w >> 5) & 0x1F) as u16;
            let rd = (w & 0x1F) as u16;
            let lhs = read_fp_reg(rn, bits);
            let rhs = read_fp_reg(rm, bits);
            let decoded: Option<(&str, Expr)> = match opc {
                0 => Some((
                    "fmul",
                    Expr::Binary {
                        op: BinOp::FMul,
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                        bits,
                    },
                )),
                1 => Some((
                    "fdiv",
                    Expr::Binary {
                        op: BinOp::FDiv,
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                        bits,
                    },
                )),
                2 => Some((
                    "fadd",
                    Expr::Binary {
                        op: BinOp::FAdd,
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                        bits,
                    },
                )),
                3 => Some((
                    "fsub",
                    Expr::Binary {
                        op: BinOp::FSub,
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                        bits,
                    },
                )),
                4 | 6 => Some((
                    if opc == 4 { "fmax" } else { "fmaxnm" },
                    Expr::Ternary {
                        cond: Box::new(Expr::Compare {
                            op: CmpOp::SGt,
                            lhs: Box::new(lhs.clone()),
                            rhs: Box::new(rhs.clone()),
                        }),
                        then_expr: Box::new(lhs),
                        else_expr: Box::new(rhs),
                        bits,
                    },
                )),
                5 | 7 => Some((
                    if opc == 5 { "fmin" } else { "fminnm" },
                    Expr::Ternary {
                        cond: Box::new(Expr::Compare {
                            op: CmpOp::SLt,
                            lhs: Box::new(lhs.clone()),
                            rhs: Box::new(rhs.clone()),
                        }),
                        then_expr: Box::new(lhs),
                        else_expr: Box::new(rhs),
                        bits,
                    },
                )),
                _ => None,
            };
            if let Some((mnem, val)) = decoded {
                return make(
                    mnem,
                    format!(
                        "{}, {}, {}",
                        fp_reg_name(rd, bits),
                        fp_reg_name(rn, bits),
                        fp_reg_name(rm, bits)
                    ),
                    FlowKind::Fallthrough,
                    vec![write_fp_reg(rd, bits, val)],
                    false,
                );
            }
        }
    }

    // FP Conditional Select: FCSEL
    if (w & 0xFF20_0C00) == 0x1E20_0C00 {
        let ftype = (w >> 22) & 3;
        if ftype <= 1 {
            let bits = if ftype == 1 { 64 } else { 32 };
            let rm = ((w >> 16) & 0x1F) as u16;
            let cond_raw = (w >> 12) & 0xF;
            let rn = ((w >> 5) & 0x1F) as u16;
            let rd = (w & 0x1F) as u16;
            let (csuf, cc) = cond_info(cond_raw);
            let ternary = Expr::Ternary {
                cond: Box::new(Expr::FlagCond(cc)),
                then_expr: Box::new(read_fp_reg(rn, bits)),
                else_expr: Box::new(read_fp_reg(rm, bits)),
                bits,
            };
            return make(
                "fcsel",
                format!(
                    "{}, {}, {}, {csuf}",
                    fp_reg_name(rd, bits),
                    fp_reg_name(rn, bits),
                    fp_reg_name(rm, bits)
                ),
                FlowKind::Fallthrough,
                vec![write_fp_reg(rd, bits, ternary)],
                false,
            );
        }
    }

    // FP Compare: FCMP Dn, Dm / #0.0
    if (w & 0xFF20_FC17) == 0x1E20_2000 {
        let ftype = (w >> 22) & 3;
        if ftype <= 1 {
            let bits = if ftype == 1 { 64 } else { 32 };
            let rm = ((w >> 16) & 0x1F) as u16;
            let rn = ((w >> 5) & 0x1F) as u16;
            let is_zero = ((w >> 3) & 1) != 0;
            let lhs = read_fp_reg(rn, bits);
            let (rhs, ops) = if is_zero {
                (
                    Expr::FloatLit { value: 0.0, bits },
                    format!("{}, #0.0", fp_reg_name(rn, bits)),
                )
            } else {
                (
                    read_fp_reg(rm, bits),
                    format!("{}, {}", fp_reg_name(rn, bits), fp_reg_name(rm, bits)),
                )
            };
            return make(
                "fcmp",
                ops,
                FlowKind::Fallthrough,
                vec![IrStmt::SetFlags {
                    lhs,
                    rhs,
                    kind: FlagKind::Cmp,
                }],
                false,
            );
        }
    }

    // FP Immediate: FMOV Dd/Sd, #imm8
    if (w & 0xFF20_1FE0) == 0x1E20_1000 {
        let ftype = (w >> 22) & 3;
        if ftype <= 1 {
            let bits = if ftype == 1 { 64 } else { 32 };
            let imm8 = (w >> 13) & 0xFF;
            let rd = (w & 0x1F) as u16;
            let val = decode_vfp_imm8(imm8);
            return make(
                "fmov",
                format!("{}, #{val}", fp_reg_name(rd, bits)),
                FlowKind::Fallthrough,
                vec![write_fp_reg(rd, bits, Expr::FloatLit { value: val, bits })],
                false,
            );
        }
    }

    // FP Data-processing (1 source): FMOV / FABS / FNEG / FSQRT / FCVT
    if (w & 0xFF20_7C00) == 0x1E20_4000 {
        let ftype = (w >> 22) & 3;
        let opc = (w >> 15) & 0x3F;
        let rn = ((w >> 5) & 0x1F) as u16;
        let rd = (w & 0x1F) as u16;
        if ftype <= 1 {
            let src_bits = if ftype == 1 { 64 } else { 32 };
            match opc {
                0 => {
                    return make(
                        "fmov",
                        format!("{}, {}", fp_reg_name(rd, src_bits), fp_reg_name(rn, src_bits)),
                        FlowKind::Fallthrough,
                        vec![write_fp_reg(rd, src_bits, read_fp_reg(rn, src_bits))],
                        false,
                    );
                }
                1 => {
                    let call_e = Expr::Call {
                        target: CallTarget::Direct {
                            addr: 0,
                            name: Some(if src_bits == 64 { "fabs".into() } else { "fabsf".into() }),
                        },
                        args: vec![read_fp_reg(rn, src_bits)],
                        ret_bits: src_bits,
                    };
                    return make(
                        "fabs",
                        format!("{}, {}", fp_reg_name(rd, src_bits), fp_reg_name(rn, src_bits)),
                        FlowKind::Fallthrough,
                        vec![write_fp_reg(rd, src_bits, call_e)],
                        false,
                    );
                }
                2 => {
                    let neg_e = Expr::Unary {
                        op: UnOp::Neg,
                        expr: Box::new(read_fp_reg(rn, src_bits)),
                        bits: src_bits,
                    };
                    return make(
                        "fneg",
                        format!("{}, {}", fp_reg_name(rd, src_bits), fp_reg_name(rn, src_bits)),
                        FlowKind::Fallthrough,
                        vec![write_fp_reg(rd, src_bits, neg_e)],
                        false,
                    );
                }
                3 => {
                    let call_e = Expr::Call {
                        target: CallTarget::Direct {
                            addr: 0,
                            name: Some(if src_bits == 64 { "sqrt".into() } else { "sqrtf".into() }),
                        },
                        args: vec![read_fp_reg(rn, src_bits)],
                        ret_bits: src_bits,
                    };
                    return make(
                        "fsqrt",
                        format!("{}, {}", fp_reg_name(rd, src_bits), fp_reg_name(rn, src_bits)),
                        FlowKind::Fallthrough,
                        vec![write_fp_reg(rd, src_bits, call_e)],
                        false,
                    );
                }
                4 | 5 => {
                    let dst_bits = if opc == 5 { 64 } else { 32 };
                    let cast_e = Expr::Cast {
                        expr: Box::new(read_fp_reg(rn, src_bits)),
                        ty: CType::Float { bits: dst_bits },
                        is_sext: true,
                    };
                    return make(
                        "fcvt",
                        format!("{}, {}", fp_reg_name(rd, dst_bits), fp_reg_name(rn, src_bits)),
                        FlowKind::Fallthrough,
                        vec![write_fp_reg(rd, dst_bits, cast_e)],
                        false,
                    );
                }
                _ => {}
            }
        }
    }

    // FP <-> Int conversions & moves: SCVTF / UCVTF / FCVTZS / FCVTZU / FMOV (GPR <-> FP)
    if (w & 0x7F20_FC00) == 0x1E20_0000 {
        let sf = (w >> 31) != 0;
        let int_bits = if sf { 64 } else { 32 };
        let ftype = (w >> 22) & 3;
        let rmode = (w >> 19) & 3;
        let opcode = (w >> 16) & 7;
        let rn = ((w >> 5) & 0x1F) as u16;
        let rd = (w & 0x1F) as u16;
        if ftype <= 1 {
            let fp_bits = if ftype == 1 { 64 } else { 32 };
            match (rmode, opcode) {
                (0, 2) | (0, 3) => {
                    let signed = opcode == 2;
                    let cast_e = Expr::Cast {
                        expr: Box::new(read_reg(rn, int_bits, false)),
                        ty: CType::Float { bits: fp_bits },
                        is_sext: signed,
                    };
                    return make(
                        if signed { "scvtf" } else { "ucvtf" },
                        format!("{}, {}", fp_reg_name(rd, fp_bits), reg_name(rn, sf, false)),
                        FlowKind::Fallthrough,
                        vec![write_fp_reg(rd, fp_bits, cast_e)],
                        false,
                    );
                }
                (3, 0) | (3, 1) => {
                    let signed = opcode == 0;
                    let cast_e = Expr::Cast {
                        expr: Box::new(read_fp_reg(rn, fp_bits)),
                        ty: CType::Int {
                            bits: int_bits,
                            signed,
                        },
                        is_sext: signed,
                    };
                    let ir = write_reg_opt(rd, int_bits, false, cast_e).into_iter().collect();
                    return make(
                        if signed { "fcvtzs" } else { "fcvtzu" },
                        format!("{}, {}", reg_name(rd, sf, false), fp_reg_name(rn, fp_bits)),
                        FlowKind::Fallthrough,
                        ir,
                        false,
                    );
                }
                (0, 6) => {
                    let ir = write_reg_opt(rd, int_bits, false, read_fp_reg(rn, fp_bits))
                        .into_iter()
                        .collect();
                    return make(
                        "fmov",
                        format!("{}, {}", reg_name(rd, sf, false), fp_reg_name(rn, fp_bits)),
                        FlowKind::Fallthrough,
                        ir,
                        false,
                    );
                }
                (0, 7) => {
                    let val = if rn == 31 {
                        Expr::FloatLit {
                            value: 0.0,
                            bits: fp_bits,
                        }
                    } else {
                        read_reg(rn, int_bits, false)
                    };
                    return make(
                        "fmov",
                        format!("{}, {}", fp_reg_name(rd, fp_bits), reg_name(rn, sf, false)),
                        FlowKind::Fallthrough,
                        vec![write_fp_reg(rd, fp_bits, val)],
                        false,
                    );
                }
                _ => {}
            }
        }
    }

    // PC-relative FP literal load: LDR Sd/Dd, label
    if (w & 0x3F00_0000) == 0x1C00_0000 {
        let opc = (w >> 30) & 3;
        if opc <= 1 {
            let bits = if opc == 1 { 64 } else { 32 };
            let imm19 = sign_extend(((w >> 5) & 0x7FFFF) as u64, 19) << 2;
            let target = (addr as i64).wrapping_add(imm19) as u64;
            let rt = (w & 0x1F) as u16;
            let val = if bits == 64 {
                image
                    .read_bytes(target, 8)
                    .map(|b| Expr::FloatLit {
                        value: f64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]),
                        bits: 64,
                    })
                    .unwrap_or_else(|| Expr::Load {
                        addr: Box::new(Expr::int(target as i64, 64)),
                        bits: 64,
                        signed: true,
                    })
            } else {
                image
                    .read_bytes(target, 4)
                    .map(|b| Expr::FloatLit {
                        value: f32::from_le_bytes([b[0], b[1], b[2], b[3]]) as f64,
                        bits: 32,
                    })
                    .unwrap_or_else(|| Expr::Load {
                        addr: Box::new(Expr::int(target as i64, 64)),
                        bits: 32,
                        signed: true,
                    })
            };
            return make(
                "ldr",
                format!("{}, {target:#x}", fp_reg_name(rt, bits)),
                FlowKind::Fallthrough,
                vec![write_fp_reg(rt, bits, val)],
                false,
            );
        }
    }

    // FP Load/Store Pair: STP / LDP (SIMD&FP, bit26 == 1)
    if (w & 0x3E00_0000) == 0x2C00_0000 {
        let opc = (w >> 30) & 3;
        if opc <= 1 {
            let bits = if opc == 1 { 64 } else { 32 };
            let scale = if opc == 1 { 8i64 } else { 4i64 };
            let mode = (w >> 23) & 3;
            let is_load = ((w >> 22) & 1) != 0;
            let imm7 = sign_extend(((w >> 15) & 0x7F) as u64, 7) * scale;
            let rt2 = ((w >> 10) & 0x1F) as u16;
            let rn = ((w >> 5) & 0x1F) as u16;
            let rt = (w & 0x1F) as u16;
            let base = read_reg(rn, 64, true);
            let addr1 = if mode == 1 || imm7 == 0 {
                base.clone()
            } else {
                Expr::Binary {
                    op: BinOp::Add,
                    lhs: Box::new(base.clone()),
                    rhs: Box::new(Expr::int(imm7, 64)),
                    bits: 64,
                }
            };
            let addr2 = Expr::Binary {
                op: BinOp::Add,
                lhs: Box::new(addr1.clone()),
                rhs: Box::new(Expr::int(scale, 64)),
                bits: 64,
            };
            let mut ir = Vec::new();
            if mode == 3 && imm7 != 0 {
                ir.push(IrStmt::Assign {
                    dst: VarId::Reg(rn),
                    bits: 64,
                    value: addr1.clone(),
                });
            }
            if is_load {
                ir.push(write_fp_reg(
                    rt,
                    bits,
                    Expr::Load {
                        addr: Box::new(addr1),
                        bits,
                        signed: true,
                    },
                ));
                ir.push(write_fp_reg(
                    rt2,
                    bits,
                    Expr::Load {
                        addr: Box::new(addr2),
                        bits,
                        signed: true,
                    },
                ));
            } else {
                ir.push(IrStmt::Store {
                    addr: addr1,
                    bits,
                    value: read_fp_reg(rt, bits),
                });
                ir.push(IrStmt::Store {
                    addr: addr2,
                    bits,
                    value: read_fp_reg(rt2, bits),
                });
            }
            if mode == 1 && imm7 != 0 {
                ir.push(IrStmt::Assign {
                    dst: VarId::Reg(rn),
                    bits: 64,
                    value: Expr::Binary {
                        op: BinOp::Add,
                        lhs: Box::new(base),
                        rhs: Box::new(Expr::int(imm7, 64)),
                        bits: 64,
                    },
                });
            }
            let mem_str = match mode {
                3 => format!("[{}, #{imm7}]!", reg_name(rn, true, true)),
                1 => format!("[{}], #{imm7}", reg_name(rn, true, true)),
                _ => format!("[{}, #{imm7}]", reg_name(rn, true, true)),
            };
            return make(
                if is_load { "ldp" } else { "stp" },
                format!(
                    "{}, {}, {mem_str}",
                    fp_reg_name(rt, bits),
                    fp_reg_name(rt2, bits)
                ),
                FlowKind::Fallthrough,
                ir,
                false,
            );
        }
    }

    // FP Load/Store Single Register (SIMD&FP, bit26 == 1: 0x3C / 0x3D)
    if (w & 0x3E00_0000) == 0x3C00_0000 {
        let size = (w >> 30) & 3;
        let opc = (w >> 22) & 3;
        if (size == 2 || size == 3) && opc <= 1 {
            let is_load = opc == 1;
            let mem_bits: u8 = if size == 3 { 64 } else { 32 };
            let scale = if size == 3 { 8u64 } else { 4u64 };
            let is_unsigned_off = ((w >> 24) & 1) != 0;
            let is_reg_off = !is_unsigned_off && ((w >> 21) & 1) != 0 && ((w >> 10) & 3) == 2;
            let rn = ((w >> 5) & 0x1F) as u16;
            let rt = (w & 0x1F) as u16;
            let base = read_reg(rn, 64, true);
            let mut ir = Vec::new();
            let (eff_addr, mem_str, post_update) = if is_unsigned_off {
                let imm12 = (((w >> 10) & 0xFFF) as u64) * scale;
                let a = if imm12 == 0 {
                    base.clone()
                } else {
                    Expr::Binary {
                        op: BinOp::Add,
                        lhs: Box::new(base.clone()),
                        rhs: Box::new(Expr::int(imm12 as i64, 64)),
                        bits: 64,
                    }
                };
                let s = if imm12 == 0 {
                    format!("[{}]", reg_name(rn, true, true))
                } else {
                    format!("[{}, #{imm12:#x}]", reg_name(rn, true, true))
                };
                (a, s, None)
            } else if is_reg_off {
                let rm = ((w >> 16) & 0x1F) as u16;
                let opt = (w >> 13) & 7;
                let s_bit = ((w >> 12) & 1) != 0;
                let shift = if s_bit { size } else { 0 };
                let idx_raw = read_reg(rm, if (opt & 1) != 0 { 64 } else { 32 }, false);
                let idx_ext = if (opt & 1) == 0 {
                    Expr::Cast {
                        expr: Box::new(idx_raw),
                        ty: CType::Int {
                            bits: 64,
                            signed: (opt & 4) != 0,
                        },
                        is_sext: (opt & 4) != 0,
                    }
                } else {
                    idx_raw
                };
                let offset_expr = if shift > 0 {
                    Expr::Binary {
                        op: BinOp::Mul,
                        lhs: Box::new(idx_ext),
                        rhs: Box::new(Expr::int(1i64 << shift, 64)),
                        bits: 64,
                    }
                } else {
                    idx_ext
                };
                let a = Expr::Binary {
                    op: BinOp::Add,
                    lhs: Box::new(base.clone()),
                    rhs: Box::new(offset_expr),
                    bits: 64,
                };
                let s = format!(
                    "[{}, {}, lsl #{shift}]",
                    reg_name(rn, true, true),
                    reg_name(rm, (opt & 1) != 0, false)
                );
                (a, s, None)
            } else {
                let imm9 = sign_extend(((w >> 12) & 0x1FF) as u64, 9);
                let idx_mode = (w >> 10) & 3;
                let a = if idx_mode == 1 || imm9 == 0 {
                    base.clone()
                } else {
                    Expr::Binary {
                        op: BinOp::Add,
                        lhs: Box::new(base.clone()),
                        rhs: Box::new(Expr::int(imm9, 64)),
                        bits: 64,
                    }
                };
                if idx_mode == 3 && imm9 != 0 {
                    ir.push(IrStmt::Assign {
                        dst: VarId::Reg(rn),
                        bits: 64,
                        value: a.clone(),
                    });
                }
                let post = if idx_mode == 1 && imm9 != 0 {
                    Some(Expr::Binary {
                        op: BinOp::Add,
                        lhs: Box::new(base.clone()),
                        rhs: Box::new(Expr::int(imm9, 64)),
                        bits: 64,
                    })
                } else {
                    None
                };
                let s = match idx_mode {
                    3 => format!("[{}, #{imm9}]!", reg_name(rn, true, true)),
                    1 => format!("[{}], #{imm9}", reg_name(rn, true, true)),
                    _ => format!("[{}, #{imm9}]", reg_name(rn, true, true)),
                };
                (a, s, post)
            };

            if is_load {
                ir.push(write_fp_reg(
                    rt,
                    mem_bits,
                    Expr::Load {
                        addr: Box::new(eff_addr),
                        bits: mem_bits,
                        signed: true,
                    },
                ));
            } else {
                ir.push(IrStmt::Store {
                    addr: eff_addr,
                    bits: mem_bits,
                    value: read_fp_reg(rt, mem_bits),
                });
            }
            if let Some(new_base) = post_update {
                ir.push(IrStmt::Assign {
                    dst: VarId::Reg(rn),
                    bits: 64,
                    value: new_base,
                });
            }
            let mnem = if !is_unsigned_off && !is_reg_off && ((w >> 10) & 3) == 0 {
                if is_load { "ldur" } else { "stur" }
            } else if is_load {
                "ldr"
            } else {
                "str"
            };
            return make(
                mnem,
                format!("{}, {mem_str}", fp_reg_name(rt, mem_bits)),
                FlowKind::Fallthrough,
                ir,
                false,
            );
        }
    }

    // Load/Store Pair: STP / LDP (integer, bits[29:27] == 101, bit26 == 0)
    if (w & 0x3E00_0000) == 0x2800_0000 {
        let opc = (w >> 30) & 3;
        let is64 = opc >= 2;
        let bits = if is64 { 64 } else { 32 };
        let scale = if is64 { 8i64 } else { 4i64 };
        let mode = (w >> 23) & 3; // 1=post-idx, 2=signed-off, 3=pre-idx
        let is_load = ((w >> 22) & 1) != 0;
        let imm7 = sign_extend(((w >> 15) & 0x7F) as u64, 7) * scale;
        let rt2 = ((w >> 10) & 0x1F) as u16;
        let rn = ((w >> 5) & 0x1F) as u16;
        let rt = (w & 0x1F) as u16;

        let base = read_reg(rn, 64, true);
        let addr1 = if mode == 1 || imm7 == 0 {
            base.clone()
        } else {
            Expr::Binary {
                op: BinOp::Add,
                lhs: Box::new(base.clone()),
                rhs: Box::new(Expr::int(imm7, 64)),
                bits: 64,
            }
        };
        let addr2 = Expr::Binary {
            op: BinOp::Add,
            lhs: Box::new(addr1.clone()),
            rhs: Box::new(Expr::int(scale, 64)),
            bits: 64,
        };
        let mut ir = Vec::new();
        if mode == 3 && imm7 != 0 {
            ir.push(IrStmt::Assign {
                dst: VarId::Reg(rn),
                bits: 64,
                value: addr1.clone(),
            });
        }
        if is_load {
            if let Some(st) = write_reg_opt(
                rt,
                bits,
                false,
                Expr::Load {
                    addr: Box::new(addr1),
                    bits,
                    signed: true,
                },
            ) {
                ir.push(st);
            }
            if let Some(st) = write_reg_opt(
                rt2,
                bits,
                false,
                Expr::Load {
                    addr: Box::new(addr2),
                    bits,
                    signed: true,
                },
            ) {
                ir.push(st);
            }
        } else {
            ir.push(IrStmt::Store {
                addr: addr1,
                bits,
                value: read_reg(rt, bits, false),
            });
            ir.push(IrStmt::Store {
                addr: addr2,
                bits,
                value: read_reg(rt2, bits, false),
            });
        }
        if mode == 1 && imm7 != 0 {
            ir.push(IrStmt::Assign {
                dst: VarId::Reg(rn),
                bits: 64,
                value: Expr::Binary {
                    op: BinOp::Add,
                    lhs: Box::new(base),
                    rhs: Box::new(Expr::int(imm7, 64)),
                    bits: 64,
                },
            });
        }
        let mnem = if is_load { "ldp" } else { "stp" };
        let mem_str = match mode {
            3 => format!("[{}, #{imm7}]!", reg_name(rn, true, true)),
            1 => format!("[{}], #{imm7}", reg_name(rn, true, true)),
            _ => format!("[{}, #{imm7}]", reg_name(rn, true, true)),
        };
        return make(
            mnem,
            format!(
                "{}, {}, {mem_str}",
                reg_name(rt, is64, false),
                reg_name(rt2, is64, false)
            ),
            FlowKind::Fallthrough,
            ir,
            false,
        );
    }

    // Load/Store Single Register (integer, bit26 == 0: 0x38 / 0x39)
    if (w & 0x3E00_0000) == 0x3800_0000 {
        let size = (w >> 30) & 3;
        let opc = (w >> 22) & 3;
        let mem_bits: u8 = 8u8 << size;
        let scale = 1u64 << size;
        let is_unsigned_off = ((w >> 24) & 1) != 0;
        let is_reg_off = !is_unsigned_off && ((w >> 21) & 1) != 0 && ((w >> 10) & 3) == 2;
        let rn = ((w >> 5) & 0x1F) as u16;
        let rt = (w & 0x1F) as u16;

        let (is_load, is_signed, dst_bits) = match (size, opc) {
            (_, 0) => (false, true, mem_bits.max(32)),
            (0 | 1, 1) => (true, false, mem_bits.max(32)), // LDRB / LDRH zero-extend (unsigned)
            (_, 1) => (true, true, mem_bits.max(32)),      // LDR Wt / Xt (signed by default in C)
            (2, 2) => (true, true, 64),                    // LDRSW
            (_, 2) => (true, true, 64),
            (_, 3) => (true, true, 32),
            _ => (true, false, 64),
        };
        let is64_rt = dst_bits == 64;

        let base = read_reg(rn, 64, true);
        let mut ir = Vec::new();
        let (eff_addr, mem_str, post_update) = if is_unsigned_off {
            let imm12 = (((w >> 10) & 0xFFF) as u64) * scale;
            let a = if imm12 == 0 {
                base.clone()
            } else {
                Expr::Binary {
                    op: BinOp::Add,
                    lhs: Box::new(base.clone()),
                    rhs: Box::new(Expr::int(imm12 as i64, 64)),
                    bits: 64,
                }
            };
            let s = if imm12 == 0 {
                format!("[{}]", reg_name(rn, true, true))
            } else {
                format!("[{}, #{imm12:#x}]", reg_name(rn, true, true))
            };
            (a, s, None)
        } else if is_reg_off {
            let rm = ((w >> 16) & 0x1F) as u16;
            let opt = (w >> 13) & 7;
            let s_bit = ((w >> 12) & 1) != 0;
            let shift = if s_bit { size } else { 0 };
            let idx_raw = read_reg(rm, if (opt & 1) != 0 { 64 } else { 32 }, false);
            let idx_ext = if (opt & 1) == 0 {
                Expr::Cast {
                    expr: Box::new(idx_raw),
                    ty: CType::Int {
                        bits: 64,
                        signed: (opt & 4) != 0,
                    },
                    is_sext: (opt & 4) != 0,
                }
            } else {
                idx_raw
            };
            let offset_expr = if shift > 0 {
                Expr::Binary {
                    op: BinOp::Mul,
                    lhs: Box::new(idx_ext),
                    rhs: Box::new(Expr::int(1i64 << shift, 64)),
                    bits: 64,
                }
            } else {
                idx_ext
            };
            let a = Expr::Binary {
                op: BinOp::Add,
                lhs: Box::new(base.clone()),
                rhs: Box::new(offset_expr),
                bits: 64,
            };
            let s = format!(
                "[{}, {}, lsl #{shift}]",
                reg_name(rn, true, true),
                reg_name(rm, (opt & 1) != 0, false)
            );
            (a, s, None)
        } else {
            let imm9 = sign_extend(((w >> 12) & 0x1FF) as u64, 9);
            let idx_mode = (w >> 10) & 3; // 0=unscaled, 1=post, 3=pre
            let a = if idx_mode == 1 || imm9 == 0 {
                base.clone()
            } else {
                Expr::Binary {
                    op: BinOp::Add,
                    lhs: Box::new(base.clone()),
                    rhs: Box::new(Expr::int(imm9, 64)),
                    bits: 64,
                }
            };
            if idx_mode == 3 && imm9 != 0 {
                ir.push(IrStmt::Assign {
                    dst: VarId::Reg(rn),
                    bits: 64,
                    value: a.clone(),
                });
            }
            let post = if idx_mode == 1 && imm9 != 0 {
                Some(Expr::Binary {
                    op: BinOp::Add,
                    lhs: Box::new(base.clone()),
                    rhs: Box::new(Expr::int(imm9, 64)),
                    bits: 64,
                })
            } else {
                None
            };
            let s = match idx_mode {
                3 => format!("[{}, #{imm9}]!", reg_name(rn, true, true)),
                1 => format!("[{}], #{imm9}", reg_name(rn, true, true)),
                _ => format!("[{}, #{imm9}]", reg_name(rn, true, true)),
            };
            (a, s, post)
        };

        let mnem = match (is_load, is_signed, mem_bits) {
            (false, _, 8) => "strb",
            (false, _, 16) => "strh",
            (false, _, _) => "str",
            (true, false, 8) => "ldrb",
            (true, false, 16) => "ldrh",
            (true, true, 8) => "ldrsb",
            (true, true, 16) => "ldrsh",
            (true, true, 32) => "ldrsw",
            (true, _, _) => "ldr",
        };

        if is_load {
            let load_e = Expr::Load {
                addr: Box::new(eff_addr),
                bits: mem_bits,
                signed: is_signed,
            };
            let val = if mem_bits < dst_bits {
                Expr::Cast {
                    expr: Box::new(load_e),
                    ty: CType::Int {
                        bits: dst_bits,
                        signed: is_signed,
                    },
                    is_sext: is_signed,
                }
            } else {
                load_e
            };
            if let Some(st) = write_reg_opt(rt, dst_bits, false, val) {
                ir.push(st);
            }
        } else {
            ir.push(IrStmt::Store {
                addr: eff_addr,
                bits: mem_bits,
                value: read_reg(rt, mem_bits, false),
            });
        }
        if let Some(new_base) = post_update {
            ir.push(IrStmt::Assign {
                dst: VarId::Reg(rn),
                bits: 64,
                value: new_base,
            });
        }

        let _ = ARM64_SP;
        return make(
            mnem,
            format!("{}, {mem_str}", reg_name(rt, is64_rt, false)),
            FlowKind::Fallthrough,
            ir,
            false,
        );
    }

    make(
        ".word",
        format!("{w:#010x}"),
        FlowKind::Fallthrough,
        vec![],
        false,
    )
}

fn apply_shift(expr: Expr, shift_type: u32, amount: u32, bits: u8) -> Expr {
    if amount == 0 {
        return expr;
    }
    let op = match shift_type {
        0 => BinOp::Shl,
        1 => BinOp::Shr,
        2 => BinOp::Sar,
        _ => return expr,
    };
    Expr::Binary {
        op,
        lhs: Box::new(expr),
        rhs: Box::new(Expr::int(amount as i64, 8)),
        bits,
    }
}
