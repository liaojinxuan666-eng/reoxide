use crate::arch::{DecodedInsn, FlowKind};
use crate::error::Result;
use crate::ir::abi::{RV_F0, RV_RA, RV_SP, RV_ZERO};
use crate::ir::{BinOp, CallTarget, CType, CmpOp, Expr, IrStmt, UnOp, VarId};
use crate::loader::BinaryImage;

const RV_REGS: [&str; 32] = [
    "zero", "ra", "sp", "gp", "tp", "t0", "t1", "t2", "s0", "s1", "a0", "a1", "a2", "a3", "a4",
    "a5", "a6", "a7", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11", "t3", "t4",
    "t5", "t6",
];

const RV_FREGS: [&str; 32] = [
    "ft0", "ft1", "ft2", "ft3", "ft4", "ft5", "ft6", "ft7", "fs0", "fs1", "fa0", "fa1", "fa2",
    "fa3", "fa4", "fa5", "fa6", "fa7", "fs2", "fs3", "fs4", "fs5", "fs6", "fs7", "fs8", "fs9",
    "fs10", "fs11", "ft8", "ft9", "ft10", "ft11",
];

fn reg_name(r: u16) -> &'static str {
    RV_REGS[(r as usize) & 31]
}

fn freg_name(r: u16) -> &'static str {
    RV_FREGS[(r as usize) & 31]
}

fn read_reg(r: u16, bits: u8) -> Expr {
    if r == RV_ZERO {
        Expr::int(0, bits)
    } else {
        Expr::var(VarId::Reg(r), bits)
    }
}

fn read_freg(r: u16, bits: u8) -> Expr {
    Expr::var(VarId::Reg(RV_F0 + r), bits)
}

fn write_freg(r: u16, bits: u8, value: Expr) -> Vec<IrStmt> {
    vec![IrStmt::Assign {
        dst: VarId::Reg(RV_F0 + r),
        bits,
        value,
    }]
}

fn write_reg_opt(r: u16, bits: u8, value: Expr) -> Vec<IrStmt> {
    if r == RV_ZERO {
        vec![]
    } else {
        vec![IrStmt::Assign {
            dst: VarId::Reg(r),
            bits,
            value,
        }]
    }
}

fn sign_ext(val: u32, bits: u32) -> i64 {
    let shift = 32 - bits;
    (((val << shift) as i32) >> shift) as i64
}

pub fn disassemble(image: &BinaryImage, base_addr: u64, code: &[u8]) -> Result<Vec<DecodedInsn>> {
    let mut out = Vec::new();
    let mut off = 0usize;
    while off < code.len() {
        let addr = base_addr + off as u64;
        if off + 2 > code.len() {
            break;
        }
        let half = u16::from_le_bytes([code[off], code[off + 1]]);
        if (half & 0x3) != 0x3 {
            // 16-bit RVC compressed instruction
            out.push(decode_rvc(image, addr, half, &code[off..off + 2]));
            off += 2;
        } else if off + 4 <= code.len() {
            let word =
                u32::from_le_bytes([code[off], code[off + 1], code[off + 2], code[off + 3]]);
            out.push(decode_rv32(image, addr, word, &code[off..off + 4]));
            off += 4;
        } else {
            break;
        }
    }
    Ok(out)
}

fn decode_rv32(image: &BinaryImage, addr: u64, w: u32, raw: &[u8]) -> DecodedInsn {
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

    let opcode = w & 0x7F;
    let rd = ((w >> 7) & 0x1F) as u16;
    let funct3 = (w >> 12) & 0x7;
    let rs1 = ((w >> 15) & 0x1F) as u16;
    let rs2 = ((w >> 20) & 0x1F) as u16;
    let funct7 = (w >> 25) & 0x7F;

    match opcode {
        // LUI
        0x37 => {
            let imm = (w & 0xFFFF_F000) as i32 as i64;
            let ir = write_reg_opt(rd, 64, Expr::int(imm, 64));
            make(
                "lui",
                format!("{}, {:#x}", reg_name(rd), (w >> 12) & 0xFFFFF),
                FlowKind::Fallthrough,
                ir,
                false,
            )
        }
        // AUIPC
        0x17 => {
            let imm = (w & 0xFFFF_F000) as i32 as i64;
            let mut target = (addr as i64).wrapping_add(imm) as u64;
            let mut val = Expr::int(target as i64, 64);
            if let Some(rel) = image.relocation_at(addr) {
                if let Some(ta) = rel.target_addr {
                    target = ta;
                    if let Some(s) = image.read_cstring(ta) {
                        val = Expr::StringLit(s);
                    } else {
                        val = Expr::int(ta as i64, 64);
                    }
                } else {
                    val = Expr::GlobalSym {
                        name: rel.symbol_name.clone(),
                        addr: 0,
                    };
                }
            } else if let Some(s) = image.read_cstring(target) {
                val = Expr::StringLit(s);
            }
            let ir = write_reg_opt(rd, 64, val);
            make(
                "auipc",
                format!("{}, {target:#x}", reg_name(rd)),
                FlowKind::Fallthrough,
                ir,
                false,
            )
        }
        // JAL
        0x6F => {
            let b20 = (w >> 31) & 1;
            let b10_1 = (w >> 21) & 0x3FF;
            let b11 = (w >> 20) & 1;
            let b19_12 = (w >> 12) & 0xFF;
            let imm_u = (b20 << 20) | (b19_12 << 12) | (b11 << 11) | (b10_1 << 1);
            let imm = sign_ext(imm_u, 21);
            let mut target = (addr as i64).wrapping_add(imm) as u64;
            let mut sym_name = image.symbol_at(target).map(|s| s.name.clone());
            if let Some(rel) = image.relocation_at(addr) {
                sym_name = Some(rel.symbol_name.clone());
                if let Some(ta) = rel.target_addr {
                    target = ta;
                }
            }
            if rd == RV_ZERO {
                make(
                    "j",
                    format!("{target:#x}"),
                    FlowKind::Jump(target),
                    vec![],
                    false,
                )
            } else {
                let op_str = match &sym_name {
                    Some(n) => format!("{target:#x} <{n}>"),
                    None => format!("{target:#x}"),
                };
                make(
                    "call",
                    op_str,
                    FlowKind::Call,
                    vec![IrStmt::CallStmt {
                        target: CallTarget::Direct {
                            addr: target,
                            name: sym_name,
                        },
                        args: vec![],
                        ret_dst: Some((VarId::Reg(10), 64)),
                    }],
                    false,
                )
            }
        }
        // JALR
        0x67 => {
            let imm = sign_ext(w >> 20, 12);
            if rd == RV_ZERO && rs1 == RV_RA && imm == 0 {
                return make("ret", String::new(), FlowKind::Return, vec![], false);
            }
            let target_expr = if imm == 0 {
                read_reg(rs1, 64)
            } else {
                Expr::Binary {
                    op: BinOp::Add,
                    lhs: Box::new(read_reg(rs1, 64)),
                    rhs: Box::new(Expr::int(imm, 64)),
                    bits: 64,
                }
            };
            if rd == RV_ZERO {
                make(
                    "jr",
                    reg_name(rs1).to_string(),
                    FlowKind::IndirectJump(target_expr),
                    vec![],
                    false,
                )
            } else {
                make(
                    "jalr",
                    format!("{}, {imm}({})", reg_name(rd), reg_name(rs1)),
                    FlowKind::Call,
                    vec![IrStmt::CallStmt {
                        target: CallTarget::Indirect(Box::new(target_expr)),
                        args: vec![],
                        ret_dst: Some((VarId::Reg(10), 64)),
                    }],
                    false,
                )
            }
        }
        // BRANCH
        0x63 => {
            let b12 = (w >> 31) & 1;
            let b10_5 = (w >> 25) & 0x3F;
            let b4_1 = (w >> 8) & 0xF;
            let b11 = (w >> 7) & 1;
            let imm_u = (b12 << 12) | (b11 << 11) | (b10_5 << 5) | (b4_1 << 1);
            let imm = sign_ext(imm_u, 13);
            let mut target = (addr as i64).wrapping_add(imm) as u64;
            if let Some(rel) = image.relocation_at(addr) {
                if let Some(ta) = rel.target_addr {
                    target = ta;
                }
            }
            let (mnem, cmp_op) = match funct3 {
                0 => ("beq", CmpOp::Eq),
                1 => ("bne", CmpOp::Ne),
                4 => ("blt", CmpOp::SLt),
                5 => ("bge", CmpOp::SGe),
                6 => ("bltu", CmpOp::ULt),
                7 => ("bgeu", CmpOp::UGe),
                _ => ("b?", CmpOp::Eq),
            };
            let cond = Expr::Compare {
                op: cmp_op,
                lhs: Box::new(read_reg(rs1, 64)),
                rhs: Box::new(read_reg(rs2, 64)),
            };
            make(
                mnem,
                format!("{}, {}, {target:#x}", reg_name(rs1), reg_name(rs2)),
                FlowKind::CondBranch { target, cond },
                vec![],
                false,
            )
        }
        // LOAD
        0x03 => {
            let imm = sign_ext(w >> 20, 12);
            let (mnem, mem_bits, signed) = match funct3 {
                0 => ("lb", 8, true),
                1 => ("lh", 16, true),
                2 => ("lw", 32, true),
                3 => ("ld", 64, true),
                4 => ("lbu", 8, false),
                5 => ("lhu", 16, false),
                6 => ("lwu", 32, false),
                _ => ("ld", 64, true),
            };
            let eff = offset_expr(read_reg(rs1, 64), imm);
            let load = Expr::Load {
                addr: Box::new(eff),
                bits: mem_bits,
                signed,
            };
            let val = if mem_bits < 64 {
                Expr::Cast {
                    expr: Box::new(load),
                    ty: CType::Int {
                        bits: if mem_bits == 32 { 32 } else { 64 },
                        signed,
                    },
                    is_sext: signed,
                }
            } else {
                load
            };
            let ir = write_reg_opt(rd, mem_bits.max(32), val);
            make(
                mnem,
                format!("{}, {imm}({})", reg_name(rd), reg_name(rs1)),
                FlowKind::Fallthrough,
                ir,
                false,
            )
        }
        // STORE
        0x23 => {
            let imm_u = ((w >> 25) << 5) | ((w >> 7) & 0x1F);
            let imm = sign_ext(imm_u, 12);
            let (mnem, mem_bits) = match funct3 {
                0 => ("sb", 8),
                1 => ("sh", 16),
                2 => ("sw", 32),
                3 => ("sd", 64),
                _ => ("sd", 64),
            };
            let eff = offset_expr(read_reg(rs1, 64), imm);
            let stmt = IrStmt::Store {
                addr: eff,
                bits: mem_bits,
                value: read_reg(rs2, mem_bits),
            };
            make(
                mnem,
                format!("{}, {imm}({})", reg_name(rs2), reg_name(rs1)),
                FlowKind::Fallthrough,
                vec![stmt],
                false,
            )
        }
        // OP-IMM (64-bit) and OP-IMM-32 (32-bit W)
        0x13 | 0x1B => {
            let is_w = opcode == 0x1B;
            let bits = if is_w { 32 } else { 64 };
            let imm = sign_ext(w >> 20, 12);
            if opcode == 0x13 && funct3 == 0 && rd == 0 && rs1 == 0 && imm == 0 {
                return make("nop", String::new(), FlowKind::Fallthrough, vec![], true);
            }
            if funct3 == 0 && rs1 == RV_ZERO {
                let ir = write_reg_opt(rd, bits, Expr::int(imm, bits));
                return make(
                    "li",
                    format!("{}, {imm}", reg_name(rd)),
                    FlowKind::Fallthrough,
                    ir,
                    false,
                );
            }
            if funct3 == 0 && imm == 0 {
                let val = if is_w {
                    Expr::Cast {
                        expr: Box::new(read_reg(rs1, 32)),
                        ty: CType::i64(),
                        is_sext: true,
                    }
                } else {
                    read_reg(rs1, 64)
                };
                let ir = write_reg_opt(rd, bits, val);
                return make(
                    if is_w { "sext.w" } else { "mv" },
                    format!("{}, {}", reg_name(rd), reg_name(rs1)),
                    FlowKind::Fallthrough,
                    ir,
                    false,
                );
            }
            let shamt = ((w >> 20) & (if is_w { 0x1F } else { 0x3F })) as i64;
            let (mnem, val) = match funct3 {
                0 => (
                    if is_w { "addiw" } else { "addi" },
                    Expr::Binary {
                        op: BinOp::Add,
                        lhs: Box::new(read_reg(rs1, bits)),
                        rhs: Box::new(Expr::int(imm, bits)),
                        bits,
                    },
                ),
                1 => (
                    if is_w { "slliw" } else { "slli" },
                    Expr::Binary {
                        op: BinOp::Shl,
                        lhs: Box::new(read_reg(rs1, bits)),
                        rhs: Box::new(Expr::int(shamt, 8)),
                        bits,
                    },
                ),
                2 => (
                    "slti",
                    Expr::Compare {
                        op: CmpOp::SLt,
                        lhs: Box::new(read_reg(rs1, 64)),
                        rhs: Box::new(Expr::int(imm, 64)),
                    },
                ),
                3 => (
                    "sltiu",
                    Expr::Compare {
                        op: CmpOp::ULt,
                        lhs: Box::new(read_reg(rs1, 64)),
                        rhs: Box::new(Expr::int(imm, 64)),
                    },
                ),
                4 => (
                    "xori",
                    Expr::Binary {
                        op: BinOp::BitXor,
                        lhs: Box::new(read_reg(rs1, 64)),
                        rhs: Box::new(Expr::int(imm, 64)),
                        bits: 64,
                    },
                ),
                5 => {
                    let is_arith = ((w >> 30) & 1) != 0;
                    let op = if is_arith { BinOp::Sar } else { BinOp::Shr };
                    let m = match (is_arith, is_w) {
                        (false, false) => "srli",
                        (false, true) => "srliw",
                        (true, false) => "srai",
                        (true, true) => "sraiw",
                    };
                    (
                        m,
                        Expr::Binary {
                            op,
                            lhs: Box::new(read_reg(rs1, bits)),
                            rhs: Box::new(Expr::int(shamt, 8)),
                            bits,
                        },
                    )
                }
                6 => (
                    "ori",
                    Expr::Binary {
                        op: BinOp::BitOr,
                        lhs: Box::new(read_reg(rs1, 64)),
                        rhs: Box::new(Expr::int(imm, 64)),
                        bits: 64,
                    },
                ),
                7 => (
                    "andi",
                    Expr::Binary {
                        op: BinOp::BitAnd,
                        lhs: Box::new(read_reg(rs1, 64)),
                        rhs: Box::new(Expr::int(imm, 64)),
                        bits: 64,
                    },
                ),
                _ => unreachable!(),
            };
            let ir = write_reg_opt(rd, bits, val);
            make(
                mnem,
                format!("{}, {}, {imm}", reg_name(rd), reg_name(rs1)),
                FlowKind::Fallthrough,
                ir,
                false,
            )
        }
        // OP (64-bit) and OP-32 (32-bit W) including M-extension
        0x33 | 0x3B => {
            let is_w = opcode == 0x3B;
            let bits = if is_w { 32 } else { 64 };
            let lhs = read_reg(rs1, bits);
            let rhs = read_reg(rs2, bits);
            let (mnem, val) = if funct7 == 1 {
                let (m, op) = match funct3 {
                    0 => (if is_w { "mulw" } else { "mul" }, BinOp::Mul),
                    4 => (if is_w { "divw" } else { "div" }, BinOp::SDiv),
                    5 => (if is_w { "divuw" } else { "divu" }, BinOp::UDiv),
                    6 => (if is_w { "remw" } else { "rem" }, BinOp::SRem),
                    7 => (if is_w { "remuw" } else { "remu" }, BinOp::URem),
                    _ => ("mul?", BinOp::Mul),
                };
                (
                    m,
                    Expr::Binary {
                        op,
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                        bits,
                    },
                )
            } else {
                let is_alt = funct7 == 0x20;
                match (funct3, is_alt) {
                    (0, false) => (
                        if is_w { "addw" } else { "add" },
                        Expr::Binary {
                            op: BinOp::Add,
                            lhs: Box::new(lhs),
                            rhs: Box::new(rhs),
                            bits,
                        },
                    ),
                    (0, true) => (
                        if is_w { "subw" } else { "sub" },
                        Expr::Binary {
                            op: BinOp::Sub,
                            lhs: Box::new(lhs),
                            rhs: Box::new(rhs),
                            bits,
                        },
                    ),
                    (1, _) => (
                        if is_w { "sllw" } else { "sll" },
                        Expr::Binary {
                            op: BinOp::Shl,
                            lhs: Box::new(lhs),
                            rhs: Box::new(rhs),
                            bits,
                        },
                    ),
                    (2, _) => (
                        "slt",
                        Expr::Compare {
                            op: CmpOp::SLt,
                            lhs: Box::new(lhs),
                            rhs: Box::new(rhs),
                        },
                    ),
                    (3, _) => (
                        "sltu",
                        Expr::Compare {
                            op: CmpOp::ULt,
                            lhs: Box::new(lhs),
                            rhs: Box::new(rhs),
                        },
                    ),
                    (4, _) => (
                        "xor",
                        Expr::Binary {
                            op: BinOp::BitXor,
                            lhs: Box::new(lhs),
                            rhs: Box::new(rhs),
                            bits,
                        },
                    ),
                    (5, false) => (
                        if is_w { "srlw" } else { "srl" },
                        Expr::Binary {
                            op: BinOp::Shr,
                            lhs: Box::new(lhs),
                            rhs: Box::new(rhs),
                            bits,
                        },
                    ),
                    (5, true) => (
                        if is_w { "sraw" } else { "sra" },
                        Expr::Binary {
                            op: BinOp::Sar,
                            lhs: Box::new(lhs),
                            rhs: Box::new(rhs),
                            bits,
                        },
                    ),
                    (6, _) => (
                        "or",
                        Expr::Binary {
                            op: BinOp::BitOr,
                            lhs: Box::new(lhs),
                            rhs: Box::new(rhs),
                            bits,
                        },
                    ),
                    (7, _) => (
                        "and",
                        Expr::Binary {
                            op: BinOp::BitAnd,
                            lhs: Box::new(lhs),
                            rhs: Box::new(rhs),
                            bits,
                        },
                    ),
                    _ => ("op?", lhs),
                }
            };
            let ir = write_reg_opt(rd, bits, val);
            make(
                mnem,
                format!("{}, {}, {}", reg_name(rd), reg_name(rs1), reg_name(rs2)),
                FlowKind::Fallthrough,
                ir,
                false,
            )
        }
        // LOAD-FP (FLW / FLD)
        0x07 => {
            let imm = sign_ext(w >> 20, 12);
            let (mnem, mem_bits) = match funct3 {
                2 => ("flw", 32),
                3 => ("fld", 64),
                _ => ("fld", 64),
            };
            let eff = offset_expr(read_reg(rs1, 64), imm);
            let ir = write_freg(
                rd,
                mem_bits,
                Expr::Load {
                    addr: Box::new(eff),
                    bits: mem_bits,
                    signed: true,
                },
            );
            make(
                mnem,
                format!("{}, {imm}({})", freg_name(rd), reg_name(rs1)),
                FlowKind::Fallthrough,
                ir,
                false,
            )
        }
        // STORE-FP (FSW / FSD)
        0x27 => {
            let imm_u = ((w >> 25) << 5) | ((w >> 7) & 0x1F);
            let imm = sign_ext(imm_u, 12);
            let (mnem, mem_bits) = match funct3 {
                2 => ("fsw", 32),
                3 => ("fsd", 64),
                _ => ("fsd", 64),
            };
            let eff = offset_expr(read_reg(rs1, 64), imm);
            make(
                mnem,
                format!("{}, {imm}({})", freg_name(rs2), reg_name(rs1)),
                FlowKind::Fallthrough,
                vec![IrStmt::Store {
                    addr: eff,
                    bits: mem_bits,
                    value: read_freg(rs2, mem_bits),
                }],
                false,
            )
        }
        // Fused Multiply-Add: FMADD / FMSUB / FNMSUB / FNMADD
        0x43 | 0x47 | 0x4B | 0x4F => {
            let fmt = (w >> 25) & 3;
            let bits = if fmt == 0 { 32 } else { 64 };
            let suf = if fmt == 0 { "s" } else { "d" };
            let rs3 = ((w >> 27) & 0x1F) as u16;
            let prod = Expr::Binary {
                op: BinOp::FMul,
                lhs: Box::new(read_freg(rs1, bits)),
                rhs: Box::new(read_freg(rs2, bits)),
                bits,
            };
            let acc = read_freg(rs3, bits);
            let (base_mnem, val) = match opcode {
                0x43 => (
                    "fmadd",
                    Expr::Binary {
                        op: BinOp::FAdd,
                        lhs: Box::new(acc),
                        rhs: Box::new(prod),
                        bits,
                    },
                ),
                0x47 => (
                    "fmsub",
                    Expr::Binary {
                        op: BinOp::FSub,
                        lhs: Box::new(prod),
                        rhs: Box::new(acc),
                        bits,
                    },
                ),
                0x4B => (
                    "fnmsub",
                    Expr::Binary {
                        op: BinOp::FSub,
                        lhs: Box::new(acc),
                        rhs: Box::new(prod),
                        bits,
                    },
                ),
                _ => (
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
            };
            let ir = write_freg(rd, bits, val);
            make(
                &format!("{base_mnem}.{suf}"),
                format!(
                    "{}, {}, {}, {}",
                    freg_name(rd),
                    freg_name(rs1),
                    freg_name(rs2),
                    freg_name(rs3)
                ),
                FlowKind::Fallthrough,
                ir,
                false,
            )
        }
        // OP-FP: FADD/FSUB/FMUL/FDIV/FSQRT/FSGNJ/FEQ/FLT/FLE/FCVT/FMV
        0x53 => {
            let fmt = funct7 & 3;
            let op5 = funct7 >> 2;
            let bits = if fmt == 0 { 32 } else { 64 };
            let suf = if fmt == 0 { "s" } else { "d" };
            match op5 {
                0x00..=0x03 => {
                    let (m, op) = match op5 {
                        0x00 => ("fadd", BinOp::FAdd),
                        0x01 => ("fsub", BinOp::FSub),
                        0x02 => ("fmul", BinOp::FMul),
                        _ => ("fdiv", BinOp::FDiv),
                    };
                    let val = Expr::Binary {
                        op,
                        lhs: Box::new(read_freg(rs1, bits)),
                        rhs: Box::new(read_freg(rs2, bits)),
                        bits,
                    };
                    make(
                        &format!("{m}.{suf}"),
                        format!("{}, {}, {}", freg_name(rd), freg_name(rs1), freg_name(rs2)),
                        FlowKind::Fallthrough,
                        write_freg(rd, bits, val),
                        false,
                    )
                }
                0x0B => {
                    let call_e = Expr::Call {
                        target: CallTarget::Direct {
                            addr: 0,
                            name: Some(if bits == 64 { "sqrt".into() } else { "sqrtf".into() }),
                        },
                        args: vec![read_freg(rs1, bits)],
                        ret_bits: bits,
                    };
                    make(
                        &format!("fsqrt.{suf}"),
                        format!("{}, {}", freg_name(rd), freg_name(rs1)),
                        FlowKind::Fallthrough,
                        write_freg(rd, bits, call_e),
                        false,
                    )
                }
                0x04 => {
                    // FSGNJ / FSGNJN / FSGNJX -> FMV / FNEG / FABS when rs1 == rs2
                    let (m, val) = match (funct3, rs1 == rs2) {
                        (0, true) => ("fmv", read_freg(rs1, bits)),
                        (1, true) => (
                            "fneg",
                            Expr::Unary {
                                op: UnOp::Neg,
                                expr: Box::new(read_freg(rs1, bits)),
                                bits,
                            },
                        ),
                        (2, true) => (
                            "fabs",
                            Expr::Call {
                                target: CallTarget::Direct {
                                    addr: 0,
                                    name: Some(if bits == 64 { "fabs".into() } else { "fabsf".into() }),
                                },
                                args: vec![read_freg(rs1, bits)],
                                ret_bits: bits,
                            },
                        ),
                        _ => ("fsgnj", read_freg(rs1, bits)),
                    };
                    let ops = if rs1 == rs2 {
                        format!("{}, {}", freg_name(rd), freg_name(rs1))
                    } else {
                        format!("{}, {}, {}", freg_name(rd), freg_name(rs1), freg_name(rs2))
                    };
                    make(
                        &format!("{m}.{suf}"),
                        ops,
                        FlowKind::Fallthrough,
                        write_freg(rd, bits, val),
                        false,
                    )
                }
                0x05 => {
                    // FMIN / FMAX
                    let is_max = funct3 == 1;
                    let m = if is_max { "fmax" } else { "fmin" };
                    let lhs = read_freg(rs1, bits);
                    let rhs = read_freg(rs2, bits);
                    let val = Expr::Ternary {
                        cond: Box::new(Expr::Compare {
                            op: if is_max { CmpOp::SGt } else { CmpOp::SLt },
                            lhs: Box::new(lhs.clone()),
                            rhs: Box::new(rhs.clone()),
                        }),
                        then_expr: Box::new(lhs),
                        else_expr: Box::new(rhs),
                        bits,
                    };
                    make(
                        &format!("{m}.{suf}"),
                        format!("{}, {}, {}", freg_name(rd), freg_name(rs1), freg_name(rs2)),
                        FlowKind::Fallthrough,
                        write_freg(rd, bits, val),
                        false,
                    )
                }
                0x08 => {
                    // FCVT.S.D / FCVT.D.S
                    let src_bits = if rs2 == 0 { 32 } else { 64 };
                    let src_suf = if rs2 == 0 { "s" } else { "d" };
                    let val = Expr::Cast {
                        expr: Box::new(read_freg(rs1, src_bits)),
                        ty: CType::Float { bits },
                        is_sext: true,
                    };
                    make(
                        &format!("fcvt.{suf}.{src_suf}"),
                        format!("{}, {}", freg_name(rd), freg_name(rs1)),
                        FlowKind::Fallthrough,
                        write_freg(rd, bits, val),
                        false,
                    )
                }
                0x14 => {
                    // FLE / FLT / FEQ -> GPR rd
                    let (m, cmp_op) = match funct3 {
                        0 => ("fle", CmpOp::SLe),
                        1 => ("flt", CmpOp::SLt),
                        _ => ("feq", CmpOp::Eq),
                    };
                    let cmp = Expr::Compare {
                        op: cmp_op,
                        lhs: Box::new(read_freg(rs1, bits)),
                        rhs: Box::new(read_freg(rs2, bits)),
                    };
                    make(
                        &format!("{m}.{suf}"),
                        format!("{}, {}, {}", reg_name(rd), freg_name(rs1), freg_name(rs2)),
                        FlowKind::Fallthrough,
                        write_reg_opt(rd, 32, cmp),
                        false,
                    )
                }
                0x18 => {
                    // FCVT.{W,WU,L,LU}.{S,D} -> GPR rd
                    let (isuf, int_bits, signed) = match rs2 {
                        0 => ("w", 32, true),
                        1 => ("wu", 32, false),
                        2 => ("l", 64, true),
                        _ => ("lu", 64, false),
                    };
                    let val = Expr::Cast {
                        expr: Box::new(read_freg(rs1, bits)),
                        ty: CType::Int {
                            bits: int_bits,
                            signed,
                        },
                        is_sext: signed,
                    };
                    make(
                        &format!("fcvt.{isuf}.{suf}"),
                        format!("{}, {}", reg_name(rd), freg_name(rs1)),
                        FlowKind::Fallthrough,
                        write_reg_opt(rd, int_bits, val),
                        false,
                    )
                }
                0x1A => {
                    // FCVT.{S,D}.{W,WU,L,LU} -> FP rd
                    let (isuf, int_bits, signed) = match rs2 {
                        0 => ("w", 32, true),
                        1 => ("wu", 32, false),
                        2 => ("l", 64, true),
                        _ => ("lu", 64, false),
                    };
                    let val = Expr::Cast {
                        expr: Box::new(read_reg(rs1, int_bits)),
                        ty: CType::Float { bits },
                        is_sext: signed,
                    };
                    make(
                        &format!("fcvt.{suf}.{isuf}"),
                        format!("{}, {}", freg_name(rd), reg_name(rs1)),
                        FlowKind::Fallthrough,
                        write_freg(rd, bits, val),
                        false,
                    )
                }
                0x1C if funct3 == 0 => {
                    // FMV.X.W / FMV.X.D -> GPR rd
                    let isuf = if bits == 32 { "w" } else { "d" };
                    make(
                        &format!("fmv.x.{isuf}"),
                        format!("{}, {}", reg_name(rd), freg_name(rs1)),
                        FlowKind::Fallthrough,
                        write_reg_opt(rd, bits, read_freg(rs1, bits)),
                        false,
                    )
                }
                0x1E if funct3 == 0 => {
                    // FMV.W.X / FMV.D.X -> FP rd (rs1 == zero => 0.0!)
                    let isuf = if bits == 32 { "w" } else { "d" };
                    let val = if rs1 == RV_ZERO {
                        Expr::FloatLit { value: 0.0, bits }
                    } else {
                        read_reg(rs1, bits)
                    };
                    make(
                        &format!("fmv.{isuf}.x"),
                        format!("{}, {}", freg_name(rd), reg_name(rs1)),
                        FlowKind::Fallthrough,
                        write_freg(rd, bits, val),
                        false,
                    )
                }
                _ => make(
                    ".word",
                    format!("{w:#010x}"),
                    FlowKind::Fallthrough,
                    vec![],
                    false,
                ),
            }
        }
        _ => make(
            ".word",
            format!("{w:#010x}"),
            FlowKind::Fallthrough,
            vec![],
            false,
        ),
    }
}

/// Decodes 16-bit RVC compressed instructions emitted by default by Clang/GCC for RV64GC.
fn decode_rvc(image: &BinaryImage, addr: u64, h: u16, raw: &[u8]) -> DecodedInsn {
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

    let q = h & 0x3;
    let f3 = (h >> 13) & 0x7;
    let rdp = 8 + ((h >> 2) & 7);
    let rs1p = 8 + ((h >> 7) & 7);

    match (q, f3) {
        // Quadrant 0
        (0, 0) if h != 0 => {
            // C.ADDI4SPN rd', sp, nzuimm
            let nzuimm = (((h >> 6) & 1) << 2)
                | (((h >> 5) & 1) << 3)
                | (((h >> 11) & 3) << 4)
                | (((h >> 7) & 0xF) << 6);
            let ir = write_reg_opt(
                rdp,
                64,
                offset_expr(Expr::var(VarId::Reg(RV_SP), 64), nzuimm as i64),
            );
            make(
                "c.addi4spn",
                format!("{}, sp, {nzuimm}", reg_name(rdp)),
                FlowKind::Fallthrough,
                ir,
                false,
            )
        }
        (0, 1) => {
            // C.FLD frd', uimm(rs1')
            let uimm = ((((h >> 10) & 7) << 3) | (((h >> 5) & 3) << 6)) as i64;
            let eff = offset_expr(read_reg(rs1p, 64), uimm);
            let ir = write_freg(
                rdp,
                64,
                Expr::Load {
                    addr: Box::new(eff),
                    bits: 64,
                    signed: true,
                },
            );
            make(
                "c.fld",
                format!("{}, {uimm}({})", freg_name(rdp), reg_name(rs1p)),
                FlowKind::Fallthrough,
                ir,
                false,
            )
        }
        (0, 2) => {
            // C.LW rd', uimm(rs1')
            let uimm = ((((h >> 6) & 1) << 2)
                | (((h >> 10) & 7) << 3)
                | (((h >> 5) & 1) << 6)) as i64;
            let eff = offset_expr(read_reg(rs1p, 64), uimm);
            let ir = write_reg_opt(
                rdp,
                32,
                Expr::Load {
                    addr: Box::new(eff),
                    bits: 32,
                    signed: true,
                },
            );
            make(
                "c.lw",
                format!("{}, {uimm}({})", reg_name(rdp), reg_name(rs1p)),
                FlowKind::Fallthrough,
                ir,
                false,
            )
        }
        (0, 3) => {
            // C.LD rd', uimm(rs1')
            let uimm = ((((h >> 10) & 7) << 3) | (((h >> 5) & 3) << 6)) as i64;
            let eff = offset_expr(read_reg(rs1p, 64), uimm);
            let ir = write_reg_opt(
                rdp,
                64,
                Expr::Load {
                    addr: Box::new(eff),
                    bits: 64,
                    signed: true,
                },
            );
            make(
                "c.ld",
                format!("{}, {uimm}({})", reg_name(rdp), reg_name(rs1p)),
                FlowKind::Fallthrough,
                ir,
                false,
            )
        }
        (0, 5) => {
            // C.FSD frs2', uimm(rs1')
            let uimm = ((((h >> 10) & 7) << 3) | (((h >> 5) & 3) << 6)) as i64;
            let eff = offset_expr(read_reg(rs1p, 64), uimm);
            make(
                "c.fsd",
                format!("{}, {uimm}({})", freg_name(rdp), reg_name(rs1p)),
                FlowKind::Fallthrough,
                vec![IrStmt::Store {
                    addr: eff,
                    bits: 64,
                    value: read_freg(rdp, 64),
                }],
                false,
            )
        }
        (0, 6) => {
            // C.SW rs2', uimm(rs1')
            let uimm = ((((h >> 6) & 1) << 2)
                | (((h >> 10) & 7) << 3)
                | (((h >> 5) & 1) << 6)) as i64;
            let eff = offset_expr(read_reg(rs1p, 64), uimm);
            make(
                "c.sw",
                format!("{}, {uimm}({})", reg_name(rdp), reg_name(rs1p)),
                FlowKind::Fallthrough,
                vec![IrStmt::Store {
                    addr: eff,
                    bits: 32,
                    value: read_reg(rdp, 32),
                }],
                false,
            )
        }
        (0, 7) => {
            // C.SD rs2', uimm(rs1')
            let uimm = ((((h >> 10) & 7) << 3) | (((h >> 5) & 3) << 6)) as i64;
            let eff = offset_expr(read_reg(rs1p, 64), uimm);
            make(
                "c.sd",
                format!("{}, {uimm}({})", reg_name(rdp), reg_name(rs1p)),
                FlowKind::Fallthrough,
                vec![IrStmt::Store {
                    addr: eff,
                    bits: 64,
                    value: read_reg(rdp, 64),
                }],
                false,
            )
        }

        // Quadrant 1
        (1, 0) => {
            // C.NOP / C.ADDI
            let rd = (h >> 7) & 0x1F;
            let imm = sign_ext(((((h >> 12) & 1) << 5) | ((h >> 2) & 0x1F)) as u32, 6);
            if rd == 0 {
                return make("c.nop", String::new(), FlowKind::Fallthrough, vec![], true);
            }
            let ir = write_reg_opt(rd, 64, offset_expr(read_reg(rd, 64), imm));
            make(
                "c.addi",
                format!("{}, {imm}", reg_name(rd)),
                FlowKind::Fallthrough,
                ir,
                false,
            )
        }
        (1, 1) => {
            // C.ADDIW (RV64)
            let rd = (h >> 7) & 0x1F;
            let imm = sign_ext(((((h >> 12) & 1) << 5) | ((h >> 2) & 0x1F)) as u32, 6);
            let val = if imm == 0 {
                Expr::Cast {
                    expr: Box::new(read_reg(rd, 32)),
                    ty: CType::i64(),
                    is_sext: true,
                }
            } else {
                Expr::Binary {
                    op: BinOp::Add,
                    lhs: Box::new(read_reg(rd, 32)),
                    rhs: Box::new(Expr::int(imm, 32)),
                    bits: 32,
                }
            };
            let ir = write_reg_opt(rd, 32, val);
            make(
                "c.addiw",
                format!("{}, {imm}", reg_name(rd)),
                FlowKind::Fallthrough,
                ir,
                false,
            )
        }
        (1, 2) => {
            // C.LI rd, imm
            let rd = (h >> 7) & 0x1F;
            let imm = sign_ext(((((h >> 12) & 1) << 5) | ((h >> 2) & 0x1F)) as u32, 6);
            let ir = write_reg_opt(rd, 64, Expr::int(imm, 64));
            make(
                "c.li",
                format!("{}, {imm}", reg_name(rd)),
                FlowKind::Fallthrough,
                ir,
                false,
            )
        }
        (1, 3) => {
            let rd = (h >> 7) & 0x1F;
            if rd == RV_SP {
                // C.ADDI16SP
                let nz_u = ((((h >> 12) & 1) << 9)
                    | (((h >> 3) & 3) << 7)
                    | (((h >> 5) & 1) << 6)
                    | (((h >> 2) & 1) << 5)
                    | (((h >> 6) & 1) << 4)) as u32;
                let imm = sign_ext(nz_u, 10);
                let ir = write_reg_opt(RV_SP, 64, offset_expr(read_reg(RV_SP, 64), imm));
                make(
                    "c.addi16sp",
                    format!("sp, {imm}"),
                    FlowKind::Fallthrough,
                    ir,
                    false,
                )
            } else {
                // C.LUI
                let h32 = h as u32;
                let nz_u = (((h32 >> 12) & 1) << 17) | (((h32 >> 2) & 0x1F) << 12);
                let imm = sign_ext(nz_u, 18);
                let ir = write_reg_opt(rd, 64, Expr::int(imm, 64));
                make(
                    "c.lui",
                    format!("{}, {imm:#x}", reg_name(rd)),
                    FlowKind::Fallthrough,
                    ir,
                    false,
                )
            }
        }
        (1, 4) => {
            let sub = (h >> 10) & 3;
            let shamt = ((((h >> 12) & 1) << 5) | ((h >> 2) & 0x1F)) as i64;
            match sub {
                0 => {
                    let ir = write_reg_opt(
                        rs1p,
                        64,
                        Expr::Binary {
                            op: BinOp::Shr,
                            lhs: Box::new(read_reg(rs1p, 64)),
                            rhs: Box::new(Expr::int(shamt, 8)),
                            bits: 64,
                        },
                    );
                    make(
                        "c.srli",
                        format!("{}, {shamt}", reg_name(rs1p)),
                        FlowKind::Fallthrough,
                        ir,
                        false,
                    )
                }
                1 => {
                    let ir = write_reg_opt(
                        rs1p,
                        64,
                        Expr::Binary {
                            op: BinOp::Sar,
                            lhs: Box::new(read_reg(rs1p, 64)),
                            rhs: Box::new(Expr::int(shamt, 8)),
                            bits: 64,
                        },
                    );
                    make(
                        "c.srai",
                        format!("{}, {shamt}", reg_name(rs1p)),
                        FlowKind::Fallthrough,
                        ir,
                        false,
                    )
                }
                2 => {
                    let imm = sign_ext(shamt as u32, 6);
                    let ir = write_reg_opt(
                        rs1p,
                        64,
                        Expr::Binary {
                            op: BinOp::BitAnd,
                            lhs: Box::new(read_reg(rs1p, 64)),
                            rhs: Box::new(Expr::int(imm, 64)),
                            bits: 64,
                        },
                    );
                    make(
                        "c.andi",
                        format!("{}, {imm}", reg_name(rs1p)),
                        FlowKind::Fallthrough,
                        ir,
                        false,
                    )
                }
                _ => {
                    let b12 = (h >> 12) & 1;
                    let f2 = (h >> 5) & 3;
                    let (mnem, op, bits) = match (b12, f2) {
                        (0, 0) => ("c.sub", BinOp::Sub, 64),
                        (0, 1) => ("c.xor", BinOp::BitXor, 64),
                        (0, 2) => ("c.or", BinOp::BitOr, 64),
                        (0, 3) => ("c.and", BinOp::BitAnd, 64),
                        (1, 0) => ("c.subw", BinOp::Sub, 32),
                        (1, 1) => ("c.addw", BinOp::Add, 32),
                        _ => ("c.alu?", BinOp::Add, 64),
                    };
                    let ir = write_reg_opt(
                        rs1p,
                        bits,
                        Expr::Binary {
                            op,
                            lhs: Box::new(read_reg(rs1p, bits)),
                            rhs: Box::new(read_reg(rdp, bits)),
                            bits,
                        },
                    );
                    make(
                        mnem,
                        format!("{}, {}", reg_name(rs1p), reg_name(rdp)),
                        FlowKind::Fallthrough,
                        ir,
                        false,
                    )
                }
            }
        }
        (1, 5) => {
            // C.J
            let imm = decode_cj_imm(h);
            let mut target = (addr as i64).wrapping_add(imm) as u64;
            if let Some(rel) = image.relocation_at(addr) {
                if let Some(ta) = rel.target_addr {
                    target = ta;
                }
            }
            make(
                "c.j",
                format!("{target:#x}"),
                FlowKind::Jump(target),
                vec![],
                false,
            )
        }
        (1, 6) | (1, 7) => {
            // C.BEQZ / C.BNEZ
            let imm = decode_cb_imm(h);
            let mut target = (addr as i64).wrapping_add(imm) as u64;
            if let Some(rel) = image.relocation_at(addr) {
                if let Some(ta) = rel.target_addr {
                    target = ta;
                }
            }
            let is_nz = f3 == 7;
            let cond = Expr::Compare {
                op: if is_nz { CmpOp::Ne } else { CmpOp::Eq },
                lhs: Box::new(read_reg(rs1p, 64)),
                rhs: Box::new(Expr::int(0, 64)),
            };
            make(
                if is_nz { "c.bnez" } else { "c.beqz" },
                format!("{}, {target:#x}", reg_name(rs1p)),
                FlowKind::CondBranch { target, cond },
                vec![],
                false,
            )
        }

        // Quadrant 2
        (2, 0) => {
            // C.SLLI
            let rd = (h >> 7) & 0x1F;
            let shamt = ((((h >> 12) & 1) << 5) | ((h >> 2) & 0x1F)) as i64;
            let ir = write_reg_opt(
                rd,
                64,
                Expr::Binary {
                    op: BinOp::Shl,
                    lhs: Box::new(read_reg(rd, 64)),
                    rhs: Box::new(Expr::int(shamt, 8)),
                    bits: 64,
                },
            );
            make(
                "c.slli",
                format!("{}, {shamt}", reg_name(rd)),
                FlowKind::Fallthrough,
                ir,
                false,
            )
        }
        (2, 1) => {
            // C.FLDSP
            let rd = (h >> 7) & 0x1F;
            let uimm = ((((h >> 5) & 3) << 3)
                | (((h >> 12) & 1) << 5)
                | (((h >> 2) & 7) << 6)) as i64;
            let eff = offset_expr(read_reg(RV_SP, 64), uimm);
            let ir = write_freg(
                rd,
                64,
                Expr::Load {
                    addr: Box::new(eff),
                    bits: 64,
                    signed: true,
                },
            );
            make(
                "c.fldsp",
                format!("{}, {uimm}(sp)", freg_name(rd)),
                FlowKind::Fallthrough,
                ir,
                false,
            )
        }
        (2, 2) => {
            // C.LWSP
            let rd = (h >> 7) & 0x1F;
            let uimm = ((((h >> 4) & 7) << 2)
                | (((h >> 12) & 1) << 5)
                | (((h >> 2) & 3) << 6)) as i64;
            let eff = offset_expr(read_reg(RV_SP, 64), uimm);
            let ir = write_reg_opt(
                rd,
                32,
                Expr::Load {
                    addr: Box::new(eff),
                    bits: 32,
                    signed: true,
                },
            );
            make(
                "c.lwsp",
                format!("{}, {uimm}(sp)", reg_name(rd)),
                FlowKind::Fallthrough,
                ir,
                false,
            )
        }
        (2, 3) => {
            // C.LDSP
            let rd = (h >> 7) & 0x1F;
            let uimm = ((((h >> 5) & 3) << 3)
                | (((h >> 12) & 1) << 5)
                | (((h >> 2) & 7) << 6)) as i64;
            let eff = offset_expr(read_reg(RV_SP, 64), uimm);
            let ir = write_reg_opt(
                rd,
                64,
                Expr::Load {
                    addr: Box::new(eff),
                    bits: 64,
                    signed: true,
                },
            );
            make(
                "c.ldsp",
                format!("{}, {uimm}(sp)", reg_name(rd)),
                FlowKind::Fallthrough,
                ir,
                false,
            )
        }
        (2, 4) => {
            let b12 = (h >> 12) & 1;
            let rs1 = (h >> 7) & 0x1F;
            let rs2 = (h >> 2) & 0x1F;
            match (b12, rs2) {
                (0, 0) => {
                    // C.JR rs1
                    if rs1 == RV_RA {
                        make("ret", String::new(), FlowKind::Return, vec![], false)
                    } else {
                        make(
                            "c.jr",
                            reg_name(rs1).to_string(),
                            FlowKind::IndirectJump(read_reg(rs1, 64)),
                            vec![],
                            false,
                        )
                    }
                }
                (0, _) => {
                    // C.MV rd, rs2
                    let ir = write_reg_opt(rs1, 64, read_reg(rs2, 64));
                    make(
                        "c.mv",
                        format!("{}, {}", reg_name(rs1), reg_name(rs2)),
                        FlowKind::Fallthrough,
                        ir,
                        false,
                    )
                }
                (1, 0) if rs1 == 0 => {
                    make("c.ebreak", String::new(), FlowKind::Trap, vec![], false)
                }
                (1, 0) => {
                    // C.JALR rs1
                    make(
                        "c.jalr",
                        reg_name(rs1).to_string(),
                        FlowKind::Call,
                        vec![IrStmt::CallStmt {
                            target: CallTarget::Indirect(Box::new(read_reg(rs1, 64))),
                            args: vec![],
                            ret_dst: Some((VarId::Reg(10), 64)),
                        }],
                        false,
                    )
                }
                _ => {
                    // C.ADD rd, rs2
                    let ir = write_reg_opt(
                        rs1,
                        64,
                        Expr::Binary {
                            op: BinOp::Add,
                            lhs: Box::new(read_reg(rs1, 64)),
                            rhs: Box::new(read_reg(rs2, 64)),
                            bits: 64,
                        },
                    );
                    make(
                        "c.add",
                        format!("{}, {}", reg_name(rs1), reg_name(rs2)),
                        FlowKind::Fallthrough,
                        ir,
                        false,
                    )
                }
            }
        }
        (2, 5) => {
            // C.FSDSP
            let rs2 = (h >> 2) & 0x1F;
            let uimm = ((((h >> 10) & 7) << 3) | (((h >> 7) & 7) << 6)) as i64;
            let eff = offset_expr(read_reg(RV_SP, 64), uimm);
            make(
                "c.fsdsp",
                format!("{}, {uimm}(sp)", freg_name(rs2)),
                FlowKind::Fallthrough,
                vec![IrStmt::Store {
                    addr: eff,
                    bits: 64,
                    value: read_freg(rs2, 64),
                }],
                false,
            )
        }
        (2, 6) => {
            // C.SWSP
            let rs2 = (h >> 2) & 0x1F;
            let uimm = ((((h >> 9) & 0xF) << 2) | (((h >> 7) & 3) << 6)) as i64;
            let eff = offset_expr(read_reg(RV_SP, 64), uimm);
            make(
                "c.swsp",
                format!("{}, {uimm}(sp)", reg_name(rs2)),
                FlowKind::Fallthrough,
                vec![IrStmt::Store {
                    addr: eff,
                    bits: 32,
                    value: read_reg(rs2, 32),
                }],
                false,
            )
        }
        (2, 7) => {
            // C.SDSP
            let rs2 = (h >> 2) & 0x1F;
            let uimm = ((((h >> 10) & 7) << 3) | (((h >> 7) & 7) << 6)) as i64;
            let eff = offset_expr(read_reg(RV_SP, 64), uimm);
            make(
                "c.sdsp",
                format!("{}, {uimm}(sp)", reg_name(rs2)),
                FlowKind::Fallthrough,
                vec![IrStmt::Store {
                    addr: eff,
                    bits: 64,
                    value: read_reg(rs2, 64),
                }],
                false,
            )
        }
        _ => make(
            ".half",
            format!("{h:#06x}"),
            FlowKind::Fallthrough,
            vec![],
            false,
        ),
    }
}

fn decode_cj_imm(h: u16) -> i64 {
    let b = |bit: u16| ((h >> bit) & 1) as u32;
    let imm = (b(12) << 11)
        | (b(8) << 10)
        | (b(10) << 9)
        | (b(9) << 8)
        | (b(6) << 7)
        | (b(7) << 6)
        | (b(2) << 5)
        | (b(11) << 4)
        | (b(5) << 3)
        | (b(4) << 2)
        | (b(3) << 1);
    sign_ext(imm, 12)
}

fn decode_cb_imm(h: u16) -> i64 {
    let b = |bit: u16| ((h >> bit) & 1) as u32;
    let imm = (b(12) << 8)
        | (b(6) << 7)
        | (b(5) << 6)
        | (b(2) << 5)
        | (b(11) << 4)
        | (b(10) << 3)
        | (b(4) << 2)
        | (b(3) << 1);
    sign_ext(imm, 9)
}

fn offset_expr(base: Expr, imm: i64) -> Expr {
    if imm == 0 {
        base
    } else {
        Expr::Binary {
            op: BinOp::Add,
            lhs: Box::new(base),
            rhs: Box::new(Expr::int(imm, 64)),
            bits: 64,
        }
    }
}
