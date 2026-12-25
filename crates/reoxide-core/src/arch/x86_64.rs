use crate::arch::{DecodedInsn, FlowKind};
use crate::error::Result;
use crate::ir::abi::{X86_RAX, X86_RBP, X86_RCX, X86_RDX, X86_RSP, X86_XMM0};
use crate::ir::{BinOp, CallTarget, CType, CondCode, Expr, FlagKind, IrStmt, UnOp, VarId};
use crate::loader::BinaryImage;

const REG64: [&str; 16] = [
    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12",
    "r13", "r14", "r15",
];
const REG32: [&str; 16] = [
    "eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d", "r10d", "r11d", "r12d",
    "r13d", "r14d", "r15d",
];
const REG16: [&str; 16] = [
    "ax", "cx", "dx", "bx", "sp", "bp", "si", "di", "r8w", "r9w", "r10w", "r11w", "r12w", "r13w",
    "r14w", "r15w",
];
const REG8_REX: [&str; 16] = [
    "al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil", "r8b", "r9b", "r10b", "r11b", "r12b",
    "r13b", "r14b", "r15b",
];
const REG8_NOREX: [&str; 8] = ["al", "cl", "dl", "bl", "ah", "ch", "dh", "bh"];

fn reg_name(id: u16, bits: u8, has_rex: bool) -> &'static str {
    let idx = (id as usize) & 0xF;
    match bits {
        64 => REG64[idx],
        32 => REG32[idx],
        16 => REG16[idx],
        8 => {
            if has_rex || idx >= 8 {
                REG8_REX[idx]
            } else {
                REG8_NOREX[idx]
            }
        }
        _ => REG64[idx],
    }
}

fn cc_info(cc_nibble: u8) -> (&'static str, CondCode) {
    match cc_nibble & 0xF {
        0x0 => ("o", CondCode::Ne),
        0x1 => ("no", CondCode::Eq),
        0x2 => ("b", CondCode::ULt),
        0x3 => ("ae", CondCode::UGe),
        0x4 => ("e", CondCode::Eq),
        0x5 => ("ne", CondCode::Ne),
        0x6 => ("be", CondCode::ULe),
        0x7 => ("a", CondCode::UGt),
        0x8 => ("s", CondCode::Neg),
        0x9 => ("ns", CondCode::NotNeg),
        0xA => ("p", CondCode::Eq),
        0xB => ("np", CondCode::Ne),
        0xC => ("l", CondCode::SLt),
        0xD => ("ge", CondCode::SGe),
        0xE => ("le", CondCode::SLe),
        0xF => ("g", CondCode::SGt),
        _ => unreachable!(),
    }
}

fn alu_info(op: u8) -> (&'static str, Option<BinOp>) {
    match op & 7 {
        0 => ("add", Some(BinOp::Add)),
        1 => ("or", Some(BinOp::BitOr)),
        2 => ("adc", Some(BinOp::Add)),
        3 => ("sbb", Some(BinOp::Sub)),
        4 => ("and", Some(BinOp::BitAnd)),
        5 => ("sub", Some(BinOp::Sub)),
        6 => ("xor", Some(BinOp::BitXor)),
        7 => ("cmp", None),
        _ => unreachable!(),
    }
}

#[derive(Default, Clone, Copy)]
struct Prefixes {
    rex: u8,
    has_rex: bool,
    op_size_16: bool,
    rep_f2: bool,
    rep_f3: bool,
    seg_fs: bool,
    seg_gs: bool,
}

impl Prefixes {
    fn rex_w(&self) -> bool {
        (self.rex & 0x08) != 0
    }
    fn rex_r(&self) -> u16 {
        if (self.rex & 0x04) != 0 { 8 } else { 0 }
    }
    fn rex_x(&self) -> u16 {
        if (self.rex & 0x02) != 0 { 8 } else { 0 }
    }
    fn rex_b(&self) -> u16 {
        if (self.rex & 0x01) != 0 { 8 } else { 0 }
    }
    fn op_bits(&self) -> u8 {
        if self.rex_w() {
            64
        } else if self.op_size_16 {
            16
        } else {
            32
        }
    }
}

#[derive(Clone)]
enum RmOperand {
    Reg { id: u16, bits: u8, text: String },
    Mem {
        addr_expr: Expr,
        bits: u8,
        text: String,
        rip_target: Option<u64>,
        is_seg_tls: bool,
    },
}

impl RmOperand {
    fn read_expr(&self) -> Expr {
        match self {
            RmOperand::Reg { id, bits, .. } => Expr::var(VarId::Reg(*id), *bits),
            RmOperand::Mem {
                addr_expr, bits, ..
            } => Expr::Load {
                addr: Box::new(addr_expr.clone()),
                bits: *bits,
                signed: true,
            },
        }
    }

    fn write_stmt(&self, value: Expr) -> IrStmt {
        match self {
            RmOperand::Reg { id, bits, .. } => IrStmt::Assign {
                dst: VarId::Reg(*id),
                bits: *bits,
                value,
            },
            RmOperand::Mem {
                addr_expr, bits, ..
            } => IrStmt::Store {
                addr: addr_expr.clone(),
                bits: *bits,
                value,
            },
        }
    }

    fn text(&self) -> &str {
        match self {
            RmOperand::Reg { text, .. } | RmOperand::Mem { text, .. } => text,
        }
    }
}

fn ptr_size_prefix(bits: u8) -> &'static str {
    match bits {
        8 => "BYTE PTR",
        16 => "WORD PTR",
        32 => "DWORD PTR",
        64 => "QWORD PTR",
        128 => "XMMWORD PTR",
        _ => "QWORD PTR",
    }
}

struct Cursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }
    fn next_u8(&mut self) -> Option<u8> {
        let b = *self.bytes.get(self.pos)?;
        self.pos += 1;
        Some(b)
    }
    fn next_i8(&mut self) -> Option<i8> {
        self.next_u8().map(|b| b as i8)
    }
    fn next_u16(&mut self) -> Option<u16> {
        if self.pos + 2 > self.bytes.len() {
            return None;
        }
        let v = u16::from_le_bytes([self.bytes[self.pos], self.bytes[self.pos + 1]]);
        self.pos += 2;
        Some(v)
    }
    fn next_i32(&mut self) -> Option<i32> {
        if self.pos + 4 > self.bytes.len() {
            return None;
        }
        let v = i32::from_le_bytes([
            self.bytes[self.pos],
            self.bytes[self.pos + 1],
            self.bytes[self.pos + 2],
            self.bytes[self.pos + 3],
        ]);
        self.pos += 4;
        Some(v)
    }
    fn next_u64(&mut self) -> Option<u64> {
        if self.pos + 8 > self.bytes.len() {
            return None;
        }
        let v = u64::from_le_bytes([
            self.bytes[self.pos],
            self.bytes[self.pos + 1],
            self.bytes[self.pos + 2],
            self.bytes[self.pos + 3],
            self.bytes[self.pos + 4],
            self.bytes[self.pos + 5],
            self.bytes[self.pos + 6],
            self.bytes[self.pos + 7],
        ]);
        self.pos += 8;
        Some(v)
    }
}

pub fn disassemble(image: &BinaryImage, base_addr: u64, code: &[u8]) -> Result<Vec<DecodedInsn>> {
    let mut out: Vec<DecodedInsn> = Vec::new();
    let mut off = 0usize;
    while off < code.len() {
        let addr = base_addr + off as u64;
        let mut insn = decode_one(image, addr, &code[off..]);
        let step = insn.bytes.len().max(1);
        if insn.ir.is_empty()
            && matches!(
                insn.mnemonic.as_str(),
                "andpd" | "andps" | "xorpd" | "xorps" | "pxor"
            )
            && let Some(prev) = out.last_mut()
        {
            try_fold_xmm_mask_op(image, prev, &mut insn);
        }
        out.push(insn);
        off += step;
    }
    Ok(out)
}

/// Folds GCC `-O0` two-instruction SSE2 `fabs`/`-x` sequences:
/// `movq/movsd xmmS, [rip + mask]; andpd/xorpd xmmD, xmmS` -> `fabs(xmmD)` / `-xmmD`.
fn try_fold_xmm_mask_op(image: &BinaryImage, prev: &mut DecodedInsn, cur: &mut DecodedInsn) {
    let Some((dst_txt, src_txt)) = cur.operands.split_once(", ") else {
        return;
    };
    let (Some(dst_id), Some(src_id)) = (
        dst_txt.strip_prefix("xmm").and_then(|s| s.parse::<u16>().ok()),
        src_txt.strip_prefix("xmm").and_then(|s| s.parse::<u16>().ok()),
    ) else {
        return;
    };
    if dst_id == src_id {
        return;
    }
    let xmm_src = VarId::Reg(X86_XMM0 + src_id);
    let xmm_dst = VarId::Reg(X86_XMM0 + dst_id);
    let Some(IrStmt::Assign { dst, value, .. }) = prev.ir.first() else {
        return;
    };
    if *dst != xmm_src {
        return;
    }

    let is_double = matches!(cur.mnemonic.as_str(), "andpd" | "xorpd" | "pxor");
    let fbits = if is_double { 64u8 } else { 32u8 };
    let mask_bits: Option<u64> = match value {
        Expr::FloatLit { value: fv, bits } => {
            if *bits <= 32 {
                Some((*fv as f32).to_bits() as u64)
            } else {
                Some(fv.to_bits())
            }
        }
        Expr::Load { addr, .. } => match addr.as_ref() {
            Expr::IntLit { value: va, .. } => {
                if is_double {
                    image.read_u64(*va as u64)
                } else {
                    image.read_u32(*va as u64).map(u64::from)
                }
            }
            _ => None,
        },
        _ => None,
    };
    let Some(bits) = mask_bits else {
        return;
    };

    match cur.mnemonic.as_str() {
        "andpd" if bits == 0x7FFF_FFFF_FFFF_FFFF => {
            prev.ir.clear();
            cur.ir.push(IrStmt::Assign {
                dst: xmm_dst,
                bits: 64,
                value: Expr::Call {
                    target: CallTarget::Direct {
                        addr: 0,
                        name: Some("fabs".into()),
                    },
                    args: vec![Expr::var(xmm_dst, 64)],
                    ret_bits: 64,
                },
            });
        }
        "andps" if bits as u32 == 0x7FFF_FFFF => {
            prev.ir.clear();
            cur.ir.push(IrStmt::Assign {
                dst: xmm_dst,
                bits: 32,
                value: Expr::Call {
                    target: CallTarget::Direct {
                        addr: 0,
                        name: Some("fabsf".into()),
                    },
                    args: vec![Expr::var(xmm_dst, 32)],
                    ret_bits: 32,
                },
            });
        }
        "xorpd" | "pxor" if bits == 0x8000_0000_0000_0000 => {
            prev.ir.clear();
            cur.ir.push(IrStmt::Assign {
                dst: xmm_dst,
                bits: fbits,
                value: Expr::Unary {
                    op: UnOp::Neg,
                    expr: Box::new(Expr::var(xmm_dst, fbits)),
                    bits: fbits,
                },
            });
        }
        "xorps" if bits as u32 == 0x8000_0000 => {
            prev.ir.clear();
            cur.ir.push(IrStmt::Assign {
                dst: xmm_dst,
                bits: 32,
                value: Expr::Unary {
                    op: UnOp::Neg,
                    expr: Box::new(Expr::var(xmm_dst, 32)),
                    bits: 32,
                },
            });
        }
        _ => {}
    }
}

fn decode_modrm(
    cur: &mut Cursor<'_>,
    pfx: Prefixes,
    bits: u8,
    insn_addr: u64,
    imm_after_bytes: usize,
    image: &BinaryImage,
) -> Option<(u16, RmOperand)> {
    let modrm = cur.next_u8()?;
    let m = (modrm >> 6) & 3;
    let reg = ((modrm >> 3) & 7) as u16 + pfx.rex_r();
    let rm_low = (modrm & 7) as u16;
    let rm = rm_low + pfx.rex_b();

    if m == 3 {
        return Some((
            reg,
            RmOperand::Reg {
                id: rm,
                bits,
                text: reg_name(rm, bits, pfx.has_rex).to_string(),
            },
        ));
    }

    let mut base_reg: Option<u16> = None;
    let mut index_reg: Option<(u16, u8)> = None;
    let mut disp: i64 = 0;
    let mut is_rip_rel = false;
    let mut disp_start_pos: Option<usize> = None;

    if rm_low == 4 {
        // SIB byte
        let sib = cur.next_u8()?;
        let scale = 1u8 << ((sib >> 6) & 3);
        let idx_low = ((sib >> 3) & 7) as u16;
        let idx = idx_low + pfx.rex_x();
        let b_low = (sib & 7) as u16;
        let b = b_low + pfx.rex_b();

        if idx != 4 {
            index_reg = Some((idx, scale));
        }
        if m == 0 && b_low == 5 {
            disp_start_pos = Some(cur.pos);
            disp = cur.next_i32()? as i64;
        } else {
            base_reg = Some(b);
        }
    } else if m == 0 && rm_low == 5 {
        is_rip_rel = true;
        disp_start_pos = Some(cur.pos);
        disp = cur.next_i32()? as i64;
    } else {
        base_reg = Some(rm);
    }

    match m {
        1 => {
            disp = cur.next_i8()? as i64;
        }
        2 => {
            disp_start_pos = Some(cur.pos);
            disp = cur.next_i32()? as i64;
        }
        _ => {}
    }

    let seg_prefix = if pfx.seg_fs {
        "fs:"
    } else if pfx.seg_gs {
        "gs:"
    } else {
        ""
    };

    if is_rip_rel {
        let next_rip = insn_addr + (cur.pos + imm_after_bytes) as u64;
        let mut target = (next_rip as i64).wrapping_add(disp) as u64;
        let mut sym_expr: Option<Expr> = None;

        // Check relocation in displacement bytes (for .o relocatable objects).
        if let Some(dpos) = disp_start_pos {
            let rel_start = insn_addr + dpos as u64;
            if let Some(rel) = image.relocation_in_range(rel_start, rel_start + 4) {
                // In ELF x86_64 PC32 relocations, addend typically includes -4 (next_rip offset).
                let resolved_addr = rel.target_addr.map(|ta| {
                    if rel.addend <= -4 {
                        ta.wrapping_add(4)
                    } else {
                        ta
                    }
                });
                if let Some(ra) = resolved_addr {
                    target = ra;
                    if let Some(s) = image.read_cstring(ra) {
                        sym_expr = Some(Expr::StringLit(s));
                    } else if let Some(sym) = image.symbol_at(ra) {
                        sym_expr = Some(Expr::GlobalSym {
                            name: sym.name.clone(),
                            addr: ra,
                        });
                    }
                } else {
                    sym_expr = Some(Expr::GlobalSym {
                        name: rel.symbol_name.clone(),
                        addr: 0,
                    });
                }
            }
        }

        if sym_expr.is_none() {
            if let Some(s) = image.read_cstring(target) {
                sym_expr = Some(Expr::StringLit(s));
            } else if let Some(sym) = image.symbol_at(target) {
                sym_expr = Some(Expr::GlobalSym {
                    name: sym.name.clone(),
                    addr: target,
                });
            }
        }

        let addr_expr = sym_expr.unwrap_or(Expr::IntLit {
            value: target as i64,
            bits: 64,
        });
        let text = format!(
            "{} {seg_prefix}[rip {:+#x}] ; {:#x}",
            ptr_size_prefix(bits),
            disp,
            target
        );
        return Some((
            reg,
            RmOperand::Mem {
                addr_expr,
                bits,
                text,
                rip_target: Some(target),
                is_seg_tls: pfx.seg_fs || pfx.seg_gs,
            },
        ));
    }

    // Build IR address expression and Intel disassembly text.
    let mut addr_expr: Option<Expr> = None;
    let mut parts: Vec<String> = Vec::new();

    if let Some(b) = base_reg {
        addr_expr = Some(Expr::var(VarId::Reg(b), 64));
        parts.push(REG64[b as usize].to_string());
    }
    if let Some((idx, scale)) = index_reg {
        let idx_e = Expr::var(VarId::Reg(idx), 64);
        let term = if scale == 1 {
            parts.push(REG64[idx as usize].to_string());
            idx_e
        } else {
            parts.push(format!("{}*{}", REG64[idx as usize], scale));
            Expr::Binary {
                op: BinOp::Mul,
                lhs: Box::new(idx_e),
                rhs: Box::new(Expr::int(scale as i64, 64)),
                bits: 64,
            }
        };
        addr_expr = Some(match addr_expr {
            None => term,
            Some(prev) => Expr::Binary {
                op: BinOp::Add,
                lhs: Box::new(prev),
                rhs: Box::new(term),
                bits: 64,
            },
        });
    }

    let final_expr = match addr_expr {
        None => {
            parts.push(format!("{disp:#x}"));
            Expr::int(disp, 64)
        }
        Some(base_e) => {
            if disp > 0 {
                parts.push(format!("{disp:#x}"));
                Expr::Binary {
                    op: BinOp::Add,
                    lhs: Box::new(base_e),
                    rhs: Box::new(Expr::int(disp, 64)),
                    bits: 64,
                }
            } else if disp < 0 {
                parts.push(format!("- {:#x}", -disp));
                Expr::Binary {
                    op: BinOp::Add,
                    lhs: Box::new(base_e),
                    rhs: Box::new(Expr::int(disp, 64)),
                    bits: 64,
                }
            } else {
                base_e
            }
        }
    };

    let mut expr_str = String::new();
    for (i, p) in parts.iter().enumerate() {
        if i == 0 {
            expr_str.push_str(p);
        } else if p.starts_with("- ") {
            expr_str.push(' ');
            expr_str.push_str(p);
        } else {
            expr_str.push_str(" + ");
            expr_str.push_str(p);
        }
    }

    let text = format!("{} {seg_prefix}[{expr_str}]", ptr_size_prefix(bits));
    Some((
        reg,
        RmOperand::Mem {
            addr_expr: final_expr,
            bits,
            text,
            rip_target: None,
            is_seg_tls: pfx.seg_fs || pfx.seg_gs,
        },
    ))
}

fn decode_one(image: &BinaryImage, addr: u64, bytes: &[u8]) -> DecodedInsn {
    let mut cur = Cursor::new(bytes);

    // Special 4-byte CET endbr64 / endbr32
    if bytes.len() >= 4
        && bytes[0] == 0xF3
        && bytes[1] == 0x0F
        && bytes[2] == 0x1E
        && (bytes[3] == 0xFA || bytes[3] == 0xFB)
    {
        return DecodedInsn {
            addr,
            bytes: bytes[..4].to_vec(),
            mnemonic: if bytes[3] == 0xFA { "endbr64" } else { "endbr32" }.into(),
            operands: String::new(),
            flow: FlowKind::Fallthrough,
            ir: vec![],
            is_nop: true,
        };
    }

    // Parse legacy prefixes & REX prefix
    let mut pfx = Prefixes::default();
    while let Some(b) = cur.peek() {
        match b {
            0x66 => {
                pfx.op_size_16 = true;
                cur.pos += 1;
            }
            0x67 | 0xF0 | 0x2E | 0x3E | 0x26 | 0x36 => {
                cur.pos += 1;
            }
            0x64 => {
                pfx.seg_fs = true;
                cur.pos += 1;
            }
            0x65 => {
                pfx.seg_gs = true;
                cur.pos += 1;
            }
            0xF2 => {
                pfx.rep_f2 = true;
                cur.pos += 1;
            }
            0xF3 => {
                pfx.rep_f3 = true;
                cur.pos += 1;
            }
            0x40..=0x4F => {
                pfx.rex = b;
                pfx.has_rex = true;
                cur.pos += 1;
                break;
            }
            _ => break,
        }
    }

    let Some(op) = cur.next_u8() else {
        return fallback_byte(addr, bytes);
    };

    let bits = pfx.op_bits();

    // Helper closure to finalize a decoded instruction.
    let make = |cur: &Cursor<'_>,
                mnemonic: &str,
                operands: String,
                flow: FlowKind,
                ir: Vec<IrStmt>,
                is_nop: bool| DecodedInsn {
        addr,
        bytes: bytes[..cur.pos].to_vec(),
        mnemonic: mnemonic.to_string(),
        operands,
        flow,
        ir,
        is_nop,
    };

    // 2-byte opcodes (0x0F ...)
    if op == 0x0F {
        let Some(op2) = cur.next_u8() else {
            return fallback_byte(addr, bytes);
        };
        match op2 {
            // Multi-byte NOP: 0F 1F /0
            0x1F => {
                if decode_modrm(&mut cur, pfx, bits, addr, 0, image).is_some() {
                    return make(&cur, "nop", String::new(), FlowKind::Fallthrough, vec![], true);
                }
            }
            // UD2
            0x0B => {
                return make(&cur, "ud2", String::new(), FlowKind::Trap, vec![], false);
            }
            // Jcc rel32: 0F 80..=8F
            0x80..=0x8F => {
                if let Some(rel) = cur.next_i32() {
                    let target = (addr as i64)
                        .wrapping_add(cur.pos as i64)
                        .wrapping_add(rel as i64) as u64;
                    let (suffix, cc) = cc_info(op2 & 0xF);
                    return make(
                        &cur,
                        &format!("j{suffix}"),
                        format!("{target:#x}"),
                        FlowKind::CondBranch {
                            target,
                            cond: Expr::FlagCond(cc),
                        },
                        vec![],
                        false,
                    );
                }
            }
            // SETcc r/m8: 0F 90..=9F
            0x90..=0x9F => {
                if let Some((_, rm)) = decode_modrm(&mut cur, pfx, 8, addr, 0, image) {
                    let (suffix, cc) = cc_info(op2 & 0xF);
                    let stmt = rm.write_stmt(Expr::FlagCond(cc));
                    return make(
                        &cur,
                        &format!("set{suffix}"),
                        rm.text().to_string(),
                        FlowKind::Fallthrough,
                        vec![stmt],
                        false,
                    );
                }
            }
            // CMOVcc r, r/m: 0F 40..=4F
            0x40..=0x4F => {
                if let Some((reg, rm)) = decode_modrm(&mut cur, pfx, bits, addr, 0, image) {
                    let (suffix, cc) = cc_info(op2 & 0xF);
                    let dst_expr = Expr::var(VarId::Reg(reg), bits);
                    let ternary = Expr::Ternary {
                        cond: Box::new(Expr::FlagCond(cc)),
                        then_expr: Box::new(rm.read_expr()),
                        else_expr: Box::new(dst_expr),
                        bits,
                    };
                    let stmt = IrStmt::Assign {
                        dst: VarId::Reg(reg),
                        bits,
                        value: ternary,
                    };
                    return make(
                        &cur,
                        &format!("cmov{suffix}"),
                        format!("{}, {}", reg_name(reg, bits, pfx.has_rex), rm.text()),
                        FlowKind::Fallthrough,
                        vec![stmt],
                        false,
                    );
                }
            }
            // IMUL r, r/m: 0F AF
            0xAF => {
                if let Some((reg, rm)) = decode_modrm(&mut cur, pfx, bits, addr, 0, image) {
                    let val = Expr::Binary {
                        op: BinOp::Mul,
                        lhs: Box::new(Expr::var(VarId::Reg(reg), bits)),
                        rhs: Box::new(rm.read_expr()),
                        bits,
                    };
                    let stmt = IrStmt::Assign {
                        dst: VarId::Reg(reg),
                        bits,
                        value: val,
                    };
                    return make(
                        &cur,
                        "imul",
                        format!("{}, {}", reg_name(reg, bits, pfx.has_rex), rm.text()),
                        FlowKind::Fallthrough,
                        vec![stmt],
                        false,
                    );
                }
            }
            // MOVZX r, r/m8 (0F B6) and r, r/m16 (0F B7)
            0xB6 | 0xB7 => {
                let src_bits = if op2 == 0xB6 { 8 } else { 16 };
                if let Some((reg, rm)) = decode_modrm(&mut cur, pfx, src_bits, addr, 0, image) {
                    let mut src_expr = rm.read_expr();
                    if let Expr::Load { signed, .. } = &mut src_expr {
                        *signed = false;
                    }
                    let cast = Expr::Cast {
                        expr: Box::new(src_expr),
                        ty: CType::Int {
                            bits,
                            signed: false,
                        },
                        is_sext: false,
                    };
                    let stmt = IrStmt::Assign {
                        dst: VarId::Reg(reg),
                        bits,
                        value: cast,
                    };
                    return make(
                        &cur,
                        "movzx",
                        format!("{}, {}", reg_name(reg, bits, pfx.has_rex), rm.text()),
                        FlowKind::Fallthrough,
                        vec![stmt],
                        false,
                    );
                }
            }
            // MOVSX r, r/m8 (0F BE) and r, r/m16 (0F BF)
            0xBE | 0xBF => {
                let src_bits = if op2 == 0xBE { 8 } else { 16 };
                if let Some((reg, rm)) = decode_modrm(&mut cur, pfx, src_bits, addr, 0, image) {
                    let cast = Expr::Cast {
                        expr: Box::new(rm.read_expr()),
                        ty: CType::Int { bits, signed: true },
                        is_sext: true,
                    };
                    let stmt = IrStmt::Assign {
                        dst: VarId::Reg(reg),
                        bits,
                        value: cast,
                    };
                    return make(
                        &cur,
                        "movsx",
                        format!("{}, {}", reg_name(reg, bits, pfx.has_rex), rm.text()),
                        FlowKind::Fallthrough,
                        vec![stmt],
                        false,
                    );
                }
            }
            // Full SSE2 scalar float/double instructions:
            // MOVSD/MOVSS/MOVUPS/MOVUPD (0x10 load, 0x11 store), MOVAPS/MOVAPD (0x28, 0x29)
            0x10 | 0x11 | 0x28 | 0x29 => {
                let fbits = if pfx.rep_f3 { 32 } else { 64 };
                let is_store = op2 == 0x11 || op2 == 0x29;
                if let Some((reg, rm)) = decode_modrm(&mut cur, pfx, fbits, addr, 0, image) {
                    let xmm_dst = X86_XMM0 + reg;
                    let mnem = match (op2, pfx.rep_f2, pfx.rep_f3, pfx.op_size_16) {
                        (0x10 | 0x11, true, _, _) => "movsd",
                        (0x10 | 0x11, _, true, _) => "movss",
                        (0x10 | 0x11, _, _, true) => "movupd",
                        (0x10 | 0x11, _, _, _) => "movups",
                        (0x28 | 0x29, _, _, true) => "movapd",
                        _ => "movaps",
                    };
                    if is_store {
                        let stmt = match &rm {
                            RmOperand::Reg { id, .. } => IrStmt::Assign {
                                dst: VarId::Reg(X86_XMM0 + *id),
                                bits: fbits,
                                value: Expr::var(VarId::Reg(xmm_dst), fbits),
                            },
                            RmOperand::Mem { addr_expr, .. } => IrStmt::Store {
                                addr: addr_expr.clone(),
                                bits: fbits,
                                value: Expr::var(VarId::Reg(xmm_dst), fbits),
                            },
                        };
                        let rm_txt = match &rm {
                            RmOperand::Reg { id, .. } => format!("xmm{id}"),
                            RmOperand::Mem { text, .. } => text.clone(),
                        };
                        return make(
                            &cur,
                            mnem,
                            format!("{rm_txt}, xmm{reg}"),
                            FlowKind::Fallthrough,
                            vec![stmt],
                            false,
                        );
                    } else {
                        let src_val = read_xmm_operand(&rm, fbits, image);
                        let rm_txt = match &rm {
                            RmOperand::Reg { id, .. } => format!("xmm{id}"),
                            RmOperand::Mem { text, .. } => text.clone(),
                        };
                        return make(
                            &cur,
                            mnem,
                            format!("xmm{reg}, {rm_txt}"),
                            FlowKind::Fallthrough,
                            vec![IrStmt::Assign {
                                dst: VarId::Reg(xmm_dst),
                                bits: fbits,
                                value: src_val,
                            }],
                            false,
                        );
                    }
                }
            }
            // ANDPS/ANDPD (0x54): recognize sign-bit clear mask as `fabs` / `fabsf`.
            0x54 => {
                if let Some((reg, rm)) = decode_modrm(&mut cur, pfx, 64, addr, 0, image) {
                    let xmm_dst = X86_XMM0 + reg;
                    let fbits = if pfx.op_size_16 { 64 } else { 32 };
                    let mnem = if pfx.op_size_16 { "andpd" } else { "andps" };
                    let (rm_txt, ir) = match &rm {
                        RmOperand::Reg { id, .. } => (format!("xmm{id}"), vec![]),
                        RmOperand::Mem {
                            text, rip_target, ..
                        } => {
                            let is_abs_mask = rip_target.is_some_and(|va| {
                                if fbits == 64 {
                                    image.read_u64(va) == Some(0x7FFF_FFFF_FFFF_FFFF)
                                } else {
                                    image.read_u32(va) == Some(0x7FFF_FFFF)
                                }
                            });
                            let ir = if is_abs_mask {
                                vec![IrStmt::Assign {
                                    dst: VarId::Reg(xmm_dst),
                                    bits: fbits,
                                    value: Expr::Call {
                                        target: CallTarget::Direct {
                                            addr: 0,
                                            name: Some(if fbits == 64 {
                                                "fabs".into()
                                            } else {
                                                "fabsf".into()
                                            }),
                                        },
                                        args: vec![Expr::var(VarId::Reg(xmm_dst), fbits)],
                                        ret_bits: fbits,
                                    },
                                }]
                            } else {
                                vec![]
                            };
                            (text.clone(), ir)
                        }
                    };
                    return make(
                        &cur,
                        mnem,
                        format!("xmm{reg}, {rm_txt}"),
                        FlowKind::Fallthrough,
                        ir,
                        false,
                    );
                }
            }
            // XORPS/XORPD/PXOR (0x57, 0xEF): zeroing idiom `pxor xmm0, xmm0` -> `0.0`,
            // and sign-bit mask xor -> unary negation `-x`!
            0x57 | 0xEF => {
                if let Some((reg, rm)) = decode_modrm(&mut cur, pfx, 64, addr, 0, image) {
                    let xmm_dst = X86_XMM0 + reg;
                    let mnem = if op2 == 0xEF {
                        "pxor"
                    } else if pfx.op_size_16 {
                        "xorpd"
                    } else {
                        "xorps"
                    };
                    let (rm_txt, ir) = match &rm {
                        RmOperand::Reg { id, .. } if *id == reg => (
                            format!("xmm{id}"),
                            vec![IrStmt::Assign {
                                dst: VarId::Reg(xmm_dst),
                                bits: 64,
                                value: Expr::float(0.0, 64),
                            }],
                        ),
                        RmOperand::Reg { id, .. } => (format!("xmm{id}"), vec![]),
                        RmOperand::Mem {
                            text, rip_target, ..
                        } => {
                            let neg_bits = rip_target.and_then(|va| {
                                if pfx.op_size_16 && image.read_u64(va) == Some(0x8000_0000_0000_0000)
                                {
                                    Some(64u8)
                                } else if op2 == 0x57
                                    && !pfx.op_size_16
                                    && image.read_u32(va) == Some(0x8000_0000)
                                {
                                    Some(32u8)
                                } else {
                                    None
                                }
                            });
                            let ir = if let Some(fbits) = neg_bits {
                                vec![IrStmt::Assign {
                                    dst: VarId::Reg(xmm_dst),
                                    bits: fbits,
                                    value: Expr::Unary {
                                        op: UnOp::Neg,
                                        expr: Box::new(Expr::var(VarId::Reg(xmm_dst), fbits)),
                                        bits: fbits,
                                    },
                                }]
                            } else {
                                vec![]
                            };
                            (text.clone(), ir)
                        }
                    };
                    return make(
                        &cur,
                        mnem,
                        format!("xmm{reg}, {rm_txt}"),
                        FlowKind::Fallthrough,
                        ir,
                        false,
                    );
                }
            }
            // Scalar float/double SQRT (0x51): SQRTSD / SQRTSS -> `sqrt` / `sqrtf`
            0x51 if pfx.rep_f2 || pfx.rep_f3 => {
                let fbits = if pfx.rep_f3 { 32 } else { 64 };
                if let Some((reg, rm)) = decode_modrm(&mut cur, pfx, fbits, addr, 0, image) {
                    let xmm_dst = X86_XMM0 + reg;
                    let mnem = if fbits == 32 { "sqrtss" } else { "sqrtsd" };
                    let src = read_xmm_operand(&rm, fbits, image);
                    let rm_txt = match &rm {
                        RmOperand::Reg { id, .. } => format!("xmm{id}"),
                        RmOperand::Mem { text, .. } => text.clone(),
                    };
                    let val = Expr::Call {
                        target: CallTarget::Direct {
                            addr: 0,
                            name: Some(if fbits == 64 {
                                "sqrt".into()
                            } else {
                                "sqrtf".into()
                            }),
                        },
                        args: vec![src],
                        ret_bits: fbits,
                    };
                    return make(
                        &cur,
                        mnem,
                        format!("xmm{reg}, {rm_txt}"),
                        FlowKind::Fallthrough,
                        vec![IrStmt::Assign {
                            dst: VarId::Reg(xmm_dst),
                            bits: fbits,
                            value: val,
                        }],
                        false,
                    );
                }
            }
            // Scalar float/double MIN (0x5D) / MAX (0x5F) -> `fmin`/`fminf`/`fmax`/`fmaxf`
            0x5D | 0x5F if pfx.rep_f2 || pfx.rep_f3 => {
                let fbits = if pfx.rep_f3 { 32 } else { 64 };
                if let Some((reg, rm)) = decode_modrm(&mut cur, pfx, fbits, addr, 0, image) {
                    let xmm_dst = X86_XMM0 + reg;
                    let (base_m, fn_name) = match (op2, fbits) {
                        (0x5D, 64) => ("minsd", "fmin"),
                        (0x5D, _) => ("minss", "fminf"),
                        (0x5F, 64) => ("maxsd", "fmax"),
                        _ => ("maxss", "fmaxf"),
                    };
                    let rhs = read_xmm_operand(&rm, fbits, image);
                    let rm_txt = match &rm {
                        RmOperand::Reg { id, .. } => format!("xmm{id}"),
                        RmOperand::Mem { text, .. } => text.clone(),
                    };
                    let val = Expr::Call {
                        target: CallTarget::Direct {
                            addr: 0,
                            name: Some(fn_name.into()),
                        },
                        args: vec![Expr::var(VarId::Reg(xmm_dst), fbits), rhs],
                        ret_bits: fbits,
                    };
                    return make(
                        &cur,
                        base_m,
                        format!("xmm{reg}, {rm_txt}"),
                        FlowKind::Fallthrough,
                        vec![IrStmt::Assign {
                            dst: VarId::Reg(xmm_dst),
                            bits: fbits,
                            value: val,
                        }],
                        false,
                    );
                }
            }
            // Scalar float/double arithmetic: ADD(0x58), MUL(0x59), SUB(0x5C), DIV(0x5E)
            0x58 | 0x59 | 0x5C | 0x5E if pfx.rep_f2 || pfx.rep_f3 => {
                let fbits = if pfx.rep_f3 { 32 } else { 64 };
                if let Some((reg, rm)) = decode_modrm(&mut cur, pfx, fbits, addr, 0, image) {
                    let xmm_dst = X86_XMM0 + reg;
                    let (base_m, bop) = match op2 {
                        0x58 => ("add", BinOp::FAdd),
                        0x59 => ("mul", BinOp::FMul),
                        0x5C => ("sub", BinOp::FSub),
                        0x5E => ("div", BinOp::FDiv),
                        _ => unreachable!(),
                    };
                    let mnem = format!("{base_m}{}", if fbits == 32 { "ss" } else { "sd" });
                    let rhs = read_xmm_operand(&rm, fbits, image);
                    let rm_txt = match &rm {
                        RmOperand::Reg { id, .. } => format!("xmm{id}"),
                        RmOperand::Mem { text, .. } => text.clone(),
                    };
                    let val = Expr::Binary {
                        op: bop,
                        lhs: Box::new(Expr::var(VarId::Reg(xmm_dst), fbits)),
                        rhs: Box::new(rhs),
                        bits: fbits,
                    };
                    return make(
                        &cur,
                        &mnem,
                        format!("xmm{reg}, {rm_txt}"),
                        FlowKind::Fallthrough,
                        vec![IrStmt::Assign {
                            dst: VarId::Reg(xmm_dst),
                            bits: fbits,
                            value: val,
                        }],
                        false,
                    );
                }
            }
            // UCOMISD/UCOMISS/COMISD/COMISS (0x2E, 0x2F)
            0x2E | 0x2F => {
                let fbits = if pfx.op_size_16 { 64 } else { 32 };
                if let Some((reg, rm)) = decode_modrm(&mut cur, pfx, fbits, addr, 0, image) {
                    let xmm_lhs = X86_XMM0 + reg;
                    let mnem = match (op2, pfx.op_size_16) {
                        (0x2E, true) => "ucomisd",
                        (0x2E, false) => "ucomiss",
                        (0x2F, true) => "comisd",
                        _ => "comiss",
                    };
                    let rhs = read_xmm_operand(&rm, fbits, image);
                    let rm_txt = match &rm {
                        RmOperand::Reg { id, .. } => format!("xmm{id}"),
                        RmOperand::Mem { text, .. } => text.clone(),
                    };
                    return make(
                        &cur,
                        mnem,
                        format!("xmm{reg}, {rm_txt}"),
                        FlowKind::Fallthrough,
                        vec![IrStmt::SetFlags {
                            lhs: Expr::var(VarId::Reg(xmm_lhs), fbits),
                            rhs,
                            kind: FlagKind::Cmp,
                        }],
                        false,
                    );
                }
            }
            // CVTSI2SD / CVTSI2SS (0x2A): int -> double/float
            0x2A if pfx.rep_f2 || pfx.rep_f3 => {
                let fbits = if pfx.rep_f3 { 32 } else { 64 };
                let ibits = if pfx.rex_w() { 64 } else { 32 };
                if let Some((reg, rm)) = decode_modrm(&mut cur, pfx, ibits, addr, 0, image) {
                    let xmm_dst = X86_XMM0 + reg;
                    let mnem = if fbits == 32 { "cvtsi2ss" } else { "cvtsi2sd" };
                    let val = Expr::Cast {
                        expr: Box::new(rm.read_expr()),
                        ty: CType::Float { bits: fbits },
                        is_sext: true,
                    };
                    return make(
                        &cur,
                        mnem,
                        format!("xmm{reg}, {}", rm.text()),
                        FlowKind::Fallthrough,
                        vec![IrStmt::Assign {
                            dst: VarId::Reg(xmm_dst),
                            bits: fbits,
                            value: val,
                        }],
                        false,
                    );
                }
            }
            // CVTTSD2SI / CVTTSS2SI (0x2C): double/float -> int
            0x2C if pfx.rep_f2 || pfx.rep_f3 => {
                let fbits = if pfx.rep_f3 { 32 } else { 64 };
                let ibits = if pfx.rex_w() { 64 } else { 32 };
                if let Some((reg, rm)) = decode_modrm(&mut cur, pfx, fbits, addr, 0, image) {
                    let mnem = if fbits == 32 { "cvttss2si" } else { "cvttsd2si" };
                    let src = read_xmm_operand(&rm, fbits, image);
                    let rm_txt = match &rm {
                        RmOperand::Reg { id, .. } => format!("xmm{id}"),
                        RmOperand::Mem { text, .. } => text.clone(),
                    };
                    let val = Expr::Cast {
                        expr: Box::new(src),
                        ty: CType::Int {
                            bits: ibits,
                            signed: true,
                        },
                        is_sext: true,
                    };
                    return make(
                        &cur,
                        mnem,
                        format!("{}, {rm_txt}", reg_name(reg, ibits, pfx.has_rex)),
                        FlowKind::Fallthrough,
                        vec![IrStmt::Assign {
                            dst: VarId::Reg(reg),
                            bits: ibits,
                            value: val,
                        }],
                        false,
                    );
                }
            }
            // CVTSD2SS / CVTSS2SD (0x5A): double <-> float
            0x5A if pfx.rep_f2 || pfx.rep_f3 => {
                let (src_bits, dst_bits, mnem) = if pfx.rep_f2 {
                    (64, 32, "cvtsd2ss")
                } else {
                    (32, 64, "cvtss2sd")
                };
                if let Some((reg, rm)) = decode_modrm(&mut cur, pfx, src_bits, addr, 0, image) {
                    let xmm_dst = X86_XMM0 + reg;
                    let src = read_xmm_operand(&rm, src_bits, image);
                    let rm_txt = match &rm {
                        RmOperand::Reg { id, .. } => format!("xmm{id}"),
                        RmOperand::Mem { text, .. } => text.clone(),
                    };
                    let val = Expr::Cast {
                        expr: Box::new(src),
                        ty: CType::Float { bits: dst_bits },
                        is_sext: false,
                    };
                    return make(
                        &cur,
                        mnem,
                        format!("xmm{reg}, {rm_txt}"),
                        FlowKind::Fallthrough,
                        vec![IrStmt::Assign {
                            dst: VarId::Reg(xmm_dst),
                            bits: dst_bits,
                            value: val,
                        }],
                        false,
                    );
                }
            }
            // MOVD / MOVQ (0x6E xmm <- r/m, 66 0F 7E r/m <- xmm, F3 0F 7E xmm <- xmm/m64, 66 0F D6 xmm/m64 <- xmm)
            0x6E | 0x7E | 0xD6 => {
                let is_movq_load = op2 == 0x7E && pfx.rep_f3;
                let is_movq_store = op2 == 0xD6 && pfx.op_size_16;
                let ob = if is_movq_load || is_movq_store || pfx.rex_w() {
                    64
                } else {
                    32
                };
                if let Some((reg, rm)) = decode_modrm(&mut cur, pfx, ob, addr, 0, image) {
                    let mnem = if ob == 64 { "movq" } else { "movd" };
                    let xmm_r = X86_XMM0 + reg;
                    let ir = if op2 == 0x6E || is_movq_load {
                        vec![IrStmt::Assign {
                            dst: VarId::Reg(xmm_r),
                            bits: ob,
                            value: if is_movq_load {
                                read_xmm_operand(&rm, 64, image)
                            } else {
                                rm.read_expr()
                            },
                        }]
                    } else {
                        vec![rm.write_stmt(Expr::var(VarId::Reg(xmm_r), ob))]
                    };
                    let op_str = if op2 == 0x6E || is_movq_load {
                        format!("xmm{reg}, {}", rm.text())
                    } else {
                        format!("{}, xmm{reg}", rm.text())
                    };
                    return make(&cur, mnem, op_str, FlowKind::Fallthrough, ir, false);
                }
            }
            // Common packed SSE2 integer ops (punpckldq 0x62, paddd 0xFE, psubd 0xFA, paddq 0xD4)
            0x62 | 0xFE | 0xFA | 0xD4 if pfx.op_size_16 => {
                if let Some((reg, rm)) = decode_modrm(&mut cur, pfx, 128, addr, 0, image) {
                    let mnem = match op2 {
                        0x62 => "punpckldq",
                        0xFE => "paddd",
                        0xFA => "psubd",
                        _ => "paddq",
                    };
                    let rm_txt = match &rm {
                        RmOperand::Reg { id, .. } => format!("xmm{id}"),
                        RmOperand::Mem { text, .. } => text.clone(),
                    };
                    return make(
                        &cur,
                        mnem,
                        format!("xmm{reg}, {rm_txt}"),
                        FlowKind::Fallthrough,
                        vec![],
                        false,
                    );
                }
            }
            _ => {}
        }
        return fallback_byte(addr, bytes);
    }

    // 1-byte opcodes
    match op {
        // ALU r/m, r and r, r/m and AL/rAX, imm (0x00..=0x3D)
        0x00..=0x3D if (op & 7) <= 5 => {
            let group = (op >> 3) & 7;
            let (mnem, binop) = alu_info(group);
            let sub = op & 7;
            match sub {
                0 | 1 => {
                    let ob = if sub == 0 { 8 } else { bits };
                    if let Some((reg, rm)) = decode_modrm(&mut cur, pfx, ob, addr, 0, image) {
                        let lhs = rm.read_expr();
                        let rhs = Expr::var(VarId::Reg(reg), ob);
                        let ir = lift_alu_rm(&rm, lhs, rhs, binop, ob);
                        return make(
                            &cur,
                            mnem,
                            format!("{}, {}", rm.text(), reg_name(reg, ob, pfx.has_rex)),
                            FlowKind::Fallthrough,
                            ir,
                            false,
                        );
                    }
                }
                2 | 3 => {
                    let ob = if sub == 2 { 8 } else { bits };
                    if let Some((reg, rm)) = decode_modrm(&mut cur, pfx, ob, addr, 0, image) {
                        let dst_rm = RmOperand::Reg {
                            id: reg,
                            bits: ob,
                            text: reg_name(reg, ob, pfx.has_rex).to_string(),
                        };
                        let lhs = dst_rm.read_expr();
                        let rhs = rm.read_expr();
                        let ir = lift_alu_rm(&dst_rm, lhs, rhs, binop, ob);
                        return make(
                            &cur,
                            mnem,
                            format!("{}, {}", reg_name(reg, ob, pfx.has_rex), rm.text()),
                            FlowKind::Fallthrough,
                            ir,
                            false,
                        );
                    }
                }
                4 | 5 => {
                    let ob = if sub == 4 { 8 } else { bits };
                    let imm = if sub == 4 {
                        cur.next_i8().map(|v| v as i64)
                    } else if ob == 16 {
                        cur.next_u16().map(|v| v as i16 as i64)
                    } else {
                        cur.next_i32().map(|v| v as i64)
                    };
                    if let Some(imm) = imm {
                        let dst_rm = RmOperand::Reg {
                            id: X86_RAX,
                            bits: ob,
                            text: reg_name(X86_RAX, ob, pfx.has_rex).to_string(),
                        };
                        let lhs = dst_rm.read_expr();
                        let rhs = Expr::int(imm, ob);
                        let ir = lift_alu_rm(&dst_rm, lhs, rhs, binop, ob);
                        return make(
                            &cur,
                            mnem,
                            format!("{}, {imm:#x}", reg_name(X86_RAX, ob, pfx.has_rex)),
                            FlowKind::Fallthrough,
                            ir,
                            false,
                        );
                    }
                }
                _ => {}
            }
        }

        // PUSH r64 (50..=57)
        0x50..=0x57 => {
            let r = (op - 0x50) as u16 + pfx.rex_b();
            let sp = Expr::var(VarId::Reg(X86_RSP), 64);
            let new_sp = Expr::Binary {
                op: BinOp::Sub,
                lhs: Box::new(sp),
                rhs: Box::new(Expr::int(8, 64)),
                bits: 64,
            };
            let ir = vec![
                IrStmt::Assign {
                    dst: VarId::Reg(X86_RSP),
                    bits: 64,
                    value: new_sp,
                },
                IrStmt::Store {
                    addr: Expr::var(VarId::Reg(X86_RSP), 64),
                    bits: 64,
                    value: Expr::var(VarId::Reg(r), 64),
                },
            ];
            return make(
                &cur,
                "push",
                REG64[r as usize].to_string(),
                FlowKind::Fallthrough,
                ir,
                false,
            );
        }

        // POP r64 (58..=5F)
        0x58..=0x5F => {
            let r = (op - 0x58) as u16 + pfx.rex_b();
            let sp = Expr::var(VarId::Reg(X86_RSP), 64);
            let ir = vec![
                IrStmt::Assign {
                    dst: VarId::Reg(r),
                    bits: 64,
                    value: Expr::Load {
                        addr: Box::new(sp.clone()),
                        bits: 64,
                        signed: true,
                    },
                },
                IrStmt::Assign {
                    dst: VarId::Reg(X86_RSP),
                    bits: 64,
                    value: Expr::Binary {
                        op: BinOp::Add,
                        lhs: Box::new(sp),
                        rhs: Box::new(Expr::int(8, 64)),
                        bits: 64,
                    },
                },
            ];
            return make(
                &cur,
                "pop",
                REG64[r as usize].to_string(),
                FlowKind::Fallthrough,
                ir,
                false,
            );
        }

        // MOVSXD r64, r/m32 (0x63)
        0x63 => {
            if let Some((reg, rm)) = decode_modrm(&mut cur, pfx, 32, addr, 0, image) {
                let dst_bits = if pfx.rex_w() { 64 } else { 32 };
                let val = if dst_bits == 64 {
                    Expr::Cast {
                        expr: Box::new(rm.read_expr()),
                        ty: CType::i64(),
                        is_sext: true,
                    }
                } else {
                    rm.read_expr()
                };
                let stmt = IrStmt::Assign {
                    dst: VarId::Reg(reg),
                    bits: dst_bits,
                    value: val,
                };
                return make(
                    &cur,
                    "movsxd",
                    format!("{}, {}", reg_name(reg, dst_bits, pfx.has_rex), rm.text()),
                    FlowKind::Fallthrough,
                    vec![stmt],
                    false,
                );
            }
        }

        // IMUL r, r/m, imm32 (0x69) or imm8 (0x6B)
        0x69 | 0x6B => {
            let imm_sz = if op == 0x6B {
                1
            } else if bits == 16 {
                2
            } else {
                4
            };
            if let Some((reg, rm)) = decode_modrm(&mut cur, pfx, bits, addr, imm_sz, image) {
                let imm = match imm_sz {
                    1 => cur.next_i8().map(|v| v as i64),
                    2 => cur.next_u16().map(|v| v as i16 as i64),
                    _ => cur.next_i32().map(|v| v as i64),
                };
                if let Some(imm) = imm {
                    let val = Expr::Binary {
                        op: BinOp::Mul,
                        lhs: Box::new(rm.read_expr()),
                        rhs: Box::new(Expr::int(imm, bits)),
                        bits,
                    };
                    let stmt = IrStmt::Assign {
                        dst: VarId::Reg(reg),
                        bits,
                        value: val,
                    };
                    return make(
                        &cur,
                        "imul",
                        format!(
                            "{}, {}, {imm:#x}",
                            reg_name(reg, bits, pfx.has_rex),
                            rm.text()
                        ),
                        FlowKind::Fallthrough,
                        vec![stmt],
                        false,
                    );
                }
            }
        }

        // Jcc rel8 (70..=7F)
        0x70..=0x7F => {
            if let Some(rel) = cur.next_i8() {
                let target = (addr as i64)
                    .wrapping_add(cur.pos as i64)
                    .wrapping_add(rel as i64) as u64;
                let (suffix, cc) = cc_info(op & 0xF);
                return make(
                    &cur,
                    &format!("j{suffix}"),
                    format!("{target:#x}"),
                    FlowKind::CondBranch {
                        target,
                        cond: Expr::FlagCond(cc),
                    },
                    vec![],
                    false,
                );
            }
        }

        // ALU r/m, imm (80, 81, 83)
        0x80 | 0x81 | 0x83 => {
            let ob = if op == 0x80 { 8 } else { bits };
            let imm_sz = if op == 0x80 || op == 0x83 {
                1
            } else if ob == 16 {
                2
            } else {
                4
            };
            if let Some((reg_ext, rm)) = decode_modrm(&mut cur, pfx, ob, addr, imm_sz, image) {
                let imm = match imm_sz {
                    1 => cur.next_i8().map(|v| v as i64),
                    2 => cur.next_u16().map(|v| v as i16 as i64),
                    _ => cur.next_i32().map(|v| v as i64),
                };
                if let Some(imm) = imm {
                    let (mnem, binop) = alu_info((reg_ext & 7) as u8);
                    let lhs = rm.read_expr();
                    let rhs = Expr::int(imm, ob);
                    let ir = lift_alu_rm(&rm, lhs, rhs, binop, ob);
                    return make(
                        &cur,
                        mnem,
                        format!("{}, {imm:#x}", rm.text()),
                        FlowKind::Fallthrough,
                        ir,
                        false,
                    );
                }
            }
        }

        // TEST r/m, r (84, 85)
        0x84 | 0x85 => {
            let ob = if op == 0x84 { 8 } else { bits };
            if let Some((reg, rm)) = decode_modrm(&mut cur, pfx, ob, addr, 0, image) {
                let ir = vec![IrStmt::SetFlags {
                    lhs: rm.read_expr(),
                    rhs: Expr::var(VarId::Reg(reg), ob),
                    kind: FlagKind::Test,
                }];
                return make(
                    &cur,
                    "test",
                    format!("{}, {}", rm.text(), reg_name(reg, ob, pfx.has_rex)),
                    FlowKind::Fallthrough,
                    ir,
                    false,
                );
            }
        }

        // MOV r/m, r (88, 89)
        0x88 | 0x89 => {
            let ob = if op == 0x88 { 8 } else { bits };
            if let Some((reg, rm)) = decode_modrm(&mut cur, pfx, ob, addr, 0, image) {
                let ir = if matches!(rm, RmOperand::Mem { is_seg_tls: true, .. }) {
                    vec![] // Skip TLS canary store noise
                } else {
                    vec![rm.write_stmt(Expr::var(VarId::Reg(reg), ob))]
                };
                return make(
                    &cur,
                    "mov",
                    format!("{}, {}", rm.text(), reg_name(reg, ob, pfx.has_rex)),
                    FlowKind::Fallthrough,
                    ir,
                    false,
                );
            }
        }

        // MOV r, r/m (8A, 8B)
        0x8A | 0x8B => {
            let ob = if op == 0x8A { 8 } else { bits };
            if let Some((reg, rm)) = decode_modrm(&mut cur, pfx, ob, addr, 0, image) {
                let is_tls = matches!(rm, RmOperand::Mem { is_seg_tls: true, .. });
                let val = if is_tls {
                    Expr::GlobalSym {
                        name: "__stack_canary".into(),
                        addr: 0,
                    }
                } else {
                    rm.read_expr()
                };
                let ir = vec![IrStmt::Assign {
                    dst: VarId::Reg(reg),
                    bits: ob,
                    value: val,
                }];
                return make(
                    &cur,
                    "mov",
                    format!("{}, {}", reg_name(reg, ob, pfx.has_rex), rm.text()),
                    FlowKind::Fallthrough,
                    ir,
                    false,
                );
            }
        }

        // LEA r, [mem] (8D)
        0x8D => {
            if let Some((reg, rm)) = decode_modrm(&mut cur, pfx, bits, addr, 0, image) {
                if let RmOperand::Mem {
                    addr_expr, text, ..
                } = rm
                {
                    let stmt = IrStmt::Assign {
                        dst: VarId::Reg(reg),
                        bits,
                        value: addr_expr,
                    };
                    let clean_mem = text
                        .split_once('[')
                        .map(|(_, rest)| format!("[{rest}"))
                        .unwrap_or(text);
                    return make(
                        &cur,
                        "lea",
                        format!("{}, {clean_mem}", reg_name(reg, bits, pfx.has_rex)),
                        FlowKind::Fallthrough,
                        vec![stmt],
                        false,
                    );
                }
            }
        }

        // NOP (0x90 without REX.B) / XCHG
        0x90 if pfx.rex_b() == 0 => {
            return make(&cur, "nop", String::new(), FlowKind::Fallthrough, vec![], true);
        }

        // CBW / CWDE / CDQE (0x98)
        0x98 => {
            let (mnem, src_bits, dst_bits) = if pfx.rex_w() {
                ("cdqe", 32, 64)
            } else if pfx.op_size_16 {
                ("cbw", 8, 16)
            } else {
                ("cwde", 16, 32)
            };
            let stmt = IrStmt::Assign {
                dst: VarId::Reg(X86_RAX),
                bits: dst_bits,
                value: Expr::Cast {
                    expr: Box::new(Expr::var(VarId::Reg(X86_RAX), src_bits)),
                    ty: CType::Int {
                        bits: dst_bits,
                        signed: true,
                    },
                    is_sext: true,
                },
            };
            return make(&cur, mnem, String::new(), FlowKind::Fallthrough, vec![stmt], false);
        }

        // CWD / CDQ / CQO (0x99): sign-extends RAX into RDX:RAX (prelude to IDIV).
        0x99 => {
            let mnem = if pfx.rex_w() {
                "cqo"
            } else if pfx.op_size_16 {
                "cwd"
            } else {
                "cdq"
            };
            // Represented as nop since our IDIV lifter reads RAX directly without duplicating sign bit.
            return make(&cur, mnem, String::new(), FlowKind::Fallthrough, vec![], true);
        }

        // TEST AL/rAX, imm (A8, A9)
        0xA8 | 0xA9 => {
            let ob = if op == 0xA8 { 8 } else { bits };
            let imm = if op == 0xA8 {
                cur.next_i8().map(|v| v as i64)
            } else if ob == 16 {
                cur.next_u16().map(|v| v as i16 as i64)
            } else {
                cur.next_i32().map(|v| v as i64)
            };
            if let Some(imm) = imm {
                let ir = vec![IrStmt::SetFlags {
                    lhs: Expr::var(VarId::Reg(X86_RAX), ob),
                    rhs: Expr::int(imm, ob),
                    kind: FlagKind::Test,
                }];
                return make(
                    &cur,
                    "test",
                    format!("{}, {imm:#x}", reg_name(X86_RAX, ob, pfx.has_rex)),
                    FlowKind::Fallthrough,
                    ir,
                    false,
                );
            }
        }

        // MOV r8, imm8 (B0..=B7)
        0xB0..=0xB7 => {
            if let Some(imm) = cur.next_u8() {
                let r = (op - 0xB0) as u16 + pfx.rex_b();
                let stmt = IrStmt::Assign {
                    dst: VarId::Reg(r),
                    bits: 8,
                    value: Expr::int(imm as i8 as i64, 8),
                };
                return make(
                    &cur,
                    "mov",
                    format!("{}, {imm:#x}", reg_name(r, 8, pfx.has_rex)),
                    FlowKind::Fallthrough,
                    vec![stmt],
                    false,
                );
            }
        }

        // MOV r, imm (B8..=BF)
        0xB8..=0xBF => {
            let r = (op - 0xB8) as u16 + pfx.rex_b();
            let imm = if pfx.rex_w() {
                cur.next_u64().map(|v| v as i64)
            } else if bits == 16 {
                cur.next_u16().map(|v| v as i16 as i64)
            } else {
                cur.next_i32().map(|v| v as i64)
            };
            if let Some(imm) = imm {
                let stmt = IrStmt::Assign {
                    dst: VarId::Reg(r),
                    bits,
                    value: Expr::int(imm, bits),
                };
                return make(
                    &cur,
                    "mov",
                    format!("{}, {imm:#x}", reg_name(r, bits, pfx.has_rex)),
                    FlowKind::Fallthrough,
                    vec![stmt],
                    false,
                );
            }
        }

        // Shifts by imm8 (C0, C1), by 1 (D0, D1), by CL (D2, D3)
        0xC0 | 0xC1 | 0xD0 | 0xD1 | 0xD2 | 0xD3 => {
            let ob = if matches!(op, 0xC0 | 0xD0 | 0xD2) { 8 } else { bits };
            let imm_sz = if matches!(op, 0xC0 | 0xC1) { 1 } else { 0 };
            if let Some((reg_ext, rm)) = decode_modrm(&mut cur, pfx, ob, addr, imm_sz, image) {
                let (cnt_expr, cnt_text) = match op {
                    0xC0 | 0xC1 => {
                        let Some(c) = cur.next_u8() else {
                            return fallback_byte(addr, bytes);
                        };
                        (Expr::int(c as i64, 8), format!("{c:#x}"))
                    }
                    0xD0 | 0xD1 => (Expr::int(1, 8), "1".into()),
                    _ => (Expr::var(VarId::Reg(X86_RCX), 8), "cl".into()),
                };
                let (mnem, binop) = match reg_ext & 7 {
                    4 | 6 => ("shl", Some(BinOp::Shl)),
                    5 => ("shr", Some(BinOp::Shr)),
                    7 => ("sar", Some(BinOp::Sar)),
                    0 => ("rol", None),
                    1 => ("ror", None),
                    _ => ("shift", None),
                };
                let ir = if let Some(bop) = binop {
                    let res = Expr::Binary {
                        op: bop,
                        lhs: Box::new(rm.read_expr()),
                        rhs: Box::new(cnt_expr),
                        bits: ob,
                    };
                    vec![rm.write_stmt(res)]
                } else {
                    vec![]
                };
                return make(
                    &cur,
                    mnem,
                    format!("{}, {cnt_text}", rm.text()),
                    FlowKind::Fallthrough,
                    ir,
                    false,
                );
            }
        }

        // RET (C3) and RET imm16 (C2)
        0xC3 => {
            return make(
                &cur,
                "ret",
                String::new(),
                FlowKind::Return,
                vec![],
                false,
            );
        }
        0xC2 => {
            if let Some(imm) = cur.next_u16() {
                return make(
                    &cur,
                    "ret",
                    format!("{imm:#x}"),
                    FlowKind::Return,
                    vec![],
                    false,
                );
            }
        }

        // MOV r/m, imm (C6 /0, C7 /0)
        0xC6 | 0xC7 => {
            let ob = if op == 0xC6 { 8 } else { bits };
            let imm_sz = if op == 0xC6 {
                1
            } else if ob == 16 {
                2
            } else {
                4
            };
            if let Some((reg_ext, rm)) = decode_modrm(&mut cur, pfx, ob, addr, imm_sz, image) {
                if (reg_ext & 7) == 0 {
                    let imm = match imm_sz {
                        1 => cur.next_i8().map(|v| v as i64),
                        2 => cur.next_u16().map(|v| v as i16 as i64),
                        _ => cur.next_i32().map(|v| v as i64),
                    };
                    if let Some(imm) = imm {
                        let stmt = rm.write_stmt(Expr::int(imm, ob));
                        return make(
                            &cur,
                            "mov",
                            format!("{}, {imm:#x}", rm.text()),
                            FlowKind::Fallthrough,
                            vec![stmt],
                            false,
                        );
                    }
                }
            }
        }

        // LEAVE (C9): rsp = rbp; rbp = *(rsp); rsp += 8
        0xC9 => {
            let ir = vec![
                IrStmt::Assign {
                    dst: VarId::Reg(X86_RSP),
                    bits: 64,
                    value: Expr::var(VarId::Reg(X86_RBP), 64),
                },
                IrStmt::Assign {
                    dst: VarId::Reg(X86_RBP),
                    bits: 64,
                    value: Expr::Load {
                        addr: Box::new(Expr::var(VarId::Reg(X86_RSP), 64)),
                        bits: 64,
                        signed: true,
                    },
                },
                IrStmt::Assign {
                    dst: VarId::Reg(X86_RSP),
                    bits: 64,
                    value: Expr::Binary {
                        op: BinOp::Add,
                        lhs: Box::new(Expr::var(VarId::Reg(X86_RSP), 64)),
                        rhs: Box::new(Expr::int(8, 64)),
                        bits: 64,
                    },
                },
            ];
            return make(
                &cur,
                "leave",
                String::new(),
                FlowKind::Fallthrough,
                ir,
                false,
            );
        }

        // INT3 (CC)
        0xCC => {
            return make(&cur, "int3", String::new(), FlowKind::Trap, vec![], false);
        }

        // CALL rel32 (E8)
        0xE8 => {
            let rel_pos = cur.pos;
            if let Some(rel) = cur.next_i32() {
                let mut target = (addr as i64)
                    .wrapping_add(cur.pos as i64)
                    .wrapping_add(rel as i64) as u64;
                let mut sym_name = image.symbol_at(target).map(|s| s.name.clone());

                // Check relocation in rel32 bytes (critical for .o object files!)
                let rel_va = addr + rel_pos as u64;
                if let Some(r) = image.relocation_in_range(rel_va, rel_va + 4) {
                    sym_name = Some(r.symbol_name.clone());
                    if let Some(ta) = r.target_addr {
                        target = ta;
                    }
                }

                let op_text = if let Some(ref name) = sym_name {
                    format!("{target:#x} <{name}>")
                } else {
                    format!("{target:#x}")
                };

                let stmt = IrStmt::CallStmt {
                    target: CallTarget::Direct {
                        addr: target,
                        name: sym_name,
                    },
                    args: vec![],
                    ret_dst: Some((VarId::Reg(X86_RAX), 64)),
                };
                return make(&cur, "call", op_text, FlowKind::Call, vec![stmt], false);
            }
        }

        // JMP rel32 (E9) and JMP rel8 (EB)
        0xE9 | 0xEB => {
            let rel_pos = cur.pos;
            let rel = if op == 0xE9 {
                cur.next_i32().map(|v| v as i64)
            } else {
                cur.next_i8().map(|v| v as i64)
            };
            if let Some(rel) = rel {
                let target = (addr as i64)
                    .wrapping_add(cur.pos as i64)
                    .wrapping_add(rel) as u64;
                let mut tail_sym: Option<String> = None;
                if op == 0xE9 {
                    let rel_va = addr + rel_pos as u64;
                    if let Some(r) = image.relocation_in_range(rel_va, rel_va + 4) {
                        tail_sym = Some(r.symbol_name.clone());
                    }
                }
                if let Some(name) = tail_sym {
                    // Tail call via relocatable jmp
                    let call = IrStmt::CallStmt {
                        target: CallTarget::Direct {
                            addr: target,
                            name: Some(name.clone()),
                        },
                        args: vec![],
                        ret_dst: Some((VarId::Reg(X86_RAX), 64)),
                    };
                    return make(
                        &cur,
                        "jmp",
                        format!("{target:#x} <{name}>"),
                        FlowKind::Return,
                        vec![call],
                        false,
                    );
                }
                return make(
                    &cur,
                    "jmp",
                    format!("{target:#x}"),
                    FlowKind::Jump(target),
                    vec![],
                    false,
                );
            }
        }

        // Unary / Mul / Div / Test imm: F6 (8-bit), F7 (16/32/64-bit)
        0xF6 | 0xF7 => {
            let ob = if op == 0xF6 { 8 } else { bits };
            // Peek ModRM reg field to know if an immediate follows (/0 or /1 is TEST r/m, imm).
            let reg_ext_peek = cur.peek().map(|b| (b >> 3) & 7).unwrap_or(0);
            let imm_sz = if reg_ext_peek <= 1 {
                if ob == 8 {
                    1
                } else if ob == 16 {
                    2
                } else {
                    4
                }
            } else {
                0
            };
            if let Some((reg_ext, rm)) = decode_modrm(&mut cur, pfx, ob, addr, imm_sz, image) {
                match reg_ext & 7 {
                    0 | 1 => {
                        let imm = match imm_sz {
                            1 => cur.next_i8().map(|v| v as i64),
                            2 => cur.next_u16().map(|v| v as i16 as i64),
                            _ => cur.next_i32().map(|v| v as i64),
                        };
                        if let Some(imm) = imm {
                            let ir = vec![IrStmt::SetFlags {
                                lhs: rm.read_expr(),
                                rhs: Expr::int(imm, ob),
                                kind: FlagKind::Test,
                            }];
                            return make(
                                &cur,
                                "test",
                                format!("{}, {imm:#x}", rm.text()),
                                FlowKind::Fallthrough,
                                ir,
                                false,
                            );
                        }
                    }
                    2 => {
                        let res = Expr::Unary {
                            op: UnOp::BitNot,
                            expr: Box::new(rm.read_expr()),
                            bits: ob,
                        };
                        return make(
                            &cur,
                            "not",
                            rm.text().to_string(),
                            FlowKind::Fallthrough,
                            vec![rm.write_stmt(res)],
                            false,
                        );
                    }
                    3 => {
                        let res = Expr::Unary {
                            op: UnOp::Neg,
                            expr: Box::new(rm.read_expr()),
                            bits: ob,
                        };
                        let stmt = rm.write_stmt(res.clone());
                        let flg = IrStmt::SetFlags {
                            lhs: res,
                            rhs: Expr::int(0, ob),
                            kind: FlagKind::Value,
                        };
                        return make(
                            &cur,
                            "neg",
                            rm.text().to_string(),
                            FlowKind::Fallthrough,
                            vec![stmt, flg],
                            false,
                        );
                    }
                    4 | 5 => {
                        // MUL / IMUL single operand: RDX:RAX = RAX * rm
                        let mnem = if (reg_ext & 7) == 4 { "mul" } else { "imul" };
                        let prod = Expr::Binary {
                            op: BinOp::Mul,
                            lhs: Box::new(Expr::var(VarId::Reg(X86_RAX), ob)),
                            rhs: Box::new(rm.read_expr()),
                            bits: ob,
                        };
                        return make(
                            &cur,
                            mnem,
                            rm.text().to_string(),
                            FlowKind::Fallthrough,
                            vec![IrStmt::Assign {
                                dst: VarId::Reg(X86_RAX),
                                bits: ob,
                                value: prod,
                            }],
                            false,
                        );
                    }
                    6 | 7 => {
                        // DIV / IDIV: RAX = RAX / rm, RDX = RAX % rm
                        let is_signed = (reg_ext & 7) == 7;
                        let mnem = if is_signed { "idiv" } else { "div" };
                        let dividend = Expr::var(VarId::Reg(X86_RAX), ob);
                        let divisor = rm.read_expr();
                        let quot = Expr::Binary {
                            op: if is_signed { BinOp::SDiv } else { BinOp::UDiv },
                            lhs: Box::new(dividend.clone()),
                            rhs: Box::new(divisor.clone()),
                            bits: ob,
                        };
                        let rem = Expr::Binary {
                            op: if is_signed { BinOp::SRem } else { BinOp::URem },
                            lhs: Box::new(dividend),
                            rhs: Box::new(divisor),
                            bits: ob,
                        };
                        // Write RDX (remainder) before overwriting RAX (quotient) so both read original RAX!
                        let ir = vec![
                            IrStmt::Assign {
                                dst: VarId::Reg(X86_RDX),
                                bits: ob,
                                value: rem,
                            },
                            IrStmt::Assign {
                                dst: VarId::Reg(X86_RAX),
                                bits: ob,
                                value: quot,
                            },
                        ];
                        return make(
                            &cur,
                            mnem,
                            rm.text().to_string(),
                            FlowKind::Fallthrough,
                            ir,
                            false,
                        );
                    }
                    _ => {}
                }
            }
        }

        // INC / DEC / CALL r/m64 / JMP r/m64 / PUSH r/m64 (FE, FF)
        0xFE | 0xFF => {
            let ob = if op == 0xFE { 8 } else { bits };
            let reg_ext_peek = cur.peek().map(|b| (b >> 3) & 7).unwrap_or(0);
            let rm_bits = if op == 0xFF && matches!(reg_ext_peek, 2 | 4 | 6) {
                64
            } else {
                ob
            };
            if let Some((reg_ext, rm)) = decode_modrm(&mut cur, pfx, rm_bits, addr, 0, image) {
                match reg_ext & 7 {
                    0 | 1 => {
                        let is_inc = (reg_ext & 7) == 0;
                        let mnem = if is_inc { "inc" } else { "dec" };
                        let val = Expr::Binary {
                            op: if is_inc { BinOp::Add } else { BinOp::Sub },
                            lhs: Box::new(rm.read_expr()),
                            rhs: Box::new(Expr::int(1, rm_bits)),
                            bits: rm_bits,
                        };
                        let stmt = rm.write_stmt(val.clone());
                        let flg = IrStmt::SetFlags {
                            lhs: val,
                            rhs: Expr::int(0, rm_bits),
                            kind: FlagKind::Value,
                        };
                        return make(
                            &cur,
                            mnem,
                            rm.text().to_string(),
                            FlowKind::Fallthrough,
                            vec![stmt, flg],
                            false,
                        );
                    }
                    2 => {
                        // CALL r/m64 (direct GOT/IAT import call or indirect function pointer call)
                        let target = if let RmOperand::Mem {
                            rip_target: Some(va),
                            ..
                        } = &rm
                        {
                            if let Some(sym) = image.symbol_at(*va) {
                                CallTarget::Direct {
                                    addr: *va,
                                    name: Some(sym.name.clone()),
                                }
                            } else {
                                CallTarget::Indirect(Box::new(rm.read_expr()))
                            }
                        } else {
                            CallTarget::Indirect(Box::new(rm.read_expr()))
                        };
                        let stmt = IrStmt::CallStmt {
                            target,
                            args: vec![],
                            ret_dst: Some((VarId::Reg(X86_RAX), 64)),
                        };
                        return make(
                            &cur,
                            "call",
                            rm.text().to_string(),
                            FlowKind::Call,
                            vec![stmt],
                            false,
                        );
                    }
                    4 => {
                        return make(
                            &cur,
                            "jmp",
                            rm.text().to_string(),
                            FlowKind::IndirectJump(rm.read_expr()),
                            vec![],
                            false,
                        );
                    }
                    6 => {
                        let sp = Expr::var(VarId::Reg(X86_RSP), 64);
                        let ir = vec![
                            IrStmt::Assign {
                                dst: VarId::Reg(X86_RSP),
                                bits: 64,
                                value: Expr::Binary {
                                    op: BinOp::Sub,
                                    lhs: Box::new(sp),
                                    rhs: Box::new(Expr::int(8, 64)),
                                    bits: 64,
                                },
                            },
                            IrStmt::Store {
                                addr: Expr::var(VarId::Reg(X86_RSP), 64),
                                bits: 64,
                                value: rm.read_expr(),
                            },
                        ];
                        return make(
                            &cur,
                            "push",
                            rm.text().to_string(),
                            FlowKind::Fallthrough,
                            ir,
                            false,
                        );
                    }
                    _ => {}
                }
            }
        }

        _ => {}
    }

    fallback_byte(addr, bytes)
}

fn lift_alu_rm(
    rm: &RmOperand,
    lhs: Expr,
    rhs: Expr,
    binop: Option<BinOp>,
    bits: u8,
) -> Vec<IrStmt> {
    let Some(op) = binop else {
        // CMP
        return vec![IrStmt::SetFlags {
            lhs,
            rhs,
            kind: FlagKind::Cmp,
        }];
    };

    // Idiom: `xor reg, reg` or `sub reg, reg` => zero!
    if matches!(op, BinOp::BitXor | BinOp::Sub) && lhs == rhs {
        let zero = Expr::int(0, bits);
        return vec![
            rm.write_stmt(zero.clone()),
            IrStmt::SetFlags {
                lhs: zero.clone(),
                rhs: zero,
                kind: FlagKind::Value,
            },
        ];
    }

    let result = Expr::Binary {
        op,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
        bits,
    };
    let assign = rm.write_stmt(result.clone());
    // SetFlags using the assigned register/memory so subsequent Jcc can fuse cleanly.
    let flg_lhs = match rm {
        RmOperand::Reg { id, bits, .. } => Expr::var(VarId::Reg(*id), *bits),
        RmOperand::Mem { .. } => result,
    };
    vec![
        assign,
        IrStmt::SetFlags {
            lhs: flg_lhs,
            rhs: Expr::int(0, bits),
            kind: FlagKind::Value,
        },
    ]
}

fn read_xmm_operand(rm: &RmOperand, fbits: u8, image: &BinaryImage) -> Expr {
    match rm {
        RmOperand::Reg { id, .. } => Expr::var(VarId::Reg(X86_XMM0 + *id), fbits),
        RmOperand::Mem {
            addr_expr,
            rip_target,
            ..
        } => {
            if let Some(va) = rip_target {
                if fbits == 64 {
                    if let Some(b) = image.read_bytes(*va, 8) {
                        let val = f64::from_le_bytes([
                            b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
                        ]);
                        if val.is_finite() {
                            return Expr::float(val, 64);
                        }
                    }
                } else if fbits == 32 {
                    if let Some(b) = image.read_bytes(*va, 4) {
                        let val = f32::from_le_bytes([b[0], b[1], b[2], b[3]]) as f64;
                        if val.is_finite() {
                            return Expr::float(val, 32);
                        }
                    }
                }
            }
            Expr::Load {
                addr: Box::new(addr_expr.clone()),
                bits: fbits,
                signed: true,
            }
        }
    }
}

fn fallback_byte(addr: u64, bytes: &[u8]) -> DecodedInsn {
    let b = bytes[0];
    DecodedInsn {
        addr,
        bytes: vec![b],
        mnemonic: "db".into(),
        operands: format!("{b:#04x}"),
        flow: FlowKind::Fallthrough,
        ir: vec![],
        is_nop: false,
    }
}
