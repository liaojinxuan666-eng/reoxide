pub mod aarch64;
pub mod riscv64;
pub mod x86_64;

use crate::error::Result;
use crate::ir::{Expr, IrStmt};
use crate::loader::{Arch, BinaryImage};

#[derive(Debug, Clone, PartialEq)]
pub enum FlowKind {
    /// Normal instruction that falls through to the next address.
    Fallthrough,
    /// Unconditional direct branch to target address.
    Jump(u64),
    /// Conditional branch (with IR condition expression) to target, else fallthrough.
    CondBranch { target: u64, cond: Expr },
    /// Direct or indirect function call (falls through after return).
    Call,
    /// Function return.
    Return,
    /// Indirect jump (e.g., switch jump table or tail call).
    IndirectJump(Expr),
    /// Trap / halt / unreachable.
    Trap,
}

#[derive(Debug, Clone)]
pub struct DecodedInsn {
    pub addr: u64,
    pub bytes: Vec<u8>,
    pub mnemonic: String,
    pub operands: String,
    pub flow: FlowKind,
    pub ir: Vec<IrStmt>,
    /// True if this instruction is pure architecture/compiler padding or prologue noise (e.g. nop, endbr64).
    pub is_nop: bool,
}

impl DecodedInsn {
    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    pub fn next_addr(&self) -> u64 {
        self.addr + self.bytes.len() as u64
    }

    pub fn format_disasm(&self) -> String {
        let hex: Vec<String> = self.bytes.iter().map(|b| format!("{b:02x}")).collect();
        let hex_str = hex.join(" ");
        if self.operands.is_empty() {
            format!("{:08x}:  {:<24} {}", self.addr, hex_str, self.mnemonic)
        } else {
            format!(
                "{:08x}:  {:<24} {:<8} {}",
                self.addr, hex_str, self.mnemonic, self.operands
            )
        }
    }
}

/// Disassembles and lifts a contiguous code slice for the binary's architecture.
pub fn disassemble_range(
    image: &BinaryImage,
    start_addr: u64,
    size: u64,
) -> Result<Vec<DecodedInsn>> {
    let bytes = image
        .read_bytes(start_addr, size as usize)
        .ok_or(crate::error::Error::OutOfBounds {
            offset: start_addr as usize,
            len: size as usize,
        })?;

    match image.arch {
        Arch::X86_64 => x86_64::disassemble(image, start_addr, bytes),
        Arch::AArch64 => aarch64::disassemble(image, start_addr, bytes),
        Arch::RiscV64 => riscv64::disassemble(image, start_addr, bytes),
    }
}
