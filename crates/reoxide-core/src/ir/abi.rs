use crate::ir::{CType, VarId};
use crate::loader::Arch;

#[derive(Debug, Clone)]
pub struct AbiInfo {
    pub arg_regs: &'static [u16],
    pub float_arg_regs: &'static [u16],
    pub ret_reg: u16,
    pub float_ret_reg: u16,
    pub sp_reg: u16,
    pub fp_reg: u16,
    pub link_reg: Option<u16>,
    pub callee_saved: &'static [u16],
    pub caller_saved: &'static [u16],
}

// Canonical register IDs per architecture:
// x86-64: 0=rax..15=r15, 32..47=xmm0..xmm15
pub const X86_RAX: u16 = 0;
pub const X86_RCX: u16 = 1;
pub const X86_RDX: u16 = 2;
pub const X86_RBX: u16 = 3;
pub const X86_RSP: u16 = 4;
pub const X86_RBP: u16 = 5;
pub const X86_RSI: u16 = 6;
pub const X86_RDI: u16 = 7;
pub const X86_R8: u16 = 8;
pub const X86_R9: u16 = 9;
pub const X86_R10: u16 = 10;
pub const X86_R11: u16 = 11;
pub const X86_R12: u16 = 12;
pub const X86_R13: u16 = 13;
pub const X86_R14: u16 = 14;
pub const X86_R15: u16 = 15;
pub const X86_XMM0: u16 = 32;

// AArch64: 0..30=x0..x30 (x29=fp, x30=lr), 31=sp, 32..63=v0..v31
pub const ARM64_FP: u16 = 29;
pub const ARM64_LR: u16 = 30;
pub const ARM64_SP: u16 = 31;
pub const ARM64_V0: u16 = 32;

// RISC-V 64: 0=zero, 1=ra, 2=sp, 8=s0/fp, 10..17=a0..a7, 32..63=f0..f31 (fa0..fa7=42..49)
pub const RV_ZERO: u16 = 0;
pub const RV_RA: u16 = 1;
pub const RV_SP: u16 = 2;
pub const RV_FP: u16 = 8;
pub const RV_F0: u16 = 32;

static SYSV_X86_ARGS: &[u16] = &[X86_RDI, X86_RSI, X86_RDX, X86_RCX, X86_R8, X86_R9];
static SYSV_X86_FLOAT_ARGS: &[u16] = &[32, 33, 34, 35, 36, 37, 38, 39];
static SYSV_X86_CALLEE: &[u16] = &[X86_RBX, X86_RBP, X86_R12, X86_R13, X86_R14, X86_R15];
static SYSV_X86_CALLER: &[u16] = &[
    X86_RAX, X86_RCX, X86_RDX, X86_RSI, X86_RDI, X86_R8, X86_R9, X86_R10, X86_R11, 32, 33, 34, 35,
    36, 37, 38, 39,
];

static WIN64_X86_ARGS: &[u16] = &[X86_RCX, X86_RDX, X86_R8, X86_R9];
static WIN64_X86_FLOAT_ARGS: &[u16] = &[32, 33, 34, 35];
static WIN64_X86_CALLEE: &[u16] = &[
    X86_RBX, X86_RBP, X86_RDI, X86_RSI, X86_R12, X86_R13, X86_R14, X86_R15,
];
static WIN64_X86_CALLER: &[u16] = &[
    X86_RAX, X86_RCX, X86_RDX, X86_R8, X86_R9, X86_R10, X86_R11, 32, 33, 34, 35,
];

static AAPCS64_ARGS: &[u16] = &[0, 1, 2, 3, 4, 5, 6, 7];
static AAPCS64_FLOAT_ARGS: &[u16] = &[32, 33, 34, 35, 36, 37, 38, 39];
static AAPCS64_CALLEE: &[u16] = &[19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30];
static AAPCS64_CALLER: &[u16] = &[
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 32, 33, 34, 35, 36, 37, 38,
    39,
];

static RV64_ARGS: &[u16] = &[10, 11, 12, 13, 14, 15, 16, 17];
static RV64_FLOAT_ARGS: &[u16] = &[42, 43, 44, 45, 46, 47, 48, 49];
static RV64_CALLEE: &[u16] = &[1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27];
static RV64_CALLER: &[u16] = &[
    5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31, 42, 43, 44, 45, 46, 47, 48, 49,
];

pub fn abi_for(arch: Arch, is_windows: bool) -> AbiInfo {
    match (arch, is_windows) {
        (Arch::X86_64, false) => AbiInfo {
            arg_regs: SYSV_X86_ARGS,
            float_arg_regs: SYSV_X86_FLOAT_ARGS,
            ret_reg: X86_RAX,
            float_ret_reg: X86_XMM0,
            sp_reg: X86_RSP,
            fp_reg: X86_RBP,
            link_reg: None,
            callee_saved: SYSV_X86_CALLEE,
            caller_saved: SYSV_X86_CALLER,
        },
        (Arch::X86_64, true) => AbiInfo {
            arg_regs: WIN64_X86_ARGS,
            float_arg_regs: WIN64_X86_FLOAT_ARGS,
            ret_reg: X86_RAX,
            float_ret_reg: X86_XMM0,
            sp_reg: X86_RSP,
            fp_reg: X86_RBP,
            link_reg: None,
            callee_saved: WIN64_X86_CALLEE,
            caller_saved: WIN64_X86_CALLER,
        },
        (Arch::AArch64, _) => AbiInfo {
            arg_regs: AAPCS64_ARGS,
            float_arg_regs: AAPCS64_FLOAT_ARGS,
            ret_reg: 0,
            float_ret_reg: ARM64_V0,
            sp_reg: ARM64_SP,
            fp_reg: ARM64_FP,
            link_reg: Some(ARM64_LR),
            callee_saved: AAPCS64_CALLEE,
            caller_saved: AAPCS64_CALLER,
        },
        (Arch::RiscV64, _) => AbiInfo {
            arg_regs: RV64_ARGS,
            float_arg_regs: RV64_FLOAT_ARGS,
            ret_reg: 10,
            float_ret_reg: 42,
            sp_reg: RV_SP,
            fp_reg: RV_FP,
            link_reg: Some(RV_RA),
            callee_saved: RV64_CALLEE,
            caller_saved: RV64_CALLER,
        },
    }
}

pub fn is_float_reg_id(r: u16) -> bool {
    r >= 32
}

impl AbiInfo {
    pub fn is_sp(&self, var: VarId) -> bool {
        var == VarId::Reg(self.sp_reg)
    }

    pub fn is_fp(&self, var: VarId) -> bool {
        var == VarId::Reg(self.fp_reg)
    }

    pub fn is_ret(&self, var: VarId) -> bool {
        var == VarId::Reg(self.ret_reg) || var == VarId::Reg(self.float_ret_reg)
    }

    pub fn arg_index(&self, var: VarId) -> Option<usize> {
        if let VarId::Reg(r) = var {
            self.arg_regs.iter().position(|&ar| ar == r)
        } else {
            None
        }
    }

    pub fn is_callee_saved(&self, var: VarId) -> bool {
        if let VarId::Reg(r) = var {
            self.callee_saved.contains(&r)
        } else {
            false
        }
    }
}

#[derive(Debug, Clone)]
pub struct FuncSignature {
    pub name: &'static str,
    pub params: Vec<CType>,
    pub ret: CType,
    pub variadic: bool,
}

/// Known C standard library function signatures for accurate call argument recovery and type propagation.
pub fn lookup_stdlib_signature(name: &str) -> Option<FuncSignature> {
    let clean = name.strip_prefix("__isoc99_").unwrap_or(name);
    let clean = clean.strip_prefix('_').unwrap_or(clean);
    match clean {
        "printf" => Some(FuncSignature {
            name: "printf",
            params: vec![CType::char_ptr(true)],
            ret: CType::i32(),
            variadic: true,
        }),
        "fprintf" => Some(FuncSignature {
            name: "fprintf",
            params: vec![CType::ptr(CType::Void, false), CType::char_ptr(true)],
            ret: CType::i32(),
            variadic: true,
        }),
        "sprintf" => Some(FuncSignature {
            name: "sprintf",
            params: vec![CType::char_ptr(false), CType::char_ptr(true)],
            ret: CType::i32(),
            variadic: true,
        }),
        "snprintf" => Some(FuncSignature {
            name: "snprintf",
            params: vec![CType::char_ptr(false), CType::u64(), CType::char_ptr(true)],
            ret: CType::i32(),
            variadic: true,
        }),
        "puts" => Some(FuncSignature {
            name: "puts",
            params: vec![CType::char_ptr(true)],
            ret: CType::i32(),
            variadic: false,
        }),
        "putchar" => Some(FuncSignature {
            name: "putchar",
            params: vec![CType::i32()],
            ret: CType::i32(),
            variadic: false,
        }),
        "strlen" => Some(FuncSignature {
            name: "strlen",
            params: vec![CType::char_ptr(true)],
            ret: CType::u64(),
            variadic: false,
        }),
        "strcmp" => Some(FuncSignature {
            name: "strcmp",
            params: vec![CType::char_ptr(true), CType::char_ptr(true)],
            ret: CType::i32(),
            variadic: false,
        }),
        "strncmp" => Some(FuncSignature {
            name: "strncmp",
            params: vec![CType::char_ptr(true), CType::char_ptr(true), CType::u64()],
            ret: CType::i32(),
            variadic: false,
        }),
        "strcpy" => Some(FuncSignature {
            name: "strcpy",
            params: vec![CType::char_ptr(false), CType::char_ptr(true)],
            ret: CType::char_ptr(false),
            variadic: false,
        }),
        "strncpy" => Some(FuncSignature {
            name: "strncpy",
            params: vec![CType::char_ptr(false), CType::char_ptr(true), CType::u64()],
            ret: CType::char_ptr(false),
            variadic: false,
        }),
        "memcpy" | "memmove" => Some(FuncSignature {
            name: if clean == "memcpy" { "memcpy" } else { "memmove" },
            params: vec![
                CType::ptr(CType::Void, false),
                CType::ptr(CType::Void, true),
                CType::u64(),
            ],
            ret: CType::ptr(CType::Void, false),
            variadic: false,
        }),
        "memset" => Some(FuncSignature {
            name: "memset",
            params: vec![CType::ptr(CType::Void, false), CType::i32(), CType::u64()],
            ret: CType::ptr(CType::Void, false),
            variadic: false,
        }),
        "malloc" => Some(FuncSignature {
            name: "malloc",
            params: vec![CType::u64()],
            ret: CType::ptr(CType::Void, false),
            variadic: false,
        }),
        "calloc" => Some(FuncSignature {
            name: "calloc",
            params: vec![CType::u64(), CType::u64()],
            ret: CType::ptr(CType::Void, false),
            variadic: false,
        }),
        "realloc" => Some(FuncSignature {
            name: "realloc",
            params: vec![CType::ptr(CType::Void, false), CType::u64()],
            ret: CType::ptr(CType::Void, false),
            variadic: false,
        }),
        "free" => Some(FuncSignature {
            name: "free",
            params: vec![CType::ptr(CType::Void, false)],
            ret: CType::Void,
            variadic: false,
        }),
        "exit" => Some(FuncSignature {
            name: "exit",
            params: vec![CType::i32()],
            ret: CType::Void,
            variadic: false,
        }),
        "atoi" => Some(FuncSignature {
            name: "atoi",
            params: vec![CType::char_ptr(true)],
            ret: CType::i32(),
            variadic: false,
        }),
        "abs" => Some(FuncSignature {
            name: "abs",
            params: vec![CType::i32()],
            ret: CType::i32(),
            variadic: false,
        }),
        "stack_chk_fail" => Some(FuncSignature {
            name: "__stack_chk_fail",
            params: vec![],
            ret: CType::Void,
            variadic: false,
        }),
        _ => None,
    }
}

/// Parses format specifiers in a printf-family format string, returning `true` for
/// floating-point specifiers (`%f`, `%e`, `%g`, `%a`, etc.) and `false` for integer/pointer ones.
pub fn parse_printf_arg_is_float(fmt: &str) -> Vec<bool> {
    let bytes = fmt.as_bytes();
    let mut i = 0;
    let mut out = Vec::new();
    while i < bytes.len() {
        if bytes[i] == b'%' {
            i += 1;
            if i < bytes.len() && bytes[i] == b'%' {
                i += 1;
                continue;
            }
            while i < bytes.len()
                && matches!(
                    bytes[i],
                    b'-' | b'+' | b' ' | b'#' | b'0'..=b'9' | b'.' | b'l' | b'h' | b'z' | b't' | b'j'
                )
            {
                i += 1;
            }
            if i < bytes.len() && bytes[i].is_ascii_alphabetic() {
                let is_fp = matches!(
                    bytes[i],
                    b'f' | b'F' | b'e' | b'E' | b'g' | b'G' | b'a' | b'A'
                );
                out.push(is_fp);
                i += 1;
            }
        } else {
            i += 1;
        }
    }
    out
}

/// Counts format specifiers (e.g., `%d`, `%s`, `%ld`, `%08x`) in a printf-family format string.
pub fn count_printf_format_args(fmt: &str) -> usize {
    parse_printf_arg_is_float(fmt).len()
}
