pub mod abi;

use crate::loader::Arch;
use std::collections::{BTreeMap, HashMap};
use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum CType {
    Void,
    Bool,
    Int { bits: u8, signed: bool },
    Float { bits: u8 },
    Ptr { inner: Box<CType>, is_const: bool },
    Struct(String),
    Unknown(u8),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructField {
    pub offset: i64,
    pub name: String,
    pub ty: CType,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructDef {
    pub name: String,
    pub fields: Vec<StructField>,
}

impl CType {
    pub fn i8() -> Self {
        CType::Int { bits: 8, signed: true }
    }
    pub fn u8() -> Self {
        CType::Int { bits: 8, signed: false }
    }
    pub fn i16() -> Self {
        CType::Int { bits: 16, signed: true }
    }
    pub fn i32() -> Self {
        CType::Int { bits: 32, signed: true }
    }
    pub fn u32() -> Self {
        CType::Int { bits: 32, signed: false }
    }
    pub fn i64() -> Self {
        CType::Int { bits: 64, signed: true }
    }
    pub fn u64() -> Self {
        CType::Int { bits: 64, signed: false }
    }
    pub fn f32() -> Self {
        CType::Float { bits: 32 }
    }
    pub fn f64() -> Self {
        CType::Float { bits: 64 }
    }
    pub fn char_ptr(is_const: bool) -> Self {
        CType::Ptr {
            inner: Box::new(CType::i8()),
            is_const,
        }
    }
    pub fn ptr(inner: CType, is_const: bool) -> Self {
        CType::Ptr {
            inner: Box::new(inner),
            is_const,
        }
    }

    pub fn is_pointer(&self) -> bool {
        matches!(self, CType::Ptr { .. })
    }

    pub fn is_float(&self) -> bool {
        matches!(self, CType::Float { .. })
    }

    pub fn pointee(&self) -> Option<&CType> {
        match self {
            CType::Ptr { inner, .. } => Some(inner),
            _ => None,
        }
    }

    pub fn bit_width(&self) -> u8 {
        match self {
            CType::Void => 0,
            CType::Bool => 8,
            CType::Int { bits, .. } | CType::Float { bits } | CType::Unknown(bits) => *bits,
            CType::Ptr { .. } | CType::Struct(_) => 64,
        }
    }

    pub fn byte_size(&self) -> u64 {
        (self.bit_width() as u64 / 8).max(1)
    }

    pub fn is_signed(&self) -> bool {
        match self {
            CType::Int { signed, .. } => *signed,
            CType::Unknown(_) => true,
            _ => false,
        }
    }

    /// Formats the type in idiomatic C style (`int`, `const int *`, `char *`, `double`, `Node *`).
    pub fn to_c_type(&self) -> String {
        match self {
            CType::Void => "void".into(),
            CType::Bool => "bool".into(),
            CType::Int { bits, signed } => match (*bits, *signed) {
                (8, true) => "char".into(),
                (8, false) => "unsigned char".into(),
                (16, true) => "short".into(),
                (16, false) => "unsigned short".into(),
                (32, true) => "int".into(),
                (32, false) => "unsigned int".into(),
                (64, true) => "long".into(),
                (64, false) => "size_t".into(),
                (b, true) => format!("int{b}_t"),
                (b, false) => format!("uint{b}_t"),
            },
            CType::Float { bits } => {
                if *bits <= 32 {
                    "float".into()
                } else {
                    "double".into()
                }
            }
            CType::Ptr { inner, is_const } => {
                let prefix = if *is_const { "const " } else { "" };
                let base = inner.to_c_type();
                if base.ends_with('*') {
                    format!("{prefix}{base}*")
                } else {
                    format!("{prefix}{base} *")
                }
            }
            CType::Struct(name) => name.clone(),
            CType::Unknown(bits) => match *bits {
                0 => "void".into(),
                8 => "char".into(),
                16 => "short".into(),
                32 => "int".into(),
                _ => "long".into(),
            },
        }
    }

    /// Formats a variable declaration `int x` or `const int *arr` without an awkward space after `*`.
    pub fn format_decl(&self, name: &str) -> String {
        let ty = self.to_c_type();
        if ty.ends_with('*') {
            format!("{ty}{name}")
        } else {
            format!("{ty} {name}")
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum VarId {
    /// Architectural root register ID (arch-specific numbering).
    Reg(u16),
    /// Stack slot offset relative to the function frame base.
    Stack(i64),
    /// Recovered ABI function parameter (0-based index).
    Param(usize),
    /// Internal lifted temporary.
    Temp(u32),
    /// Promoted local variable.
    Local(u32),
}

impl fmt::Display for VarId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VarId::Reg(r) => write!(f, "r{r}"),
            VarId::Stack(off) => {
                if *off < 0 {
                    write!(f, "stack_m{:x}", -off)
                } else {
                    write!(f, "stack_p{:x}", off)
                }
            }
            VarId::Param(i) => write!(f, "arg{i}"),
            VarId::Temp(t) => write!(f, "t{t}"),
            VarId::Local(l) => write!(f, "v{l}"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum UnOp {
    Neg,
    BitNot,
    LogNot,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    SDiv,
    UDiv,
    SRem,
    URem,
    FAdd,
    FSub,
    FMul,
    FDiv,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Sar,
    LogAnd,
    LogOr,
}

impl BinOp {
    pub fn is_float(self) -> bool {
        matches!(self, BinOp::FAdd | BinOp::FSub | BinOp::FMul | BinOp::FDiv)
    }

    pub fn is_commutative(self) -> bool {
        matches!(
            self,
            BinOp::Add
                | BinOp::Mul
                | BinOp::FAdd
                | BinOp::FMul
                | BinOp::BitAnd
                | BinOp::BitOr
                | BinOp::BitXor
        )
    }

    pub fn c_symbol(self) -> &'static str {
        match self {
            BinOp::Add | BinOp::FAdd => "+",
            BinOp::Sub | BinOp::FSub => "-",
            BinOp::Mul | BinOp::FMul => "*",
            BinOp::SDiv | BinOp::UDiv | BinOp::FDiv => "/",
            BinOp::SRem | BinOp::URem => "%",
            BinOp::BitAnd => "&",
            BinOp::BitOr => "|",
            BinOp::BitXor => "^",
            BinOp::Shl => "<<",
            BinOp::Shr | BinOp::Sar => ">>",
            BinOp::LogAnd => "&&",
            BinOp::LogOr => "||",
        }
    }

    /// C operator precedence (higher binds tighter).
    pub fn precedence(self) -> u8 {
        match self {
            BinOp::Mul
            | BinOp::SDiv
            | BinOp::UDiv
            | BinOp::SRem
            | BinOp::URem
            | BinOp::FMul
            | BinOp::FDiv => 13,
            BinOp::Add | BinOp::Sub | BinOp::FAdd | BinOp::FSub => 12,
            BinOp::Shl | BinOp::Shr | BinOp::Sar => 11,
            BinOp::BitAnd => 8,
            BinOp::BitXor => 7,
            BinOp::BitOr => 6,
            BinOp::LogAnd => 5,
            BinOp::LogOr => 4,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CmpOp {
    Eq,
    Ne,
    SLt,
    SLe,
    SGt,
    SGe,
    ULt,
    ULe,
    UGt,
    UGe,
}

impl CmpOp {
    pub fn invert(self) -> Self {
        match self {
            CmpOp::Eq => CmpOp::Ne,
            CmpOp::Ne => CmpOp::Eq,
            CmpOp::SLt => CmpOp::SGe,
            CmpOp::SLe => CmpOp::SGt,
            CmpOp::SGt => CmpOp::SLe,
            CmpOp::SGe => CmpOp::SLt,
            CmpOp::ULt => CmpOp::UGe,
            CmpOp::ULe => CmpOp::UGt,
            CmpOp::UGt => CmpOp::ULe,
            CmpOp::UGe => CmpOp::ULt,
        }
    }

    pub fn swap_operands(self) -> Self {
        match self {
            CmpOp::Eq => CmpOp::Eq,
            CmpOp::Ne => CmpOp::Ne,
            CmpOp::SLt => CmpOp::SGt,
            CmpOp::SLe => CmpOp::SGe,
            CmpOp::SGt => CmpOp::SLt,
            CmpOp::SGe => CmpOp::SLe,
            CmpOp::ULt => CmpOp::UGt,
            CmpOp::ULe => CmpOp::UGe,
            CmpOp::UGt => CmpOp::ULt,
            CmpOp::UGe => CmpOp::ULe,
        }
    }

    pub fn is_signed(self) -> bool {
        matches!(self, CmpOp::SLt | CmpOp::SLe | CmpOp::SGt | CmpOp::SGe)
    }

    pub fn is_unsigned(self) -> bool {
        matches!(self, CmpOp::ULt | CmpOp::ULe | CmpOp::UGt | CmpOp::UGe)
    }

    pub fn c_symbol(self) -> &'static str {
        match self {
            CmpOp::Eq => "==",
            CmpOp::Ne => "!=",
            CmpOp::SLt | CmpOp::ULt => "<",
            CmpOp::SLe | CmpOp::ULe => "<=",
            CmpOp::SGt | CmpOp::UGt => ">",
            CmpOp::SGe | CmpOp::UGe => ">=",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CondCode {
    Eq,
    Ne,
    SLt,
    SLe,
    SGt,
    SGe,
    ULt,
    ULe,
    UGt,
    UGe,
    Neg,
    NotNeg,
}

impl CondCode {
    pub fn to_cmp(self) -> CmpOp {
        match self {
            CondCode::Eq => CmpOp::Eq,
            CondCode::Ne => CmpOp::Ne,
            CondCode::SLt | CondCode::Neg => CmpOp::SLt,
            CondCode::SLe => CmpOp::SLe,
            CondCode::SGt => CmpOp::SGt,
            CondCode::SGe | CondCode::NotNeg => CmpOp::SGe,
            CondCode::ULt => CmpOp::ULt,
            CondCode::ULe => CmpOp::ULe,
            CondCode::UGt => CmpOp::UGt,
            CondCode::UGe => CmpOp::UGe,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FlagKind {
    Cmp,
    Test,
    Value,
}

#[derive(Debug, Clone, PartialEq)]
pub enum CallTarget {
    Direct { addr: u64, name: Option<String> },
    Indirect(Box<Expr>),
}

#[derive(Debug, Clone, PartialEq)]
pub enum Expr {
    Var {
        id: VarId,
        bits: u8,
    },
    IntLit {
        value: i64,
        bits: u8,
    },
    FloatLit {
        value: f64,
        bits: u8,
    },
    StringLit(String),
    GlobalSym {
        name: String,
        addr: u64,
    },
    AddrOf(Box<Expr>),
    Load {
        addr: Box<Expr>,
        bits: u8,
        signed: bool,
    },
    ArrayIndex {
        base: Box<Expr>,
        index: Box<Expr>,
        elem_bits: u8,
        elem_signed: bool,
    },
    FieldAccess {
        base: Box<Expr>,
        field: String,
        is_arrow: bool,
        bits: u8,
        is_float: bool,
    },
    Unary {
        op: UnOp,
        expr: Box<Expr>,
        bits: u8,
    },
    Binary {
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
        bits: u8,
    },
    Compare {
        op: CmpOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    Cast {
        expr: Box<Expr>,
        ty: CType,
        is_sext: bool,
    },
    Ternary {
        cond: Box<Expr>,
        then_expr: Box<Expr>,
        else_expr: Box<Expr>,
        bits: u8,
    },
    Call {
        target: CallTarget,
        args: Vec<Expr>,
        ret_bits: u8,
    },
    /// Transient flag condition generated during lifting before flag fusion.
    FlagCond(CondCode),
}

impl Expr {
    pub fn var(id: VarId, bits: u8) -> Self {
        Expr::Var { id, bits }
    }

    pub fn int(value: i64, bits: u8) -> Self {
        Expr::IntLit { value, bits }
    }

    pub fn float(value: f64, bits: u8) -> Self {
        Expr::FloatLit { value, bits }
    }

    pub fn bits(&self) -> u8 {
        match self {
            Expr::Var { bits, .. }
            | Expr::IntLit { bits, .. }
            | Expr::FloatLit { bits, .. }
            | Expr::Load { bits, .. }
            | Expr::FieldAccess { bits, .. }
            | Expr::Unary { bits, .. }
            | Expr::Binary { bits, .. }
            | Expr::Ternary { bits, .. } => *bits,
            Expr::ArrayIndex { elem_bits, .. } => *elem_bits,
            Expr::StringLit(_) | Expr::GlobalSym { .. } | Expr::AddrOf(_) => 64,
            Expr::Compare { .. } | Expr::FlagCond(_) => 8,
            Expr::Cast { ty, .. } => ty.bit_width().max(8),
            Expr::Call { ret_bits, .. } => *ret_bits,
        }
    }

    pub fn has_side_effects(&self) -> bool {
        match self {
            Expr::Call { .. } => true,
            Expr::Unary { expr, .. }
            | Expr::AddrOf(expr)
            | Expr::Cast { expr, .. }
            | Expr::FieldAccess { base: expr, .. } => expr.has_side_effects(),
            Expr::Load { addr, .. } => addr.has_side_effects(),
            Expr::ArrayIndex { base, index, .. } => {
                base.has_side_effects() || index.has_side_effects()
            }
            Expr::Binary { lhs, rhs, .. } | Expr::Compare { lhs, rhs, .. } => {
                lhs.has_side_effects() || rhs.has_side_effects()
            }
            Expr::Ternary {
                cond,
                then_expr,
                else_expr,
                ..
            } => {
                cond.has_side_effects()
                    || then_expr.has_side_effects()
                    || else_expr.has_side_effects()
            }
            _ => false,
        }
    }

    pub fn reads_memory(&self) -> bool {
        match self {
            Expr::Load { .. }
            | Expr::ArrayIndex { .. }
            | Expr::FieldAccess { .. }
            | Expr::Call { .. } => true,
            Expr::Unary { expr, .. } | Expr::AddrOf(expr) | Expr::Cast { expr, .. } => {
                expr.reads_memory()
            }
            Expr::Binary { lhs, rhs, .. } | Expr::Compare { lhs, rhs, .. } => {
                lhs.reads_memory() || rhs.reads_memory()
            }
            Expr::Ternary {
                cond,
                then_expr,
                else_expr,
                ..
            } => cond.reads_memory() || then_expr.reads_memory() || else_expr.reads_memory(),
            _ => false,
        }
    }

    /// Collects every `VarId` read within this expression.
    pub fn collect_vars(&self, out: &mut Vec<VarId>) {
        match self {
            Expr::Var { id, .. } => out.push(*id),
            Expr::AddrOf(e)
            | Expr::Unary { expr: e, .. }
            | Expr::Cast { expr: e, .. }
            | Expr::FieldAccess { base: e, .. } => {
                e.collect_vars(out);
            }
            Expr::Load { addr, .. } => addr.collect_vars(out),
            Expr::ArrayIndex { base, index, .. } => {
                base.collect_vars(out);
                index.collect_vars(out);
            }
            Expr::Binary { lhs, rhs, .. } | Expr::Compare { lhs, rhs, .. } => {
                lhs.collect_vars(out);
                rhs.collect_vars(out);
            }
            Expr::Ternary {
                cond,
                then_expr,
                else_expr,
                ..
            } => {
                cond.collect_vars(out);
                then_expr.collect_vars(out);
                else_expr.collect_vars(out);
            }
            Expr::Call { target, args, .. } => {
                if let CallTarget::Indirect(e) = target {
                    e.collect_vars(out);
                }
                for a in args {
                    a.collect_vars(out);
                }
            }
            _ => {}
        }
    }

    pub fn references_var(&self, target: VarId) -> bool {
        let mut vars = Vec::new();
        self.collect_vars(&mut vars);
        vars.contains(&target)
    }

    /// Replaces every occurrence of `var` with `replacement`.
    pub fn substitute(&self, var: VarId, replacement: &Expr) -> Expr {
        match self {
            Expr::Var { id, .. } if *id == var => replacement.clone(),
            Expr::AddrOf(e) => Expr::AddrOf(Box::new(e.substitute(var, replacement))),
            Expr::Load { addr, bits, signed } => Expr::Load {
                addr: Box::new(addr.substitute(var, replacement)),
                bits: *bits,
                signed: *signed,
            },
            Expr::ArrayIndex {
                base,
                index,
                elem_bits,
                elem_signed,
            } => Expr::ArrayIndex {
                base: Box::new(base.substitute(var, replacement)),
                index: Box::new(index.substitute(var, replacement)),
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
                base: Box::new(base.substitute(var, replacement)),
                field: field.clone(),
                is_arrow: *is_arrow,
                bits: *bits,
                is_float: *is_float,
            },
            Expr::Unary { op, expr, bits } => Expr::Unary {
                op: *op,
                expr: Box::new(expr.substitute(var, replacement)),
                bits: *bits,
            },
            Expr::Binary { op, lhs, rhs, bits } => Expr::Binary {
                op: *op,
                lhs: Box::new(lhs.substitute(var, replacement)),
                rhs: Box::new(rhs.substitute(var, replacement)),
                bits: *bits,
            },
            Expr::Compare { op, lhs, rhs } => Expr::Compare {
                op: *op,
                lhs: Box::new(lhs.substitute(var, replacement)),
                rhs: Box::new(rhs.substitute(var, replacement)),
            },
            Expr::Cast { expr, ty, is_sext } => Expr::Cast {
                expr: Box::new(expr.substitute(var, replacement)),
                ty: ty.clone(),
                is_sext: *is_sext,
            },
            Expr::Ternary {
                cond,
                then_expr,
                else_expr,
                bits,
            } => Expr::Ternary {
                cond: Box::new(cond.substitute(var, replacement)),
                then_expr: Box::new(then_expr.substitute(var, replacement)),
                else_expr: Box::new(else_expr.substitute(var, replacement)),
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
                        CallTarget::Indirect(Box::new(e.substitute(var, replacement)))
                    }
                },
                args: args.iter().map(|a| a.substitute(var, replacement)).collect(),
                ret_bits: *ret_bits,
            },
            other => other.clone(),
        }
    }

    /// Logically negates a boolean expression cleanly (`!(a < b)` -> `a >= b`, De Morgan's laws).
    pub fn negate_cond(&self) -> Expr {
        match self {
            Expr::Compare { op, lhs, rhs } => Expr::Compare {
                op: op.invert(),
                lhs: lhs.clone(),
                rhs: rhs.clone(),
            },
            Expr::Unary {
                op: UnOp::LogNot,
                expr,
                ..
            } => (**expr).clone(),
            Expr::Binary {
                op: BinOp::LogAnd,
                lhs,
                rhs,
                bits,
            } => Expr::Binary {
                op: BinOp::LogOr,
                lhs: Box::new(lhs.negate_cond()),
                rhs: Box::new(rhs.negate_cond()),
                bits: *bits,
            },
            Expr::Binary {
                op: BinOp::LogOr,
                lhs,
                rhs,
                bits,
            } => Expr::Binary {
                op: BinOp::LogAnd,
                lhs: Box::new(lhs.negate_cond()),
                rhs: Box::new(rhs.negate_cond()),
                bits: *bits,
            },
            other => Expr::Unary {
                op: UnOp::LogNot,
                expr: Box::new(other.clone()),
                bits: 8,
            },
        }
    }

    /// Returns a rough AST node count to prevent over-inlining giant expressions.
    pub fn complexity(&self) -> usize {
        match self {
            Expr::Var { .. }
            | Expr::IntLit { .. }
            | Expr::FloatLit { .. }
            | Expr::StringLit(_)
            | Expr::GlobalSym { .. }
            | Expr::FlagCond(_) => 1,
            Expr::AddrOf(e)
            | Expr::Load { addr: e, .. }
            | Expr::FieldAccess { base: e, .. }
            | Expr::Unary { expr: e, .. }
            | Expr::Cast { expr: e, .. } => 1 + e.complexity(),
            Expr::ArrayIndex { base, index, .. }
            | Expr::Binary { lhs: base, rhs: index, .. }
            | Expr::Compare { lhs: base, rhs: index, .. } => {
                1 + base.complexity() + index.complexity()
            }
            Expr::Ternary {
                cond,
                then_expr,
                else_expr,
                ..
            } => 1 + cond.complexity() + then_expr.complexity() + else_expr.complexity(),
            Expr::Call { args, .. } => 2 + args.iter().map(|a| a.complexity()).sum::<usize>(),
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum IrStmt {
    Assign {
        dst: VarId,
        bits: u8,
        value: Expr,
    },
    Store {
        addr: Expr,
        bits: u8,
        value: Expr,
    },
    ArrayStore {
        base: Expr,
        index: Expr,
        elem_bits: u8,
        value: Expr,
    },
    FieldStore {
        base: Expr,
        field: String,
        is_arrow: bool,
        bits: u8,
        value: Expr,
    },
    /// Transient architectural flag update (eliminated during flag fusion).
    SetFlags {
        lhs: Expr,
        rhs: Expr,
        kind: FlagKind,
    },
    CallStmt {
        target: CallTarget,
        args: Vec<Expr>,
        ret_dst: Option<(VarId, u8)>,
    },
    Nop,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Terminator {
    Jump(u64),
    Branch {
        cond: Expr,
        true_target: u64,
        false_target: u64,
    },
    Switch {
        expr: Expr,
        cases: Vec<(i64, u64)>,
        default: Option<u64>,
    },
    Return(Option<Expr>),
    IndirectJump(Expr),
    Unreachable,
}

impl Terminator {
    pub fn successors(&self) -> Vec<u64> {
        match self {
            Terminator::Jump(t) => vec![*t],
            Terminator::Branch {
                true_target,
                false_target,
                ..
            } => {
                if true_target == false_target {
                    vec![*true_target]
                } else {
                    vec![*true_target, *false_target]
                }
            }
            Terminator::Switch { cases, default, .. } => {
                let mut succs: Vec<u64> = cases.iter().map(|&(_, t)| t).collect();
                if let Some(d) = default {
                    succs.push(*d);
                }
                succs.sort();
                succs.dedup();
                succs
            }
            Terminator::Return(_) | Terminator::IndirectJump(_) | Terminator::Unreachable => {
                Vec::new()
            }
        }
    }
}

#[derive(Debug, Clone)]
pub struct IrBlock {
    pub addr: u64,
    pub stmts: Vec<IrStmt>,
    pub term: Terminator,
}

#[derive(Debug, Clone)]
pub struct ParamInfo {
    pub id: VarId,
    pub ty: CType,
    pub name: Option<String>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum GlobalInit {
    Zero,
    Int(i64),
    Float(f64),
    IntArray(Vec<i64>),
    FloatArray(Vec<f64>),
}

#[derive(Debug, Clone)]
pub struct GlobalDef {
    pub name: String,
    pub addr: u64,
    pub ty: CType,
    pub array_len: Option<usize>,
    pub is_const: bool,
    pub init: GlobalInit,
}

#[derive(Debug, Clone)]
pub struct IrFunction {
    pub name: String,
    pub addr: u64,
    pub func_end: u64,
    pub arch: Arch,
    pub is_windows_abi: bool,
    pub entry: u64,
    pub blocks: BTreeMap<u64, IrBlock>,
    pub params: Vec<ParamInfo>,
    pub ret_type: CType,
    pub var_types: HashMap<VarId, CType>,
    pub structs: Vec<StructDef>,
    pub globals: Vec<GlobalDef>,
}

impl IrFunction {
    pub fn new(
        name: String,
        addr: u64,
        func_end: u64,
        arch: Arch,
        is_windows_abi: bool,
        entry: u64,
    ) -> Self {
        Self {
            name,
            addr,
            func_end,
            arch,
            is_windows_abi,
            entry,
            blocks: BTreeMap::new(),
            params: Vec::new(),
            ret_type: CType::Void,
            var_types: HashMap::new(),
            structs: Vec::new(),
            globals: Vec::new(),
        }
    }

    pub fn format_ir(&self) -> String {
        let mut out = String::new();
        out.push_str(&format!(
            "func {} @ {:#x} ({}) -> {}:\n",
            self.name,
            self.addr,
            self.arch,
            self.ret_type.to_c_type()
        ));
        if !self.params.is_empty() {
            let ps: Vec<String> = self
                .params
                .iter()
                .map(|p| format!("{}: {}", p.id, p.ty.to_c_type()))
                .collect();
            out.push_str(&format!("  params: ({})\n", ps.join(", ")));
        }
        for (addr, blk) in &self.blocks {
            out.push_str(&format!("  bb_{addr:x}:\n"));
            for stmt in &blk.stmts {
                if !matches!(stmt, IrStmt::Nop) {
                    out.push_str(&format!("    {}\n", format_stmt_debug(stmt)));
                }
            }
            out.push_str(&format!("    {}\n", format_term_debug(&blk.term)));
        }
        out
    }
}

fn format_expr_debug(e: &Expr) -> String {
    match e {
        Expr::Var { id, bits } => format!("{id}:{bits}"),
        Expr::IntLit { value, .. } => format!("{value}"),
        Expr::FloatLit { value, .. } => format!("{value}"),
        Expr::StringLit(s) => format!("{s:?}"),
        Expr::GlobalSym { name, .. } => name.clone(),
        Expr::AddrOf(inner) => format!("&({})", format_expr_debug(inner)),
        Expr::Load { addr, bits, .. } => format!("load{bits}({})", format_expr_debug(addr)),
        Expr::ArrayIndex { base, index, .. } => {
            format!("{}[{}]", format_expr_debug(base), format_expr_debug(index))
        }
        Expr::FieldAccess {
            base,
            field,
            is_arrow,
            ..
        } => {
            let op = if *is_arrow { "->" } else { "." };
            format!("{}{op}{field}", format_expr_debug(base))
        }
        Expr::Unary { op, expr, .. } => format!("{op:?}({})", format_expr_debug(expr)),
        Expr::Binary { op, lhs, rhs, .. } => format!(
            "({} {} {})",
            format_expr_debug(lhs),
            op.c_symbol(),
            format_expr_debug(rhs)
        ),
        Expr::Compare { op, lhs, rhs } => format!(
            "({} {} {})",
            format_expr_debug(lhs),
            op.c_symbol(),
            format_expr_debug(rhs)
        ),
        Expr::Cast { expr, ty, .. } => format!("({})({})", ty.to_c_type(), format_expr_debug(expr)),
        Expr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => format!(
            "({} ? {} : {})",
            format_expr_debug(cond),
            format_expr_debug(then_expr),
            format_expr_debug(else_expr)
        ),
        Expr::Call { target, args, .. } => {
            let callee = match target {
                CallTarget::Direct { addr, name } => name
                    .clone()
                    .unwrap_or_else(|| format!("sub_{addr:x}")),
                CallTarget::Indirect(e) => format!("(*{})", format_expr_debug(e)),
            };
            let a: Vec<String> = args.iter().map(format_expr_debug).collect();
            format!("{callee}({})", a.join(", "))
        }
        Expr::FlagCond(cc) => format!("flag({cc:?})"),
    }
}

fn format_stmt_debug(stmt: &IrStmt) -> String {
    match stmt {
        IrStmt::Assign { dst, bits, value } => {
            format!("{dst}:{bits} = {}", format_expr_debug(value))
        }
        IrStmt::Store { addr, bits, value } => {
            format!(
                "store{bits}({}, {})",
                format_expr_debug(addr),
                format_expr_debug(value)
            )
        }
        IrStmt::ArrayStore {
            base,
            index,
            value,
            ..
        } => {
            format!(
                "{}[{}] = {}",
                format_expr_debug(base),
                format_expr_debug(index),
                format_expr_debug(value)
            )
        }
        IrStmt::FieldStore {
            base,
            field,
            is_arrow,
            value,
            ..
        } => {
            let op = if *is_arrow { "->" } else { "." };
            format!(
                "{}{op}{field} = {}",
                format_expr_debug(base),
                format_expr_debug(value)
            )
        }
        IrStmt::SetFlags { lhs, rhs, kind } => {
            format!(
                "flags = {kind:?}({}, {})",
                format_expr_debug(lhs),
                format_expr_debug(rhs)
            )
        }
        IrStmt::CallStmt {
            target,
            args,
            ret_dst,
        } => {
            let call = format_expr_debug(&Expr::Call {
                target: target.clone(),
                args: args.clone(),
                ret_bits: 64,
            });
            if let Some((dst, bits)) = ret_dst {
                format!("{dst}:{bits} = {call}")
            } else {
                call
            }
        }
        IrStmt::Nop => "nop".into(),
    }
}

fn format_term_debug(term: &Terminator) -> String {
    match term {
        Terminator::Jump(t) => format!("jmp bb_{t:x}"),
        Terminator::Branch {
            cond,
            true_target,
            false_target,
        } => format!(
            "br {} ? bb_{true_target:x} : bb_{false_target:x}",
            format_expr_debug(cond)
        ),
        Terminator::Switch {
            expr,
            cases,
            default,
        } => {
            let cs: Vec<String> = cases
                .iter()
                .map(|(v, t)| format!("{v} -> bb_{t:x}"))
                .collect();
            format!(
                "switch {} [{}] default {:?}",
                format_expr_debug(expr),
                cs.join(", "),
                default
            )
        }
        Terminator::Return(Some(e)) => format!("ret {}", format_expr_debug(e)),
        Terminator::Return(None) => "ret".into(),
        Terminator::IndirectJump(e) => format!("ijmp {}", format_expr_debug(e)),
        Terminator::Unreachable => "unreachable".into(),
    }
}
