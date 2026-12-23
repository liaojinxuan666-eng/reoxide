pub mod region;

use crate::ir::{BinOp, Expr, VarId};

#[derive(Debug, Clone)]
pub enum CStmt {
    Assign {
        dst: VarId,
        value: Expr,
    },
    CompoundAssign {
        dst: VarId,
        op: BinOp,
        value: Expr,
    },
    IncDec {
        dst: VarId,
        is_inc: bool,
    },
    Store {
        addr: Expr,
        bits: u8,
        value: Expr,
    },
    ArrayStore {
        base: Expr,
        index: Expr,
        value: Expr,
    },
    FieldStore {
        base: Expr,
        field: String,
        is_arrow: bool,
        value: Expr,
    },
    ExprStmt(Expr),
    If {
        cond: Expr,
        then_body: Vec<CStmt>,
        else_body: Vec<CStmt>,
    },
    While {
        cond: Expr,
        body: Vec<CStmt>,
    },
    DoWhile {
        body: Vec<CStmt>,
        cond: Expr,
    },
    For {
        init: Option<Box<CStmt>>,
        cond: Expr,
        step: Option<Box<CStmt>>,
        body: Vec<CStmt>,
    },
    Switch {
        expr: Expr,
        cases: Vec<(Vec<i64>, Vec<CStmt>)>,
        default: Option<Vec<CStmt>>,
    },
    Break,
    Continue,
    Return(Option<Expr>),
    Label(u64),
    Goto(u64),
}

impl CStmt {
    pub fn ends_with_control_transfer(&self) -> bool {
        matches!(
            self,
            CStmt::Return(_) | CStmt::Break | CStmt::Continue | CStmt::Goto(_)
        )
    }
}

pub fn body_always_exits(stmts: &[CStmt]) -> bool {
    match stmts.last() {
        Some(st) if st.ends_with_control_transfer() => true,
        Some(CStmt::If {
            then_body,
            else_body,
            ..
        }) if !else_body.is_empty() => {
            body_always_exits(then_body) && body_always_exits(else_body)
        }
        _ => false,
    }
}
