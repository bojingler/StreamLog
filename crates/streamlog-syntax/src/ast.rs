//! Surface syntax tree: what a parser produces before names are resolved. Both front-ends
//! build this tree; `lower` turns it into the core language.

use crate::lexer::Pos;
use streamlog_core::{AllKind, Integer};

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum STy {
    /// A base type, or a data type applied to its type arguments (none for `δ`).
    Named(String, Vec<STy>, Pos),
    /// A type parameter; the flag says whether it is name-free, `⋄α` (§1.9).
    Param(String, bool, Pos),
    Ch(Box<STy>),
    Fut(Box<STy>),
    Set(Box<STy>),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum STerm {
    Ident(String, Pos),
    Int(Integer, Pos),
    /// A rational literal `n/d`, with its sign on the numerator (§1.2).
    Rat(Integer, Integer, Pos),
    Str(String, Pos),
    App(String, Vec<STerm>, Pos),
    SetLit(Vec<STerm>, Pos),
    /// A type ascription `(t : τ)` (§1.3).
    Asc(Box<STerm>, STy, Pos),
}

impl STerm {
    pub fn pos(&self) -> Pos {
        match self {
            STerm::Ident(_, p)
            | STerm::Int(_, p)
            | STerm::Rat(_, _, p)
            | STerm::Asc(_, _, p)
            | STerm::Str(_, p)
            | STerm::App(_, _, p)
            | STerm::SetLit(_, p) => *p,
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SQuery {
    pub pred: String,
    pub args: Vec<STerm>,
    pub pos: Pos,
}

/// An actual of a call: a term, or `φ!`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SActual {
    Term(STerm),
    Bang(String, Pos),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SAct {
    /// `k⟨t⟩`
    Send(String, STerm, Pos),
    /// `f(e…)`: a receive `k(x)`, a procedure call or a pure call, decided by what `f` is.
    App(String, Vec<SActual>, Pos),
    /// An explicit receive `k(x)` (the KL1 front-end writes receives unambiguously).
    Recv(String, String, Pos),
    Unify(STerm, STerm, Pos),
    /// `w := t`; the flag says whether `w` was written with `!`.
    Bind(String, bool, STerm, Pos),
    Wait(String, String, Pos),
    Spawn(String, Vec<SActual>, Pos),
    Once(SQuery),
    All(AllKind, STerm, STerm, SQuery, Pos),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SProc {
    Nil,
    Seq(SAct, Box<SProc>),
    If(SQuery, Box<SProc>, Box<SProc>),
    Par(Box<SProc>, Box<SProc>),
    NewChan(String, STy, u32, Box<SProc>, Pos),
    NewFut(String, STy, Box<SProc>, Pos),
    Exists(String, STy, Box<SProc>, Pos),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SMode {
    In,
    Out,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SParam {
    Val(SMode, STy),
    Prom(STy),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SItem {
    Data { name: String, params: Vec<(String, bool, Pos)>, alts: Vec<(String, Vec<STy>)>, pos: Pos },
    Ext { name: String, ty: STy, pos: Pos },
    Pred { name: String, params: Vec<SParam>, pos: Pos },
    Table { name: String, params: Vec<SParam>, rows: Vec<Vec<STerm>>, pos: Pos },
    Proc { name: String, params: Vec<SParam>, pos: Pos },
    Clause { head: String, params: Vec<(String, Pos)>, body: SProc, pos: Pos },
    Main { body: SProc, pos: Pos },
}

#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct SProgram {
    pub items: Vec<SItem>,
}
