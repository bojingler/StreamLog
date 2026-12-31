//! Surface syntax tree: what a parser produces before names are resolved. Both front-ends
//! build this tree; `lower` turns it into the core language.

use crate::facts::FileRows;
use crate::lexer::{Diag, Pos};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use streamlog_core::{AllKind, Ends, Integer, Pole};

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum STy {
    /// A base type, or a data type applied to its type arguments (none for `δ`).
    Named(String, Vec<STy>, Pos),
    /// A type parameter; the flag says whether it is name-free, `⋄α` (§1.9).
    Param(String, bool, Pos),
    /// `ch(μ)`, `snd(μ)` or `rcv(μ)` (v0.13): the ends, the value type and the types of
    /// the capabilities of the messages
    Ch(Ends, Box<STy>, Vec<STy>),
    Fut(Box<STy>),
    Set(Box<STy>),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum STerm {
    Ident(String, Pos),
    /// `c⁺` or `c⁻` (ASCII `c^+`, `c^-`): an end of a channel bound by `ν` (§1.3, v0.13).
    End(String, Pole, Pos),
    Int(Integer, Pos),
    /// A rational literal `n/d`, with its sign on the numerator (§1.2).
    Rat(Integer, Integer, Pos),
    Str(String, Pos),
    App(String, Vec<STerm>, Pos),
    SetLit(Vec<STerm>, Pos),
    /// A type ascription `(t : τ)` (§1.3).
    Asc(Box<STerm>, STy, Pos),
    /// An arithmetic expression `a op b` (operator notation, docs/language/syntax.md).
    Arith(ArithOp, Box<STerm>, Box<STerm>, Pos),
    /// A negation `-a` of something that is not a numeral.
    Neg(Box<STerm>, Pos),
    /// List notation `[a, b | t]`: the elements and the tail, `nil` if there is none.
    List(Vec<STerm>, Option<Box<STerm>>, Pos),
}

/// The arithmetic operators. `+`, `-` and `*` mean `int::` or `rat::` by the types; `/` is
/// `rat::div`, and `div` and `mod` are `int::div` and `int::mod`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ArithOp {
    Add,
    Sub,
    Mul,
    Div,
    IntDiv,
    Mod,
}

/// The comparisons, tests in the canonical order (`ord::`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CmpOp {
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
}

/// An atom of a condition, of the query of `once` or of an all form, or of a pure goal: a
/// call, a comparison or an equation.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SAtom {
    Call(SQuery),
    Cmp(CmpOp, STerm, STerm, Pos),
    Eq(STerm, STerm, Pos),
}

/// The condition of an `if`, or the query of `once` or of an all form: one atom, or a
/// sequence of them.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SCond {
    pub atoms: Vec<SAtom>,
    pub pos: Pos,
}

impl SCond {
    pub fn single(q: SQuery) -> SCond {
        let pos = q.pos;
        SCond { atoms: vec![SAtom::Call(q)], pos }
    }
}

impl STerm {
    pub fn pos(&self) -> Pos {
        match self {
            STerm::Ident(_, p)
            | STerm::End(_, _, p)
            | STerm::Int(_, p)
            | STerm::Rat(_, _, p)
            | STerm::Asc(_, _, p)
            | STerm::Arith(_, _, _, p)
            | STerm::Neg(_, p)
            | STerm::List(_, _, p)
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
    /// `k⟨t ; w̄⟩`, `k` a channel or, with a mark, one of its ends (v0.13)
    Send(String, Option<Pole>, STerm, Vec<SActual>, Pos),
    /// `f(e…)`: a receive `k(x)`, a procedure call or a pure call, decided by what `f` is.
    /// `f(ē)`: a call, or a receive `k(x)` if `f` is a channel. The flag says that the first actual
    /// begins with a parenthesis: `p((x))` is a call, and `k((x))` is no receive.
    App(String, Vec<SActual>, Pos, bool),
    /// An explicit receive `k(x ; ȳ)`: the KL1 front-end writes receives unambiguously, and
    /// the formal syntax with an end or with capabilities (v0.13).
    Recv(String, Option<Pole>, String, Vec<String>, Pos),
    Unify(STerm, STerm, Pos),
    /// `w := t`; the flag says whether `w` was written with `!`.
    Bind(String, bool, STerm, Pos),
    Wait(String, String, Pos),
    Spawn(String, Vec<SActual>, Pos),
    /// `group w q(ē)` (v0.13): the capability, written like a promise actual, and the call.
    Group(SActual, String, Vec<SActual>, Pos),
    Once(SCond),
    All(AllKind, STerm, STerm, SCond, Pos),
    /// A comparison standing where an action stands: an atom of a pure goal.
    Cmp(CmpOp, STerm, STerm, Pos),
    /// `¬p(ū)` / `not p(ū)`: a negated call, a goal of a pure clause only (§1.4).
    Not(SQuery, Pos),
    /// `t = agg{z̄:τ̄ | p(ū)}`: an aggregate, a goal of a pure clause only (§1.4). A tuple
    /// variable has its type written in the formal syntax; the KL1 front-end may leave it
    /// out and infer it.
    Agg(Box<SAgg>),
}

/// An aggregate as written.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SAgg {
    pub kind: streamlog_core::AggKind,
    pub dest: STerm,
    pub tuple: Vec<(String, Option<STy>, Pos)>,
    pub atom: SQuery,
    pub pos: Pos,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SProc {
    Nil,
    Seq(SAct, Box<SProc>),
    If(SCond, Box<SProc>, Box<SProc>),
    Par(Box<SProc>, Box<SProc>),
    /// `on k(x ; ȳ) then P else Q` (v0.13)
    On(String, Option<Pole>, String, Vec<String>, Box<SProc>, Box<SProc>, Pos),
    /// `(νc:τ ; prom(σ̄), κ) P`: the value type and the capability types of the messages
    NewChan(String, STy, Vec<STy>, u32, Box<SProc>, Pos),
    NewFut(String, STy, Box<SProc>, Pos),
    Exists(String, STy, Box<SProc>, Pos),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SMode {
    In,
    Out,
}

/// `from "file" [encoding "…"] [format "…"]` in a table declaration.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct STableSource {
    /// The path as written, relative to the directory of the declaring file.
    pub path: String,
    /// The encoding the declaration names, if any (used without a byte order mark).
    pub encoding: Option<String>,
    /// The format the declaration names, if any (else the file's extension decides).
    pub format: Option<String>,
    pub pos: Pos,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SParam {
    Val(SMode, STy),
    Prom(STy),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SItem {
    Data {
        name: String,
        params: Vec<(String, bool, Pos)>,
        alts: Vec<(String, Vec<STy>)>,
        pos: Pos,
    },
    Ext {
        name: String,
        ty: STy,
        pos: Pos,
    },
    Pred {
        name: String,
        params: Vec<SParam>,
        pos: Pos,
    },
    Table {
        name: String,
        params: Vec<SParam>,
        /// The rows written in the declaration.
        rows: Vec<Vec<STerm>>,
        /// The file the table's other rows are read from, `from "…"` (docs/reference/files.md,
        /// *Tables read from files*).
        source: Option<STableSource>,
        /// The rows read from that file when the program is loaded. A copy of the item, for
        /// the other files of the program or for another attempt, shares them.
        file_rows: Arc<FileRows>,
        pos: Pos,
    },
    Proc {
        name: String,
        params: Vec<SParam>,
        pos: Pos,
    },
    /// A clause. Its head has patterns (docs/language/syntax.md, *Patterns*) and, for a procedure,
    /// it may have a guard (*Clause sets*); after `crate::clauses` the head has variables
    /// only and there is no guard.
    Clause {
        head: String,
        params: Vec<STerm>,
        guard: Option<SGuard>,
        body: SProc,
        pos: Pos,
    },
    Main {
        body: SProc,
        pos: Pos,
    },
}

/// The guard of a clause, `guard | body`: a condition, in the formal syntax with binders
/// `(∃x:τ)` for its variables before it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SGuard {
    pub binders: Vec<(String, STy, Pos)>,
    pub cond: SCond,
    pub pos: Pos,
}

/// A clause as its source wrote it, kept for the printers when `crate::clauses` translates
/// it: its head, its guard, its body, and binders for every variable the source leaves
/// implicit (the head's, the guard's, and in the KL1-flavoured syntax all of them).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SWritten {
    pub binders: Vec<(String, STy, Pos)>,
    pub head: Vec<STerm>,
    pub guard: Option<SCond>,
    pub body: SProc,
    pub pos: Pos,
}

#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct SProgram {
    pub items: Vec<SItem>,
    /// Written in the KL1-flavoured syntax, whose variables are spelled as such.
    pub kl1: bool,
    /// Warnings the parser found: variables that occur only once (`crate::singletons`).
    pub warnings: Vec<Diag>,
    /// The clauses as written of each predicate or procedure whose clauses `crate::clauses`
    /// translated: one entry per clause of a predicate (`None` for a clause it left as it
    /// was), one per clause of a procedure's clause set.
    pub written: BTreeMap<String, Vec<Option<SWritten>>>,
    /// The `include` lines of the file, in order (docs/language/syntax.md, *Included files*). In a
    /// program the loader has put together, those of the root file.
    pub includes: Vec<(SInclude, Pos)>,
    /// In a program the loader has put together from several files: the symbols that the
    /// files other than the root declare, with the name of the file. The printers of the
    /// program as written leave them out, since they print the root file.
    pub included: BTreeMap<String, String>,
    /// The comments of the root file under the place of the item that follows each
    /// (`streamlog_core::Sources::comments`).
    pub comments: BTreeMap<String, Vec<String>>,
    /// Where the places that a message of the checker names begin (`Sources::spots`).
    pub spots: BTreeMap<String, streamlog_core::Spot>,
    /// The names of the files the program was read from, as the loader returns them, the
    /// root first (named by the empty string), for the positions of `Sources::spans`.
    pub names: Vec<String>,
    /// Where each item begins and ends in the text it was read from, one entry per item
    /// as read (several items read from one declaration share it); empty once the items
    /// have been translated.
    pub extents: Vec<(Pos, Pos)>,
    /// The data types that may get more cases later, for the text of this program: the open public
    /// types of the library modules it includes (`crate::files::PUBLIC`). A clause set must have
    /// a clause for the values it does not know yet.
    pub open: BTreeSet<String>,
}

/// What an `include` line names (docs/language/syntax.md, *Included files*).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SInclude {
    /// A file, relative to the directory of the file that includes it.
    File(String),
    /// A module of the standard library, such as `listkit`.
    Module(String),
}
