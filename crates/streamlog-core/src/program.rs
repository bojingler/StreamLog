//! Programs `⟨D, Cls, Tab, P₀⟩` (spec §1.6).

use crate::ids::{Name, Symbol, Var};
use crate::proc::{Goal, Proc, Query};
use crate::term::{Ctor, Mode, ParamTy, Term, Ty, canon_cmp};
use std::collections::BTreeMap;

/// `data δ = g₁(τ̄₁) | … | a₁ | …`. Alternatives are kept in declaration order, which is
/// the order `≺` uses.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct DataDecl {
    pub name: Symbol,
    pub alts: Vec<(Symbol, Vec<Ty>)>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PredKind {
    /// Declared by `pred`: zero or more handwritten clauses.
    Pred,
    /// Declared by `table`: no handwritten clause; one induced clause per row.
    Table,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PredSig {
    pub kind: PredKind,
    pub params: Vec<(Mode, Ty)>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ProcSig {
    pub params: Vec<ParamTy>,
}

/// A pure clause `p(y₁,…,yₙ) :- G` with a linear head.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PureClause {
    pub params: Vec<Var>,
    pub body: Goal,
}

/// The clause `q(y₁,…,yₙ) :- B` of a procedure, with a linear head.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ProcClause {
    pub params: Vec<Var>,
    pub body: Proc,
}

/// The name of the only built-in pure predicate, `member : −τ × +set(τ)`.
pub const MEMBER: &str = "member";

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Program {
    pub datas: Vec<DataDecl>,
    /// Environment channels `Ext` with their payload types, in declaration order.
    pub ext: Vec<(Symbol, Ty)>,
    pub preds: BTreeMap<Symbol, PredSig>,
    /// Handwritten clauses, in textual order. Only `pred` symbols have entries.
    pub clauses: BTreeMap<Symbol, Vec<PureClause>>,
    /// Rows of each table: a set, kept ascending in `≺` and without duplicates.
    pub tables: BTreeMap<Symbol, Vec<Vec<Term>>>,
    pub procs: BTreeMap<Symbol, ProcSig>,
    /// All clauses written for each procedure. A well-formed program has exactly one.
    pub proc_clauses: BTreeMap<Symbol, Vec<ProcClause>>,
    /// The initial process `P₀`.
    pub main: Proc,
    /// Declaration order of predicates and procedures, for printing.
    pub decl_order: Vec<Symbol>,
    /// The first identifier not used by any binder of the program.
    pub next_id: u32,
}

impl Drop for Program {
    /// Takes the processes and goals apart without recursion (see [`Proc::dismantle`]), so
    /// that a program as deep as the parsers allow can be dropped on any thread.
    fn drop(&mut self) {
        self.main.dismantle();
        for clause in self.proc_clauses.values_mut().flatten() {
            clause.body.dismantle();
        }
        for clause in self.clauses.values_mut().flatten() {
            clause.body.dismantle();
        }
    }
}

impl Program {
    pub fn empty() -> Program {
        Program {
            datas: Vec::new(),
            ext: Vec::new(),
            preds: BTreeMap::new(),
            clauses: BTreeMap::new(),
            tables: BTreeMap::new(),
            procs: BTreeMap::new(),
            proc_clauses: BTreeMap::new(),
            main: Proc::Nil,
            decl_order: Vec::new(),
            next_id: 0,
        }
    }

    pub fn data(&self, name: &Symbol) -> Option<&DataDecl> {
        self.datas.iter().find(|d| &d.name == name)
    }

    /// Looks up a constructor or constant: its data type, its `Ctor` and argument types.
    pub fn ctor(&self, name: &Symbol) -> Option<(&DataDecl, Ctor, &[Ty])> {
        for d in &self.datas {
            for (idx, (alt, tys)) in d.alts.iter().enumerate() {
                if alt == name {
                    return Some((d, Ctor { name: alt.clone(), idx: idx as u32 }, tys));
                }
            }
        }
        None
    }

    /// The payload type of an environment channel.
    pub fn ext_payload(&self, name: &Symbol) -> Option<&Ty> {
        self.ext.iter().find(|(n, _)| n == name).map(|(_, t)| t)
    }

    /// `Δ₀`: the typing of the environment channels.
    pub fn delta0(&self) -> BTreeMap<Name, Ty> {
        self.ext.iter().map(|(n, t)| (Name::Ext(n.clone()), Ty::ch(t.clone()))).collect()
    }

    /// The single clause of a procedure, if the program is well-formed for it.
    pub fn proc_clause(&self, q: &Symbol) -> Option<&ProcClause> {
        match self.proc_clauses.get(q).map(Vec::as_slice) {
            Some([c]) => Some(c),
            _ => None,
        }
    }

    /// The clauses of a `pred` or `table` symbol in the order S-CALL uses (§1.6, §3.4):
    /// handwritten clauses in textual order, induced row clauses in the order `≺` of
    /// their rows. The two never mix. Returns `None` for an undeclared symbol.
    pub fn pure_clauses(&self, p: &Symbol) -> Option<Vec<PureClause>> {
        let sig = self.preds.get(p)?;
        Some(match sig.kind {
            PredKind::Pred => self.clauses.get(p).cloned().unwrap_or_default(),
            PredKind::Table => self
                .tables
                .get(p)
                .map(|rows| rows.iter().map(|r| row_clause(r)).collect())
                .unwrap_or_default(),
        })
    }

    /// Inserts the rows of a table as a set in canonical order.
    pub fn set_table_rows(&mut self, p: Symbol, mut rows: Vec<Vec<Term>>) {
        rows.sort_by(|a, b| canon_cmp(&Term::Tup(a.clone()), &Term::Tup(b.clone())));
        rows.dedup();
        self.tables.insert(p, rows);
    }
}

/// The clause induced by a table row: `p(y₁,…,yₙ) :- (y₁ = a₁) . … . (yₙ = aₙ) . 0`.
fn row_clause(row: &[Term]) -> PureClause {
    let params: Vec<Var> = (0..row.len()).map(|i| Var::new("y", i as u32)).collect();
    let mut body = Goal::True;
    for (y, a) in params.iter().zip(row.iter()).rev() {
        body = Goal::Unify(Term::Var(y.clone()), a.clone(), Box::new(body));
    }
    PureClause { params, body }
}

impl Query {
    pub fn new(pred: &str, args: Vec<Term>) -> Query {
        Query { pred: Symbol::new(pred), args }
    }
}
