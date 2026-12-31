//! Programs `⟨D, Cls, Tab, P₀⟩` (spec §1.6).

use crate::ids::{Name, Symbol, Var};
use crate::proc::{Goal, Mapper, Proc, Query, Strip};
use crate::table::Table;
use crate::term::{Ctor, Mode, ParamTy, Term, Ty};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// Rows of constants. A copy shares them.
pub type Rows = Arc<Table>;

/// `data δ(π₁,…,πₙ) = g₁(τ̄₁) | … | a₁ | …` (§1.2, §1.9). Alternatives are kept in
/// declaration order, which is the order `≺` uses at every instance.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct DataDecl {
    pub name: Symbol,
    /// The type parameters, with their marks (`true` for name-free).
    pub params: Vec<(Symbol, bool)>,
    pub alts: Vec<(Symbol, Vec<Ty>)>,
}

/// The data types of the prelude (§1.9): `list(α)`, `option(α)`, `pair(α, β)`, and since
/// v0.13 `std::error` and `std::outcome`, the outcomes of groups.
pub const PRELUDE_TYPES: [&str; 5] = ["list", "option", "pair", "std::error", "std::outcome"];
/// The constants and constructors of the prelude.
pub const PRELUDE_CTORS: [&str; 12] = [
    "nil",
    "cons",
    "none",
    "some",
    "pair",
    "std::fail",
    "std::poisoned",
    "std::closed",
    "std::dropped",
    "std::aborted",
    "std::done",
    "std::failed",
];

impl DataDecl {
    /// The declaration's type at its own parameters, `δ(π̄)`.
    pub fn own_type(&self) -> Ty {
        Ty::Data(self.name.clone(), self.params.iter().map(|(a, nf)| Ty::Param(a.clone(), *nf)).collect())
    }

    /// The instance substitution that maps the parameters to `args` (§1.9).
    pub fn sigma(&self, args: &[Ty]) -> Vec<((Symbol, bool), Ty)> {
        self.params.iter().cloned().zip(args.iter().cloned()).collect()
    }

    /// Whether the declaration is one of the prelude's.
    pub fn is_prelude(&self) -> bool {
        PRELUDE_TYPES.contains(&self.name.as_str())
    }
}

/// The five declarations of the prelude, in their fixed order of alternatives (§1.9):
///
/// ```text
/// data std::error   = std::fail | std::poisoned(std::error) | std::closed | std::dropped | std::aborted
/// data std::outcome = std::done | std::failed(std::error)
/// ```
pub fn prelude() -> Vec<DataDecl> {
    let a = || Ty::Param(Symbol::new("α"), false);
    let b = || Ty::Param(Symbol::new("β"), false);
    let alpha = (Symbol::new("α"), false);
    let beta = (Symbol::new("β"), false);
    vec![
        DataDecl {
            name: Symbol::new("list"),
            params: vec![alpha.clone()],
            alts: vec![(Symbol::new("nil"), vec![]), (Symbol::new("cons"), vec![a(), Ty::list(a())])],
        },
        DataDecl {
            name: Symbol::new("option"),
            params: vec![alpha.clone()],
            alts: vec![(Symbol::new("none"), vec![]), (Symbol::new("some"), vec![a()])],
        },
        DataDecl {
            name: Symbol::new("pair"),
            params: vec![alpha, beta],
            alts: vec![(Symbol::new("pair"), vec![a(), b()])],
        },
        DataDecl {
            name: Symbol::new("std::error"),
            params: vec![],
            alts: vec![
                (Symbol::new("std::fail"), vec![]),
                (Symbol::new("std::poisoned"), vec![Ty::error()]),
                (Symbol::new("std::closed"), vec![]),
                (Symbol::new("std::dropped"), vec![]),
                (Symbol::new("std::aborted"), vec![]),
            ],
        },
        DataDecl {
            name: Symbol::new("std::outcome"),
            params: vec![],
            alts: vec![(Symbol::new("std::done"), vec![]), (Symbol::new("std::failed"), vec![Ty::error()])],
        },
    ]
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

/// A clause as its source wrote it, with patterns in its head and, for a procedure, a guard
/// (docs/language/syntax.md, *Patterns* and *Clause sets*). The front end translates such clauses into
/// those of §1.6, which are what the checker and the machines read; the printers print
/// these, and the checker names them in its messages.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct WrittenClause {
    /// The variables the source leaves implicit, with their types: those of the head and of
    /// the guard, and in the KL1-flavoured syntax every implicit one.
    pub binders: Vec<(Var, Ty)>,
    /// The patterns of the head.
    pub head: Vec<Term>,
    /// The atoms of the guard, if there is one (procedures only).
    pub guard: Option<Goal>,
    pub body: WrittenBody,
}

/// The body of a [`WrittenClause`]: a goal for a predicate, a process for a procedure.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum WrittenBody {
    Goal(Goal),
    Proc(Proc),
}

/// Where a program read from several files comes from (docs/language/syntax.md, *Included files*).
/// The program is one; this only tells the printers of the program as written what the root
/// file holds, since `fmt` prints that file and not the files it includes, and the messages
/// where the places they name stand ([`Spot`]). Two programs that differ only in where
/// their places stand are equal: a position is no part of a program's meaning.
#[derive(Clone, Debug, Default)]
pub struct Sources {
    /// The `include` lines of the root file, in order.
    pub includes: Vec<Include>,
    /// The data types, environment channels, tables, predicates and procedures that the
    /// files other than the root declare, each with the name of its file.
    pub included: BTreeMap<Symbol, String>,
    /// Where each place that a message of the checker can name begins in the source: `data
    /// d`, `ext c`, `signature of p`, `table p`, `procedure q`, `clause 2 of p`, `clause of
    /// q`, `main` (docs/reference/diagnostics.md, *Diagnostics*).
    pub spots: BTreeMap<String, Spot>,
    /// Where each node of the body of a clause, or of the initial process, stands in the
    /// source: one entry per node in the order in which the checker visits them, a node
    /// before its continuation and its branches (`Proc` and `Goal` alike), `None` for a
    /// node that was not written, such as `0`. Keyed as `spots` (`clause 2 of p`, `clause
    /// of q`, `main`). A message of the checker that names a node stands there
    /// ([`Sources::spot_at`]).
    pub spans: BTreeMap<String, Vec<Option<Spot>>>,
    /// The comments of the root file, each under the place of the item that follows it in
    /// the source, keyed as `spots` and also `include 1`, `include 2`, … for its include
    /// lines, `header` for those before its first token and `end` for those after its last
    /// item: the text after each `%`, in order. The printers of the program as written put
    /// them back before their item (`streamlog fmt`, C27).
    pub comments: BTreeMap<String, Vec<String>>,
}

impl PartialEq for Sources {
    fn eq(&self, other: &Sources) -> bool {
        self.includes == other.includes && self.included == other.included
    }
}

impl Eq for Sources {}

/// Where a place of a program begins: the name of its file (empty for the root file, as
/// `Diag::file` has it), and its line and column, counted from 1 in characters.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Spot {
    pub file: String,
    pub line: u32,
    pub col: u32,
}

impl Sources {
    /// The file that declares the symbol a message names in `place` (such as `clause 2 of
    /// mid` or `data point`), if that is a file other than the root.
    pub fn file_of(&self, place: &str) -> Option<&str> {
        let words = place.split(|c: char| c.is_whitespace() || c == '`' || c == ',');
        words.filter_map(|w| self.included.get(&Symbol::new(w))).map(String::as_str).next()
    }

    /// The comments that stand before the item at `place` (see [`Sources::comments`]), as
    /// lines `%…` each ending in a newline.
    pub fn comments_at(&self, place: &str) -> String {
        self.comments.get(place).into_iter().flatten().map(|c| format!("%{c}\n")).collect()
    }

    /// Where the place a message names begins, if the loader recorded it.
    pub fn spot(&self, place: &str) -> Option<&Spot> {
        self.spots.get(place)
    }

    /// Where a message stands: at node `node` of the body that `spans` keys by `body`,
    /// when the message names one and the source wrote it, else where `place` begins.
    pub fn spot_at(&self, place: &str, at: Option<&(String, usize)>) -> Option<&Spot> {
        at.and_then(|(body, node)| self.spans.get(body)?.get(*node)?.as_ref()).or_else(|| self.spot(place))
    }
}

/// What an `include` line names.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Include {
    /// A file, as written: relative to the directory of the file that includes it.
    File(String),
    /// A module of the standard library, such as `listkit`.
    Module(Symbol),
}

/// A table whose rows are read from a file when the program is loaded (docs/reference/files.md,
/// *Tables read from files*): the declaration as written, for the printers. The rows
/// themselves, the file's and the written ones, are in [`Program::tables`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TableFile {
    /// The path as written, relative to the directory of the declaring file.
    pub path: String,
    /// The encoding the declaration names, if any.
    pub encoding: Option<String>,
    /// The format the declaration names, if any.
    pub format: Option<String>,
    /// The rows written in the declaration, in the order written.
    pub written: Vec<Vec<Term>>,
}

impl TableFile {
    /// ` from "path"`, with ` encoding "…"` and ` format "…"` if the declaration names them:
    /// the same text in both syntaxes.
    pub fn source_text(&self) -> String {
        let mut out = format!(" from {}", crate::quoted(&self.path));
        if let Some(e) = &self.encoding {
            out.push_str(&format!(" encoding {}", crate::quoted(e)));
        }
        if let Some(f) = &self.format {
            out.push_str(&format!(" format {f:?}"));
        }
        out
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Program {
    pub datas: Vec<DataDecl>,
    /// Environment channels `Ext` with their payload types, in declaration order.
    pub ext: Vec<(Symbol, Ty)>,
    pub preds: BTreeMap<Symbol, PredSig>,
    /// Handwritten clauses, in textual order. Only `pred` symbols have entries.
    pub clauses: BTreeMap<Symbol, Vec<PureClause>>,
    /// Rows of each table: a set, kept ascending in `≺` and without duplicates
    /// ([`Program::set_table_rows`] is the one place that makes it so). There may be millions,
    /// so whoever runs the program shares these and nobody changes them in place.
    pub tables: BTreeMap<Symbol, Rows>,
    /// The tables read from files, with their declarations as written.
    pub table_files: BTreeMap<Symbol, TableFile>,
    pub procs: BTreeMap<Symbol, ProcSig>,
    /// All clauses written for each procedure. A well-formed program has exactly one.
    pub proc_clauses: BTreeMap<Symbol, Vec<ProcClause>>,
    /// The initial process `P₀`.
    pub main: Proc,
    /// Declaration order of predicates and procedures, for printing.
    pub decl_order: Vec<Symbol>,
    /// The first identifier not used by any binder of the program.
    pub next_id: u32,
    /// The program as written, with its type ascriptions and rational literals, if it has
    /// any (§1.3). The checker and the printers read it; everything that runs reads the
    /// program itself, which is this one with its ascriptions removed.
    pub annotated: Option<Box<Program>>,
    /// The atoms of the conditions and queries written with operator notation, indexed by
    /// the query `#cond(k)` that stands for each (`crate::notation`). Empty once the program
    /// is elaborated.
    pub conds: Vec<Goal>,
    /// The program as its source wrote it, operator notation included, once it has been
    /// elaborated: the printers keep the notation. `None` if the source used none.
    pub written: Option<Box<Program>>,
    /// The clauses as written of the predicates and procedures whose clauses have patterns
    /// or guards (docs/language/syntax.md, *Patterns* and *Clause sets*): for a predicate one entry
    /// per clause of `clauses`, `None` where that clause is written as it stands; for a
    /// procedure one entry per clause of its clause set, which `proc_clauses` holds as one
    /// clause.
    pub written_clauses: BTreeMap<Symbol, Vec<Option<WrittenClause>>>,
    /// The include lines of the root file and what the other files declare, for a program
    /// read from several files; empty otherwise.
    pub sources: Sources,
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
        for clause in self.written_clauses.values_mut().flatten().flatten() {
            match &mut clause.body {
                WrittenBody::Goal(g) => g.dismantle(),
                WrittenBody::Proc(p) => p.dismantle(),
            }
        }
    }
}

impl Program {
    /// The argument types of the constructors of a data type at an instance, in the order
    /// of the declaration (§1.2), or `None` if the type is no instance of a declared one.
    pub fn ctor_arg_types(&self, ty: &Ty) -> Option<Vec<Vec<Ty>>> {
        let Ty::Data(d, args) = ty else { return None };
        let decl = self.datas.iter().find(|decl| &decl.name == d)?;
        let sigma = decl.sigma(args);
        Some(decl.alts.iter().map(|(_, ts)| ts.iter().map(|t| t.instantiate(&sigma)).collect()).collect())
    }

    /// Whether a clause of the program has a negated call or an aggregate (v0.12, §1.4).
    pub fn has_negation_or_aggregates(&self) -> bool {
        self.clauses.values().flatten().any(|c| c.body.has_negation_or_aggregate())
    }

    /// The first construct of specification v0.13 the program uses, if any: in the types
    /// of its declarations, in its procedure clauses or in `P₀` (see [`Proc::v013_feature`]).
    /// The machines refuse such a program at load until they run v0.13.
    pub fn v013_feature(&self) -> Option<&'static str> {
        let tys = self
            .datas
            .iter()
            .filter(|d| !d.name.as_str().starts_with("std::"))
            .flat_map(|d| d.alts.iter().flat_map(|(_, ts)| ts.iter()))
            .chain(self.ext.iter().map(|(_, t)| t))
            .chain(self.preds.values().flat_map(|s| s.params.iter().map(|(_, t)| t)))
            .chain(self.procs.values().flat_map(|s| {
                s.params.iter().map(|p| match p {
                    ParamTy::Val(_, t) | ParamTy::Prom(t) => t,
                })
            }));
        for t in tys {
            if let Some(what) = t.v013_feature() {
                return Some(what);
            }
        }
        self.proc_clauses
            .values()
            .flatten()
            .find_map(|c| c.body.v013_feature())
            .or_else(|| self.main.v013_feature())
    }

    /// The first construct of specification v0.13 that concerns channels, if any: an end or
    /// a capability in a message, in `P₀` or in the body of a procedure that `P₀` can reach
    /// by calls, spawns and groups. Ends and capabilities in messages exist at run time only
    /// if such a body writes them, so a declaration that is never reached (a fixture shared
    /// by several programs, say) does not count. Unlike [`Program::v013_feature`] it leaves
    /// out groups, `on` and the prelude types of v0.13, which need no knowledge of which
    /// channels are closed or abandoned.
    pub fn v013_channel_feature(&self) -> Option<&'static str> {
        let channel = |what: &&'static str| {
            matches!(
                *what,
                "a channel end" | "a channel whose messages carry capabilities" | "a capability in a message"
            )
        };
        let mut seen: std::collections::BTreeSet<Symbol> = std::collections::BTreeSet::new();
        let mut todo: Vec<&Proc> = vec![&self.main];
        while let Some(p) = todo.pop() {
            if let Some(what) = p.v013_features().into_iter().find(channel) {
                return Some(what);
            }
            p.walk_calls(&mut |q| {
                if seen.insert(q.clone()) {
                    if let Some(clauses) = self.proc_clauses.get(q) {
                        todo.extend(clauses.iter().map(|c| &c.body));
                    }
                }
            });
        }
        None
    }

    pub fn empty() -> Program {
        Program {
            datas: prelude(),
            ext: Vec::new(),
            preds: BTreeMap::new(),
            clauses: BTreeMap::new(),
            tables: BTreeMap::new(),
            table_files: BTreeMap::new(),
            procs: BTreeMap::new(),
            proc_clauses: BTreeMap::new(),
            main: Proc::Nil,
            decl_order: Vec::new(),
            next_id: 0,
            annotated: None,
            conds: Vec::new(),
            written: None,
            written_clauses: BTreeMap::new(),
            sources: Sources::default(),
        }
    }

    /// Whether the program holds operator notation that is not elaborated yet.
    pub fn has_notation(&self) -> bool {
        struct Find(bool);
        impl Mapper for Find {
            fn term(&mut self, t: &Term) -> Term {
                self.0 |= crate::notation::has_expr(t);
                t.clone()
            }
            fn query(&mut self, q: &Query) -> Query {
                self.0 |= crate::notation::query_has_notation(q);
                q.clone()
            }
        }
        let prog = self.as_written();
        if !prog.conds.is_empty() {
            return true;
        }
        let mut find = Find(false);
        prog.main.map(&mut find);
        for c in prog.clauses.values().flatten() {
            c.body.map(&mut find);
        }
        for c in prog.proc_clauses.values().flatten() {
            c.body.map(&mut find);
        }
        find.0
    }

    /// The program as its source wrote it: with operator notation and ascriptions. What the
    /// printers print, unless asked for the expansion.
    pub fn as_source(&self) -> &Program {
        self.written.as_deref().map_or_else(|| self.as_written(), Program::as_written)
    }

    /// The program the checker reads: as written, ascriptions included (§1.3, §2.7).
    pub fn as_written(&self) -> &Program {
        self.annotated.as_deref().unwrap_or(self)
    }

    /// The program with its type ascriptions removed: what §3 and §4 refer to (§1.3).
    /// `None` if it has none.
    pub fn stripped(&self) -> Option<Program> {
        struct Find(bool);
        fn ascribed(t: &Term) -> bool {
            t.any_subterm(true, |u| matches!(u, Term::Asc(_)))
        }
        impl Mapper for Find {
            fn term(&mut self, t: &Term) -> Term {
                self.0 |= ascribed(t);
                t.clone()
            }
        }
        let mut find = Find(false);
        self.main.map(&mut find);
        for c in self.clauses.values().flatten() {
            c.body.map(&mut find);
        }
        for c in self.proc_clauses.values().flatten() {
            c.body.map(&mut find);
        }
        // The rows of a table may be millions: none of them is copied.
        if !find.0 && !self.tables.values().any(|rows| rows.any_constant(ascribed)) {
            return None;
        }
        let mut out = Program::empty();
        out.datas = self.datas.clone();
        out.ext = self.ext.clone();
        out.preds = self.preds.clone();
        out.procs = self.procs.clone();
        out.decl_order = self.decl_order.clone();
        out.next_id = self.next_id;
        out.sources = self.sources.clone();
        out.main = self.main.map(&mut Strip);
        out.clauses = self
            .clauses
            .iter()
            .map(|(p, cs)| {
                let cs =
                    cs.iter().map(|c| PureClause { params: c.params.clone(), body: c.body.map(&mut Strip) });
                (p.clone(), cs.collect())
            })
            .collect();
        out.proc_clauses = self
            .proc_clauses
            .iter()
            .map(|(q, cs)| {
                let cs =
                    cs.iter().map(|c| ProcClause { params: c.params.clone(), body: c.body.map(&mut Strip) });
                (q.clone(), cs.collect())
            })
            .collect();
        for (p, rows) in &self.tables {
            if rows.any_constant(ascribed) {
                out.set_table_rows(
                    p.clone(),
                    rows.iter().map(|r| r.iter().map(Term::strip).collect()).collect(),
                );
            } else {
                out.tables.insert(p.clone(), rows.clone());
            }
        }
        Some(out)
    }

    /// The declaration of a data type, the prelude's included.
    pub fn data(&self, name: &Symbol) -> Option<&DataDecl> {
        self.datas.iter().find(|d| &d.name == name)
    }

    /// Looks up a constructor or constant: its data declaration, its `Ctor` and argument
    /// types, which may mention the declaration's parameters.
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

    /// The environment channels on which a task of the program may ever receive: all but those
    /// that occur only as the channel of a send. A channel that is handed on, in a call, a
    /// message or a clause, counts, for whoever gets it may receive on it.
    pub fn receivable(&self) -> BTreeSet<Symbol> {
        struct Names(BTreeSet<Name>);
        impl Mapper for Names {
            fn term(&mut self, t: &Term) -> Term {
                t.collect_names(&mut self.0);
                t.clone()
            }
        }
        let mut names = Names(BTreeSet::new());
        for clause in self.clauses.values().flatten() {
            clause.body.map(&mut names);
        }
        self.main.collect_names_not_sent_on(&mut names.0);
        for clause in self.proc_clauses.values().flatten() {
            clause.body.collect_names_not_sent_on(&mut names.0);
        }
        names.0.into_iter().filter_map(|n| if let Name::Ext(c) = n { Some(c) } else { None }).collect()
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
                .map(|rows| rows.iter().map(|r| row_clause(&r)).collect())
                .unwrap_or_default(),
        })
    }

    /// Inserts the rows of a table as a set in canonical order.
    pub fn set_table_rows(&mut self, p: Symbol, rows: Vec<Vec<Term>>) {
        self.tables.insert(p, Arc::new(Table::of_rows(rows)));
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::borrow::Cow;

    /// No program can write an ascription in a row, but a host may make one: found even in the
    /// last row of a large table and if nothing else has one.
    #[test]
    fn rows_are_a_set_and_an_ascription_among_them_is_removed() {
        let t = Symbol::new("t");
        let mut prog = Program::empty();
        let plain: Vec<Vec<Term>> = (0..100_000).map(|i| vec![Term::int(i)]).collect();
        // Rows in any order, some of them twice, are kept as a set.
        prog.set_table_rows(t.clone(), plain.iter().rev().chain(&plain[7..70_000]).cloned().collect());
        assert!(*prog.tables[&t] == plain.clone().into());
        assert!(prog.stripped().is_none());
        let mut rows = plain.clone();
        rows.push(vec![Term::asc(Term::int(100_000), Ty::Rat)]);
        prog.tables.insert(t.clone(), Table::from(rows).into());
        let stripped = prog.stripped().expect("the last row has an ascription");
        assert!(stripped.tables[&t].iter().take(100_000).eq(plain.iter().map(Cow::from)));
        assert_eq!(stripped.tables[&t].len(), 100_001);
        assert_eq!(stripped.tables[&t].row(100_000)[..], [Term::int(100_000)]);
    }
}
