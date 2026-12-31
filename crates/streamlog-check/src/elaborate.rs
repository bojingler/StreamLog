//! The elaboration of operator notation (docs/language/syntax.md, *Operators and lists*). A program
//! as written with arithmetic, comparisons, sequences of atoms in query positions and list
//! notation becomes the program of §1, with calls of the built-ins of §1.8, as Appendix C
//! of the specification describes and as decided for 0.2.
//!
//! Checking the program as written ([`crate::Checker`] with `notation` set) finds the type of
//! every expression and the context before every condition ([`Notes`]). From them the
//! elaboration places the calls of an expression, innermost first and left to right, each
//! with a fresh local bound by `∃`:
//! - in a pure goal, directly before the atom that contains the expression;
//! - before an action without a query (send, bind, call, spawn, the unify action), in
//!   `once`s;
//! - in a query position (the condition of `if`, the query of `once` or of an all form), in
//!   the query, which becomes a call of a generated predicate. An expression that is total
//!   as a whole and whose operands are ground before the form is the exception: it moves
//!   into a `once` before the form.
//!
//! The result is checked again by the core checker. That it is accepted is the invariant of
//! the elaboration; what it rejects there (a generated predicate that is not GPU-eligible,
//! say) is reported with the source of the generated predicate.

use crate::CheckError;
use crate::typing::{Gamma, Notes, ground, mark_ground, mark_unify, sig_params};
use std::collections::{BTreeMap, BTreeSet};
use streamlog_core::notation::{self, Cmp};
use streamlog_core::{
    Action, Actual, AllKind, Goal, Mode, PredKind, PredSig, Proc, ProcClause, Program, PureClause, Query,
    Symbol, Term, Ty, Var, atoms_to_string, builtin,
};

/// The call of a built-in that an expression stands for, with its fresh local.
struct Call {
    var: Var,
    ty: Ty,
    query: Query,
}

/// An atom of a goal or of a condition.
enum Atom {
    Call(Query),
    Unify(Term, Term),
}

/// A predicate the elaboration generated, with the condition it stands for.
pub struct Generated {
    pub name: Symbol,
    /// The condition or query as written, for diagnostics.
    pub source: String,
    /// `if`, `once` or `all`.
    pub form: &'static str,
}

impl Generated {
    /// What the predicate stands for, in the terms of the source.
    pub fn describe(&self) -> String {
        let (what, of) = match self.form {
            "if" => ("the condition", ""),
            "once" => ("the query", " of `once`"),
            _ => ("the query", " of the all form"),
        };
        format!("`{}` is the predicate generated for {what} `{}`{of}", self.name, self.source)
    }
}

struct Expand<'p> {
    prog: &'p Program,
    notes: &'p Notes,
    next_id: u32,
    /// Every predicate and procedure name in use, the generated ones included.
    taken: BTreeSet<Symbol>,
    /// How many predicates each clause has generated so far, by form.
    counters: BTreeMap<String, u32>,
    /// The predicates generated for the clause being elaborated.
    pending: Vec<(Symbol, PredSig, PureClause)>,
    generated: Vec<Generated>,
    errors: Vec<CheckError>,
    /// The clause being elaborated: its name, for generated names, and its place, for
    /// diagnostics.
    clause: String,
    place: String,
}

/// The program of §1 for a program as written with operator notation, and the predicates
/// generated for it. `prog` is the program as written, ascriptions included, and `notes`
/// what checking it found.
pub fn expand(prog: &Program, notes: &Notes) -> Result<(Program, Vec<Generated>), Vec<CheckError>> {
    let mut ex = Expand {
        prog,
        notes,
        next_id: prog.next_id,
        taken: prog.preds.keys().chain(prog.procs.keys()).cloned().collect(),
        counters: BTreeMap::new(),
        pending: Vec::new(),
        generated: Vec::new(),
        errors: Vec::new(),
        clause: String::new(),
        place: String::new(),
    };
    let mut out = prog.clone();
    out.conds.clear();
    out.annotated = None;
    out.written = None;
    for (p, clauses) in &prog.clauses {
        let body = clauses.iter().map(|c| PureClause { params: c.params.clone(), body: ex.goal(&c.body) });
        out.clauses.insert(p.clone(), body.collect());
    }
    for (q, clauses) in &prog.proc_clauses {
        ex.clause = q.to_string();
        ex.place = format!("clause of {q}");
        let body = clauses.iter().map(|c| ProcClause { params: c.params.clone(), body: ex.proc(&c.body) });
        out.proc_clauses.insert(q.clone(), body.collect());
        ex.flush(&mut out, Some(q));
    }
    ex.clause = "main".into();
    ex.place = "main".into();
    out.main = ex.proc(&prog.main);
    ex.flush(&mut out, None);
    out.next_id = ex.next_id;
    if ex.errors.is_empty() { Ok((out, ex.generated)) } else { Err(ex.errors) }
}

/// Adds to a rejection of the expansion what the generated predicates it names stand for.
pub fn explain(errors: Vec<CheckError>, generated: &[Generated]) -> Vec<CheckError> {
    errors
        .into_iter()
        .map(|mut e| {
            let named = |g: &&Generated| {
                e.msg.contains(&format!("`{}`", g.name)) || e.place.ends_with(&format!(" {}", g.name))
            };
            if let Some(g) = generated.iter().find(named) {
                e.msg = format!("{}; {}", e.msg, g.describe());
            }
            e
        })
        .collect()
}

/// The variables of terms, in the order of their first occurrence.
fn vars_in_order<'t>(ts: impl IntoIterator<Item = &'t Term>, out: &mut Vec<Var>) {
    for t in ts {
        match t {
            Term::Var(x) => {
                if !out.contains(x) {
                    out.push(x.clone());
                }
            }
            Term::Ctor(_, args) | Term::Tup(args) => vars_in_order(args, out),
            Term::Set(elems) => vars_in_order(elems.iter(), out),
            Term::Asc(b) => vars_in_order([&b.0], out),
            Term::Int(_) | Term::Rat(_) | Term::Str(_) | Term::Name(_) | Term::End(..) => {}
        }
    }
}

/// The types written in ascriptions inside terms.
fn ascribed<'t>(ts: impl IntoIterator<Item = &'t Term>, out: &mut Vec<Ty>) {
    for t in ts {
        match t {
            Term::Asc(b) => {
                out.push(b.1.clone());
                ascribed([&b.0], out);
            }
            Term::Ctor(_, args) | Term::Tup(args) => ascribed(args, out),
            Term::Set(elems) => ascribed(elems.iter(), out),
            _ => {}
        }
    }
}

/// Whether every operator of an expression has an answer for all inputs.
fn total(t: &Term) -> bool {
    !t.any_subterm(true, |u| notation::expr(u).is_some_and(|(op, _, _)| !op.total()))
}

fn atoms_of(g: &Goal) -> Vec<Atom> {
    let mut atoms = Vec::new();
    let mut at = g;
    loop {
        match at {
            Goal::True => return atoms,
            Goal::Call(q, rest) => {
                atoms.push(Atom::Call(q.clone()));
                at = rest;
            }
            Goal::Unify(a, b, rest) => {
                atoms.push(Atom::Unify(a.clone(), b.clone()));
                at = rest;
            }
            // A condition is lowered from atoms only (calls, comparisons, equations).
            Goal::Exists(_, _, rest) | Goal::Not(_, rest) | Goal::Agg(_, rest) => at = rest,
        }
    }
}

fn goal_of(atoms: Vec<Atom>) -> Goal {
    let mut g = Goal::True;
    for atom in atoms.into_iter().rev() {
        g = match atom {
            Atom::Call(q) => Goal::Call(q, Box::new(g)),
            Atom::Unify(a, b) => Goal::Unify(a, b, Box::new(g)),
        };
    }
    g
}

/// The calls of an expression as `once`s before `p`, their locals bound first.
fn hoisted(calls: Vec<Call>, p: Proc) -> Proc {
    let mut p = p;
    for c in calls.iter().rev() {
        p = Proc::Act(Action::Once(c.query.clone()), Box::new(p));
    }
    for c in calls.into_iter().rev() {
        p = Proc::Exists(c.var, c.ty, Box::new(p));
    }
    p
}

impl Expand<'_> {
    fn fresh(&mut self) -> Var {
        let v = Var::new("t", self.next_id);
        self.next_id += 1;
        v
    }

    /// The term with every expression replaced by the local of its last call; the calls are
    /// added to `calls`, innermost first and left to right.
    fn lift(&mut self, t: &Term, calls: &mut Vec<Call>) -> Term {
        if !notation::has_expr(t) {
            return t.clone();
        }
        if let Some((op, id, args)) = notation::expr(t) {
            let mut operands: Vec<Term> = args.iter().map(|a| self.lift(a, calls)).collect();
            let ty = self.notes.exprs.get(&id).cloned().unwrap_or(Ty::Int);
            let name = op.builtin(ty == Ty::Rat).unwrap_or("int::add");
            if op == notation::Arith::Neg {
                operands.insert(0, Term::Int(streamlog_core::Integer::from(0i64)));
            }
            let var = self.fresh();
            operands.push(Term::Var(var.clone()));
            calls.push(Call {
                var: var.clone(),
                ty,
                query: Query { pred: Symbol::new(name), args: operands },
            });
            return Term::Var(var);
        }
        match t {
            Term::Ctor(c, args) => Term::Ctor(c.clone(), args.iter().map(|a| self.lift(a, calls)).collect()),
            Term::Asc(b) => Term::asc(self.lift(&b.0, calls), b.1.clone()),
            other => other.clone(),
        }
    }

    /// As [`Self::lift`], for the expressions that may move before a query form: those that
    /// are total as a whole and whose operands are ground before it. The others stay.
    fn lift_total(&mut self, t: &Term, before: &Gamma, calls: &mut Vec<Call>) -> Term {
        if !notation::has_expr(t) {
            return t.clone();
        }
        if notation::expr(t).is_some() {
            return if total(t) && ground(before, t) { self.lift(t, calls) } else { t.clone() };
        }
        match t {
            Term::Ctor(c, args) => {
                Term::Ctor(c.clone(), args.iter().map(|a| self.lift_total(a, before, calls)).collect())
            }
            Term::Asc(b) => Term::asc(self.lift_total(&b.0, before, calls), b.1.clone()),
            other => other.clone(),
        }
    }

    /// An atom with its expressions lifted; a comparison becomes its test.
    fn atom(&mut self, q: &Query, calls: &mut Vec<Call>) -> Query {
        let args: Vec<Term> = q.args.iter().map(|a| self.lift(a, calls)).collect();
        match (Cmp::of(q.pred.as_str()), args.as_slice()) {
            (Some(c), [a, b]) => c.expand(a.clone(), b.clone()),
            _ => Query { pred: q.pred.clone(), args },
        }
    }

    /// A pure goal: the calls of each expression stand directly before its atom.
    fn goal(&mut self, g: &Goal) -> Goal {
        enum Item {
            Exists(Var, Ty),
            Atom(Atom),
            Not(Query),
            Agg(Box<streamlog_core::Aggregate>),
        }
        let mut items = Vec::new();
        let mut at = g;
        loop {
            let mut calls = Vec::new();
            let atom = match at {
                Goal::True => break,
                Goal::Exists(x, ty, rest) => {
                    items.push(Item::Exists(x.clone(), ty.clone()));
                    at = rest;
                    continue;
                }
                // The lowering admits no expression inside a negated call or an aggregate.
                Goal::Not(q, rest) => {
                    items.push(Item::Not(q.clone()));
                    at = rest;
                    continue;
                }
                Goal::Agg(a, rest) => {
                    items.push(Item::Agg(a.clone()));
                    at = rest;
                    continue;
                }
                Goal::Call(q, rest) => {
                    at = rest;
                    Atom::Call(self.atom(q, &mut calls))
                }
                Goal::Unify(a, b, rest) => {
                    at = rest;
                    Atom::Unify(self.lift(a, &mut calls), self.lift(b, &mut calls))
                }
            };
            items.extend(calls.iter().map(|c| Item::Exists(c.var.clone(), c.ty.clone())));
            items.extend(calls.into_iter().map(|c| Item::Atom(Atom::Call(c.query))));
            items.push(Item::Atom(atom));
        }
        let mut out = Goal::True;
        for item in items.into_iter().rev() {
            out = match item {
                Item::Exists(x, ty) => Goal::Exists(x, ty, Box::new(out)),
                Item::Atom(Atom::Call(q)) => Goal::Call(q, Box::new(out)),
                Item::Atom(Atom::Unify(a, b)) => Goal::Unify(a, b, Box::new(out)),
                Item::Not(q) => Goal::Not(q, Box::new(out)),
                Item::Agg(a) => Goal::Agg(a, Box::new(out)),
            };
        }
        out
    }

    /// A process. Generated predicates are numbered in textual order, so a query is
    /// elaborated before what follows it.
    fn proc(&mut self, p: &Proc) -> Proc {
        match p {
            Proc::Nil => Proc::Nil,
            Proc::Act(a, rest) => {
                let (calls, act) = self.action(a);
                let rest = self.proc(rest);
                hoisted(calls, Proc::Act(act, Box::new(rest)))
            }
            Proc::If(q, p1, p2) => {
                let (calls, q) = self.form_query(q, "if", None);
                let (p1, p2) = (self.proc(p1), self.proc(p2));
                hoisted(calls, Proc::If(q, Box::new(p1), Box::new(p2)))
            }
            Proc::Par(a, b) => Proc::Par(Box::new(self.proc(a)), Box::new(self.proc(b))),
            Proc::On(k, x, ys, a, b) => {
                let a = self.proc(a);
                Proc::On(k.clone(), x.clone(), ys.clone(), Box::new(a), Box::new(self.proc(b)))
            }
            Proc::NewChan(c, ty, cap, rest) => {
                Proc::NewChan(c.clone(), ty.clone(), *cap, Box::new(self.proc(rest)))
            }
            Proc::NewFut(f, ty, rest) => Proc::NewFut(f.clone(), ty.clone(), Box::new(self.proc(rest))),
            Proc::Exists(x, ty, rest) => Proc::Exists(x.clone(), ty.clone(), Box::new(self.proc(rest))),
        }
    }

    /// An action, and the calls that go into `once`s before it.
    fn action(&mut self, a: &Action) -> (Vec<Call>, Action) {
        let mut calls = Vec::new();
        let act = match a {
            Action::Send(k, t, ws) => Action::Send(k.clone(), self.lift(t, &mut calls), ws.clone()),
            Action::Unify(x, y) => {
                let x = self.lift(x, &mut calls);
                Action::Unify(x, self.lift(y, &mut calls))
            }
            Action::Bind(w, t) => Action::Bind(w.clone(), self.lift(t, &mut calls)),
            Action::Call(q, es) => Action::Call(q.clone(), self.actuals(es, &mut calls)),
            Action::Spawn(q, es) => Action::Spawn(q.clone(), self.actuals(es, &mut calls)),
            Action::Group(w, q, es) => Action::Group(w.clone(), q.clone(), self.actuals(es, &mut calls)),
            Action::Once(q) => {
                let (calls, q) = self.form_query(q, "once", None);
                return (calls, Action::Once(q));
            }
            Action::All(kind, d, t, q) => {
                let (calls, q) = self.form_query(q, "all", Some(*kind));
                return (calls, Action::All(*kind, d.clone(), t.clone(), q));
            }
            Action::Recv(..) | Action::Wait(..) => a.clone(),
        };
        (calls, act)
    }

    fn actuals(&mut self, es: &[Actual], calls: &mut Vec<Call>) -> Vec<Actual> {
        es.iter()
            .map(|e| match e {
                Actual::Term(t) => Actual::Term(self.lift(t, calls)),
                cap => cap.clone(),
            })
            .collect()
    }

    /// The query of an `if`, a `once` or an all form, and the calls that move into `once`s
    /// before the form.
    fn form_query(&mut self, q: &Query, form: &'static str, kind: Option<AllKind>) -> (Vec<Call>, Query) {
        let Some(k) = notation::cond_index(q) else {
            return (Vec::new(), q.clone());
        };
        let Some(goal) = self.prog.conds.get(k) else {
            return (Vec::new(), q.clone());
        };
        let mut before = self.notes.conds.get(&k).cloned().unwrap_or_default();
        // The exception: total expressions with ground operands move before the form.
        let mut calls = Vec::new();
        let atoms: Vec<Atom> = atoms_of(goal)
            .into_iter()
            .map(|atom| match atom {
                Atom::Call(q) => Atom::Call(Query {
                    pred: q.pred.clone(),
                    args: q.args.iter().map(|a| self.lift_total(a, &before, &mut calls)).collect(),
                }),
                Atom::Unify(a, b) => {
                    let a = self.lift_total(&a, &before, &mut calls);
                    Atom::Unify(a, self.lift_total(&b, &before, &mut calls))
                }
            })
            .collect();
        for c in &calls {
            before.insert(c.var.clone(), (c.ty.clone(), true));
        }
        // A single call or comparison with plain terms is the query itself.
        if let [Atom::Call(single)] = atoms.as_slice() {
            if !single.args.iter().any(notation::has_expr) {
                let query = match (Cmp::of(single.pred.as_str()), single.args.as_slice()) {
                    (Some(c), [a, b]) => c.expand(a.clone(), b.clone()),
                    _ => single.clone(),
                };
                return (calls, query);
            }
        }
        // Otherwise a predicate generated for the sequence.
        let mut params = Vec::new();
        let mut ascriptions = Vec::new();
        for atom in &atoms {
            let terms: Vec<&Term> = match atom {
                Atom::Call(q) => q.args.iter().collect(),
                Atom::Unify(a, b) => vec![a, b],
            };
            vars_in_order(terms.iter().copied(), &mut params);
            ascribed(terms.iter().copied(), &mut ascriptions);
        }
        let body = self.goal(&goal_of(atoms));
        let types: Vec<Ty> =
            params.iter().map(|x| before.get(x).map_or(Ty::Int, |(t, _)| t.clone())).collect();
        let by_groundness: Vec<Mode> = params
            .iter()
            .map(|x| if before.get(x).is_some_and(|(_, gr)| *gr) { Mode::In } else { Mode::Out })
            .collect();
        let all_out = vec![Mode::Out; params.len()];
        let modes = match kind {
            Some(AllKind::Tabled | AllKind::Gpu) if self.well_moded(&params, &all_out, &body) => all_out,
            _ => by_groundness,
        };
        // A type parameter the body mentions must be one of the signature (§1.9).
        let own: Vec<Symbol> = sig_params(&types).into_iter().map(|(a, _)| a).collect();
        if let Some((a, nf)) = sig_params(&ascriptions).into_iter().find(|(a, _)| !own.contains(a)) {
            let (what, of) = match form {
                "if" => ("the condition", ""),
                "once" => ("the query", " of `once`"),
                _ => ("the query", " of the all form"),
            };
            let place = match form {
                "if" => "the `if`",
                "once" => "the `once`",
                _ => "the all form",
            };
            self.errors.push(CheckError {
                place: self.place.clone(),
                msg: format!(
                    "{what} `{}`{of} mentions the type parameter `{}` only in an ascription, and the predicate generated for it could not mention it, since a clause mentions only the type parameters of its signature (§1.9); bind a variable of that type before {place} and use it there",
                    atoms_to_string(goal),
                    streamlog_core::param_to_string(&a, nf)
                ),
                at: None,
            });
        }
        let name = self.name(form);
        let mut args: Vec<Term> = params.iter().cloned().map(Term::Var).collect();
        let (mut params, mut modes, mut types) = (params, modes, types);
        // A predicate has at least one parameter (§1.6). A sequence without variables, such
        // as `1 div 0 > 0`, gets an input it does not use, and is called with 0.
        if params.is_empty() {
            params.push(self.fresh());
            modes.push(Mode::In);
            types.push(Ty::Int);
            args.push(Term::int(0));
        }
        let sig = PredSig { kind: PredKind::Pred, params: modes.into_iter().zip(types).collect() };
        let query = Query { pred: name.clone(), args };
        self.pending.push((name.clone(), sig, PureClause { params, body }));
        self.generated.push(Generated { name, source: atoms_to_string(goal), form });
        (calls, query)
    }

    /// Whether a generated clause is well-moded with the given modes: every input of every
    /// call ground where it stands, and every parameter and local ground at the end (§2.4).
    fn well_moded(&self, params: &[Var], modes: &[Mode], body: &Goal) -> bool {
        let mut g: Gamma =
            params.iter().zip(modes).map(|(x, m)| (x.clone(), (Ty::Int, *m == Mode::In))).collect();
        let mut at = body;
        loop {
            match at {
                Goal::True => return g.values().all(|(_, gr)| *gr),
                Goal::Exists(x, ty, rest) => {
                    g.insert(x.clone(), (ty.clone(), false));
                    at = rest;
                }
                Goal::Unify(a, b, rest) => {
                    g = mark_unify(&g, a, b);
                    at = rest;
                }
                // A generated clause comes from the atoms of a condition, which has neither.
                Goal::Not(..) | Goal::Agg(..) => return false,
                Goal::Call(q, rest) => {
                    let modes: Vec<Mode> = match (builtin(q.pred.as_str()), self.prog.preds.get(&q.pred)) {
                        (Some(b), _) => b.instance(&Ty::Int).into_iter().map(|(m, _)| m).collect(),
                        (None, Some(sig)) => sig.params.iter().map(|(m, _)| *m).collect(),
                        (None, None) => return false,
                    };
                    let mut outs = Vec::new();
                    for (u, m) in q.args.iter().zip(modes) {
                        match m {
                            Mode::In if !ground(&g, u) => return false,
                            Mode::In => {}
                            Mode::Out => outs.push(u),
                        }
                    }
                    g = mark_ground(&g, outs);
                    at = rest;
                }
            }
        }
    }

    /// `<clause>_<form><n>`, numbered in textual order within the clause, with a suffix
    /// where the program already uses the name.
    fn name(&mut self, form: &str) -> Symbol {
        let counter = self.counters.entry(form.to_string()).or_insert(0);
        *counter += 1;
        let base = format!("{}_{form}{}", self.clause, counter);
        let mut name = Symbol::new(&base);
        let mut suffix = 0;
        while self.taken.contains(&name) {
            suffix += 1;
            name = Symbol::new(&format!("{base}_{suffix}"));
        }
        self.taken.insert(name.clone());
        name
    }

    /// Declares the predicates generated for the clause just elaborated, after the
    /// declaration of its procedure (or at the end, for the initial process).
    fn flush(&mut self, out: &mut Program, after: Option<&Symbol>) {
        self.counters.clear();
        let at = after
            .and_then(|q| out.decl_order.iter().position(|s| s == q))
            .map_or(out.decl_order.len(), |i| i + 1);
        for (i, (name, sig, clause)) in self.pending.drain(..).enumerate() {
            out.preds.insert(name.clone(), sig);
            out.clauses.insert(name.clone(), vec![clause]);
            out.decl_order.insert(at + i, name);
        }
    }
}
