//! GPU eligibility (specification v0.12, §3.6): the fragment on which `tabled all` and
//! `@gpu all` are defined. A predicate is GPU-eligible if it is a table, or it and every
//! `pred` reachable from it are *flat*: a closed signature whose `+` positions are relation
//! positions (`+set(ρ)` for a row type `ρ`), and clauses built from seven forms of goals,
//! of which those that create values (computing built-ins, aggregates) stand only in
//! predicates outside recursion.

use std::collections::{BTreeMap, BTreeSet};
use streamlog_core::{
    Action, AllKind, Goal, MEMBER, Mode, PredKind, Proc, Program, Query, Slot, Symbol, Term, Ty, Var,
    builtin, is_builtin_symbol,
};

/// The predicates a goal uses through its atoms: calls, negated calls and aggregates.
/// Built-ins are not predicates of `Reach(p)`: they have no clauses (§3.6).
fn uses(g: &Goal, out: &mut Vec<Symbol>) {
    let mut g = g;
    loop {
        let (q, rest) = match g {
            Goal::True => return,
            Goal::Unify(_, _, rest) | Goal::Exists(_, _, rest) => {
                g = rest;
                continue;
            }
            Goal::Call(q, rest) | Goal::Not(q, rest) => (q, rest),
            Goal::Agg(a, rest) => (&a.atom, rest),
        };
        if !is_builtin_symbol(q.pred.as_str()) {
            out.push(q.pred.clone());
        }
        g = rest;
    }
}

/// `Reach(p)`: the predicates reachable from `p` through the atoms of clauses, in calls,
/// negated calls and aggregates, including `p`.
pub fn reach(prog: &Program, p: &Symbol) -> BTreeSet<Symbol> {
    let mut seen = BTreeSet::new();
    let mut todo = vec![p.clone()];
    while let Some(q) = todo.pop() {
        if !seen.insert(q.clone()) {
            continue;
        }
        for clause in prog.clauses.get(&q).into_iter().flatten() {
            uses(&clause.body, &mut todo);
        }
    }
    seen
}

/// Whether the group of `p` (§1.9) is recursive: `p` uses itself, directly or through
/// other predicates.
fn recursive(prog: &Program, p: &Symbol) -> bool {
    let mut todo = Vec::new();
    for clause in prog.clauses.get(p).into_iter().flatten() {
        uses(&clause.body, &mut todo);
    }
    let mut seen = BTreeSet::new();
    while let Some(q) = todo.pop() {
        if &q == p {
            return true;
        }
        if !seen.insert(q.clone()) {
            continue;
        }
        for clause in prog.clauses.get(&q).into_iter().flatten() {
            uses(&clause.body, &mut todo);
        }
    }
    false
}

/// The kinds of row types (§3.6).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Row {
    /// `int`, `rat`, `string`.
    Base,
    /// A data type all of whose constructors are constants.
    Enumeration,
    /// An instance of a data type each of whose constructors is a constant or takes
    /// arguments of base types and enumerations only.
    Record,
}

/// The kind of a row type, or `None` if the type is not one.
fn row(prog: &Program, ty: &Ty) -> Option<Row> {
    match ty {
        Ty::Int | Ty::Rat | Ty::Str => Some(Row::Base),
        Ty::Data(..) if ty.is_closed() => {
            let ctors = prog.ctor_arg_types(ty)?;
            if ctors.iter().all(Vec::is_empty) {
                return Some(Row::Enumeration);
            }
            let flat = |t: &Ty| matches!(row(prog, t), Some(Row::Base | Row::Enumeration));
            ctors.iter().all(|args| args.iter().all(flat)).then_some(Row::Record)
        }
        _ => None,
    }
}

/// The row type of a relation position: `+set(ρ)` for a row type `ρ`.
fn relation(prog: &Program, mode: Mode, ty: &Ty) -> Option<Ty> {
    match (mode, ty) {
        (Mode::In, Ty::Set(rho)) if row(prog, rho).is_some() => Some((**rho).clone()),
        _ => None,
    }
}

/// A computing built-in (§3.6): a built-in other than `member` with an output, whose types
/// are all base types. No schema of §1.8 with `⋄α` has an output besides `member` and the
/// built-ins over sets and lists, so the slots decide it.
fn computing(name: &str) -> bool {
    builtin(name).is_some_and(|b| {
        name != MEMBER
            && b.params.iter().any(|(m, _)| *m == Mode::Out)
            && b.params.iter().all(|(_, s)| matches!(s, Slot::Int | Slot::Rat | Slot::Str))
    })
}

/// One clause of a flat predicate, with its relation parameters and their row types.
struct Clause<'a> {
    prog: &'a Program,
    rel: BTreeMap<Var, Ty>,
    /// Whether the predicate's group is recursive, so that no goal may create a value.
    recursive: bool,
}

impl Clause<'_> {
    /// A simple term: a constant, or a variable that is not a relation parameter.
    fn simple(&self, t: &Term) -> bool {
        match t {
            Term::Var(x) => !self.rel.contains_key(x),
            Term::Int(_) | Term::Rat(_) | Term::Str(_) => true,
            Term::Ctor(_, args) => args.is_empty(),
            // An ascription is removed before the program runs (§1.3).
            Term::Asc(b) => self.simple(&b.0),
            Term::Name(_) | Term::Set(_) | Term::Tup(_) => false,
        }
    }

    fn not_simple(&self, t: &Term, place: &str) -> String {
        match t {
            Term::Var(x) if self.rel.contains_key(x) => format!(
                "the relation parameter `{x}` occurs {place}; a relation parameter is read by `member` or passed on as the relation argument of a call, and nothing else"
            ),
            _ => format!("{place} the term `{t}` is not a variable or a constant"),
        }
    }

    /// A row pattern for the row type `rho`: a simple term at a base type or an
    /// enumeration; a constant, or a constructor applied to simple terms, at a record type.
    fn row_pattern(&self, t: &Term, rho: &Ty) -> Result<(), String> {
        let t = match t {
            Term::Asc(b) => &b.0,
            t => t,
        };
        match row(self.prog, rho) {
            Some(Row::Base | Row::Enumeration) if self.simple(t) => Ok(()),
            Some(Row::Record) => match t {
                Term::Ctor(_, args) if args.iter().all(|a| self.simple(a)) => Ok(()),
                Term::Int(_) | Term::Rat(_) | Term::Str(_) => Ok(()),
                _ => Err(format!(
                    "the first argument of `member` on a relation of a record type is `{t}`, not a constructor pattern: a variable there would put constructed values into a column (§3.6)"
                )),
            },
            _ => Err(self.not_simple(t, "as the first argument of `member`")),
        }
    }

    /// An atom of the forms 2 to 5 of §3.6. Returns whether it creates a value (form 5).
    fn atom(&self, q: &Query, negated: bool) -> Result<bool, String> {
        let name = q.pred.as_str();
        if name == MEMBER {
            // 4. `member(t, s)` with a relation parameter `s` and a row pattern `t`.
            let (Some(t), Some(Term::Var(s))) = (q.args.first(), q.args.get(1)) else {
                return Err("it calls `member` on something other than a relation parameter".to_string());
            };
            let Some(rho) = self.rel.get(s) else {
                return Err(format!(
                    "it calls `member` on `{s}`, which is not a relation parameter: `member` reads a relation parameter only (§3.6)"
                ));
            };
            self.row_pattern(t, rho)?;
            return Ok(false);
        }
        if is_builtin_symbol(name) {
            let Some(b) = builtin(name) else {
                return Err(format!("it calls `{name}`, which is not a built-in"));
            };
            if let Some(bad) = q.args.iter().find(|t| !self.simple(t)) {
                return Err(self.not_simple(bad, &format!("in the call of `{name}`")));
            }
            if b.is_test() {
                return Ok(false); // 3.
            }
            if computing(name) {
                return Ok(!negated); // 5.; negated, it binds nothing (6.)
            }
            return Err(format!(
                "it calls the built-in `{name}`, which is neither a test nor a computing built-in between base types (§3.6)"
            ));
        }
        // 2. A call of a table or of a flat predicate: relation arguments where the callee
        // has relation positions, simple terms elsewhere.
        let Some(sig) = self.prog.preds.get(&q.pred) else {
            return Err(format!("it calls `{name}`, which is not declared"));
        };
        for ((m, ty), t) in sig.params.iter().zip(&q.args) {
            if relation(self.prog, *m, ty).is_some() {
                if !matches!(t, Term::Var(x) if self.rel.contains_key(x)) {
                    return Err(format!(
                        "the relation argument `{t}` of the call of `{name}` is not a relation parameter of the clause (§3.6)"
                    ));
                }
            } else if !self.simple(t) {
                return Err(self.not_simple(t, &format!("in the call of `{name}`")));
            }
        }
        Ok(false)
    }

    fn goal(&self, g: &Goal) -> Result<(), String> {
        let mut g = g;
        loop {
            let creates = match g {
                Goal::True => return Ok(()),
                Goal::Exists(_, _, rest) => {
                    g = rest;
                    continue;
                }
                // 1. Equations between simple terms.
                Goal::Unify(a, b, rest) => {
                    if !self.simple(a) || !self.simple(b) {
                        // The equation of a pattern in the head (docs/syntax.md, *Patterns*).
                        if let Term::Var(y) = a {
                            if y.base.as_str().starts_with('#') {
                                let mut p = streamlog_core::Printer::new(streamlog_core::Style::Unicode);
                                p.lists = true;
                                return Err(format!(
                                    "the pattern `{}` of its head is not function-free",
                                    p.term(b)
                                ));
                            }
                        }
                        let bad = if self.simple(a) { b } else { a };
                        return Err(self.not_simple(bad, &format!("in the equation `{a} = {b}`")));
                    }
                    g = rest;
                    continue;
                }
                Goal::Call(q, rest) => {
                    let creates = self.atom(q, false)?;
                    g = rest;
                    creates.then(|| format!("it computes a value with `{}`", q.pred))
                }
                // 6. A negated call of the forms 2 to 5.
                Goal::Not(q, rest) => {
                    self.atom(q, true)?;
                    g = rest;
                    None
                }
                // 7. An aggregate over the forms 2 and 4, with a simple destination.
                Goal::Agg(a, rest) => {
                    if a.atom.pred.as_str() != MEMBER && is_builtin_symbol(a.atom.pred.as_str()) {
                        return Err(format!(
                            "an aggregate ranges over a table, a flat predicate or `member` on a relation parameter, not over the built-in `{}` (§3.6)",
                            a.atom.pred
                        ));
                    }
                    self.atom(&a.atom, false)?;
                    if !self.simple(&a.dest) {
                        return Err(self.not_simple(&a.dest, "as the destination of an aggregate"));
                    }
                    g = rest;
                    Some(format!("it computes a value with `{}`", a.kind.word()))
                }
            };
            if let Some(what) = creates {
                if self.recursive {
                    return Err(format!(
                        "{what}, and its group is recursive: only predicates outside recursion create values, or the extension could be infinite (§3.6)"
                    ));
                }
            }
        }
    }
}

/// Whether the extension of the GPU-eligible `p` needs what v0.12 added (§3.6): relation
/// positions, or a reachable clause with a negated call, an aggregate or a built-in with an
/// output.
pub fn needs_v012(prog: &Program, p: &Symbol) -> bool {
    uses_v012(prog, p, false)
}

/// Whether the extension of the GPU-eligible `p` needs, of what v0.12 added, more than
/// negated calls of tables, predicates and tests: relation positions, an aggregate, a
/// built-in with an output, or a negated call of another built-in. The bulk engine
/// evaluates negated calls (since 0.2.28, W5 slice 4a), not yet the rest.
pub fn needs_v012_beyond_negation(prog: &Program, p: &Symbol) -> bool {
    uses_v012(prog, p, true)
}

/// Whether `p` reaches a predicate with relation positions (`+set(ρ)` parameters, §3.6),
/// whose extension depends on the sets a query passes. The bulk engine evaluates `ext(p)`
/// once, at load, so it does not take them yet (W5, slice 4).
pub fn reaches_relation_positions(prog: &Program, p: &Symbol) -> bool {
    reach(prog, p)
        .iter()
        .any(|q| prog.preds.get(q).is_some_and(|sig| sig.params.iter().any(|(m, _)| *m == Mode::In)))
}

fn uses_v012(prog: &Program, p: &Symbol, negation_allowed: bool) -> bool {
    reach(prog, p).iter().any(|q| {
        prog.preds.get(q).is_some_and(|sig| sig.params.iter().any(|(m, _)| *m == Mode::In))
            || prog.clauses.get(q).into_iter().flatten().any(|c| {
                let mut g = &c.body;
                loop {
                    match g {
                        Goal::True => return false,
                        Goal::Agg(..) => return true,
                        Goal::Not(q, rest) => {
                            if !negation_allowed || builtin(q.pred.as_str()).is_some_and(|b| !b.is_test()) {
                                return true;
                            }
                            g = rest;
                        }
                        Goal::Call(q, rest) => {
                            if builtin(q.pred.as_str()).is_some_and(|b| !b.is_test()) {
                                return true;
                            }
                            g = rest;
                        }
                        Goal::Unify(_, _, rest) | Goal::Exists(_, _, rest) => g = rest,
                    }
                }
            })
    })
}

/// The first predicate that a `tabled all` or `@gpu all` of the program queries and whose
/// extension needs what v0.12 added ([`needs_v012`]), with the place of the query. A
/// predicate that only `all`, `once` and `if` query runs as before, whatever the wider
/// fragment says of it.
pub fn bulk_query_needs_v012(prog: &Program) -> Option<(Symbol, String)> {
    query_needing(prog, &[AllKind::Tabled, AllKind::Gpu], needs_v012)
}

/// The first predicate that an `@gpu all` of the program queries and that reaches relation
/// positions ([`reaches_relation_positions`]), with the place of the query: the parallel
/// runtime evaluates `tabled all` over every GPU-eligible predicate, and the bulk engine
/// everything of v0.12 but relation arguments (W5, slice 4).
pub fn gpu_query_with_relation_positions(prog: &Program) -> Option<(Symbol, String)> {
    query_needing(prog, &[AllKind::Gpu], reaches_relation_positions)
}

fn query_needing(
    prog: &Program,
    kinds: &[AllKind],
    needs: fn(&Program, &Symbol) -> bool,
) -> Option<(Symbol, String)> {
    let walk = |p: &Proc, place: &str| -> Option<(Symbol, String)> {
        let mut found = None;
        let mut visit = |q: &Query| {
            if found.is_none() && !is_builtin_symbol(q.pred.as_str()) && needs(prog, &q.pred) {
                found = Some((q.pred.clone(), place.to_string()));
            }
        };
        let mut stack = vec![p];
        while let Some(p) = stack.pop() {
            match p {
                Proc::Nil => {}
                Proc::Act(act, rest) => {
                    if let Action::All(kind, _, _, q) = act {
                        if kinds.contains(kind) {
                            visit(q);
                        }
                    }
                    stack.push(rest);
                }
                Proc::If(_, a, b) | Proc::Par(a, b) => {
                    stack.push(a);
                    stack.push(b);
                }
                Proc::NewChan(_, _, _, rest) | Proc::NewFut(_, _, rest) | Proc::Exists(_, _, rest) => {
                    stack.push(rest)
                }
            }
        }
        found
    };
    if let Some(found) = walk(&prog.main, "main") {
        return Some(found);
    }
    prog.proc_clauses
        .iter()
        .flat_map(|(q, clauses)| clauses.iter().map(move |c| (q, c)))
        .find_map(|(q, c)| walk(&c.body, &format!("clause of {q}")))
}

/// Whether `p` is GPU-eligible, and if not, why (§3.6).
pub fn gpu_eligible(prog: &Program, p: &Symbol) -> Result<(), String> {
    if is_builtin_symbol(p.as_str()) {
        return Err(format!("`{p}` is a built-in, not a table or a flat predicate"));
    }
    for q in reach(prog, p) {
        let Some(sig) = prog.preds.get(&q) else {
            return Err(format!("it reaches `{q}`, which is not declared"));
        };
        let who = |what: &str| {
            if q == *p { format!("it {what}") } else { format!("it reaches `{q}`, which {what}") }
        };
        if sig.params.iter().any(|(_, t)| !t.is_closed()) {
            return Err(who(
                "has type parameters in its signature; a flat predicate has a closed signature (§3.6)",
            ));
        }
        if sig.kind != PredKind::Pred {
            continue;
        }
        if sig.params.iter().any(|(m, t)| *m == Mode::In && relation(prog, *m, t).is_none()) {
            return Err(who(
                "has an input parameter that is not a relation, `+set(ρ)` for a row type `ρ`; a flat predicate has outputs, and relations as its only inputs (§3.6)",
            ));
        }
        let recursive = recursive(prog, &q);
        for clause in prog.clauses.get(&q).into_iter().flatten() {
            let rel = clause
                .params
                .iter()
                .zip(&sig.params)
                .filter_map(|(y, (m, t))| relation(prog, *m, t).map(|rho| (y.clone(), rho)))
                .collect();
            let c = Clause { prog, rel, recursive };
            c.goal(&clause.body).map_err(|why| format!("in a clause of `{q}`, {why}"))?;
        }
    }
    Ok(())
}
