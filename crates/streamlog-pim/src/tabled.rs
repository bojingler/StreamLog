//! `ext(p)` for the GPU-eligible predicates, computed bottom-up when the program is loaded
//! (specification §3.6 and §5, *Extensions*).
//!
//! The evaluation is semi-naive: after the first round a clause is evaluated only with one
//! of its calls restricted to the facts that the previous round added, so no derivation is
//! repeated from old facts alone. The result is the least fixpoint of `T_p`, the same set
//! that the reference machine obtains by naive iteration.
//!
//! Of specification v0.12, the predicates with negated calls are part of the rules for the
//! bulk engine ([`rules`]), which evaluates them by strata; by terms ([`extensions`]) they
//! are evaluated by `relations`, by instances and components. A predicate whose clauses
//! create values is part of the rules too when the device computes them (since 0.2.36): its
//! aggregates (`count`, `min`, `max`, and `sum` over integers, by `reduce`) and its
//! integer built-ins (`int::add`, `int::sub`, `int::mul`, `int::div`, `int::mod`, by
//! `arith`). One that creates other values (rationals, strings, sets) or negates such a
//! built-in is computed on the CPU by `relations` and given to the bulk engine as a table
//! (`Rules::computed`). Predicates with relation positions are not taken.

use std::collections::{BTreeMap, BTreeSet};
use streamlog_check::gpu_eligible;
use streamlog_core::Rows as TableRows;
use streamlog_core::{
    AggKind, Goal, PredKind, Program, PureClause, Query, Symbol, Table, Term, Ty, Var, builtin, canon_cmp,
};
use streamlog_delta::Extensions;
use streamlog_delta::datalog::{Aggregate, Atom, Evaluation, Rule, Rules, Slot, computed_of};
use streamlog_delta::device::{COUNT, GREATEST, LEAST, SUM};

type Rows = BTreeSet<Vec<Term>>;

/// The bindings of the variables of one clause, as a stack: the most recent is last.
#[derive(Default)]
struct Env(Vec<(Var, Term)>);

impl Env {
    /// The term with the bindings applied. Eligible clauses are function-free, so a term
    /// is a variable or a constant.
    fn walk(&self, t: &Term) -> Term {
        let mut t = t.clone();
        while let Term::Var(x) = &t {
            match self.0.iter().rev().find(|(y, _)| y == x) {
                Some((_, bound)) => t = bound.clone(),
                None => break,
            }
        }
        t
    }

    fn unify(&mut self, a: &Term, b: &Term) -> bool {
        let (a, b) = (self.walk(a), self.walk(b));
        match (&a, &b) {
            (Term::Var(x), Term::Var(y)) if x == y => true,
            (Term::Var(x), _) => {
                let x = x.clone();
                self.0.push((x, b));
                true
            }
            (_, Term::Var(y)) => {
                let y = y.clone();
                self.0.push((y, a));
                true
            }
            _ => a == b,
        }
    }
}

/// Where a call reads its facts from.
struct Facts<'a> {
    tables: &'a BTreeMap<Symbol, TableRows>,
    full: &'a BTreeMap<Symbol, Rows>,
    delta: &'a BTreeMap<Symbol, Rows>,
    /// The index, among the calls to derived predicates in the body, of the call that
    /// reads the delta. `None`: every call reads the full relation.
    restricted: Option<usize>,
}

/// Evaluates the rest of a clause body; `derived` counts the calls to derived predicates
/// passed so far. Every solution reports the bindings to `found`.
fn solve(goal: &Goal, env: &mut Env, facts: &Facts<'_>, derived: usize, found: &mut dyn FnMut(&Env)) {
    match goal {
        Goal::True => found(env),
        Goal::Exists(_, _, rest) => solve(rest, env, facts, derived, found),
        Goal::Unify(a, b, rest) => {
            let mark = env.0.len();
            if env.unify(a, b) {
                solve(rest, env, facts, derived, found);
            }
            env.0.truncate(mark);
        }
        // A test (§1.8): its arguments are ground here, since the clause is well-moded,
        // and it holds or not; it binds nothing (§3.6).
        Goal::Call(q, rest) if builtin(q.pred.as_str()).is_some() => {
            let b = builtin(q.pred.as_str()).expect("a built-in");
            let args: Vec<Term> = q.args.iter().map(|a| env.walk(a)).collect();
            if b.completions(&args).is_ok_and(|c| !c.is_empty()) {
                solve(rest, env, facts, derived, found);
            }
        }
        Goal::Call(q, rest) => {
            let mut each = |row: &[Term], env: &mut Env, derived: usize| {
                let mark = env.0.len();
                if q.args.len() == row.len() && q.args.iter().zip(row).all(|(a, v)| env.unify(a, v)) {
                    solve(rest, env, facts, derived, found);
                }
                env.0.truncate(mark);
            };
            if let Some(rows) = facts.tables.get(&q.pred) {
                for row in rows.iter() {
                    each(&row, env, derived);
                }
            } else {
                let source = if facts.restricted == Some(derived) { facts.delta } else { facts.full };
                for row in source.get(&q.pred).into_iter().flatten() {
                    each(row, env, derived + 1);
                }
            }
        }
        // The predicates whose clauses have these goals are evaluated by `relations`.
        Goal::Not(..) | Goal::Agg(..) => {
            unreachable!("a predicate eligible by v0.12 only is evaluated by `relations`")
        }
    }
}

/// The number of calls to derived predicates in a clause body.
fn derived_calls(goal: &Goal, tables: &BTreeMap<Symbol, TableRows>) -> usize {
    match goal {
        Goal::True => 0,
        Goal::Exists(_, _, rest) | Goal::Unify(_, _, rest) | Goal::Not(_, rest) | Goal::Agg(_, rest) => {
            derived_calls(rest, tables)
        }
        Goal::Call(q, rest) => {
            let derived = !tables.contains_key(&q.pred) && builtin(q.pred.as_str()).is_none();
            usize::from(derived) + derived_calls(rest, tables)
        }
    }
}

fn head(p: &Symbol, clause: &PureClause, env: &Env) -> Result<Vec<Term>, String> {
    let row: Vec<Term> = clause.params.iter().map(|y| env.walk(&Term::Var(y.clone()))).collect();
    if row.iter().all(Term::is_ground) {
        Ok(row)
    } else {
        Err(format!("a clause of `{p}` derives a non-ground atom: it is not well-moded"))
    }
}

/// The GPU-eligible predicates of a program as the bulk engine takes them.
struct Taken<'p> {
    /// The tables with their rows, and the predicates of `computed` with theirs.
    tables: BTreeMap<Symbol, TableRows>,
    /// The predicates that create values (specification v0.12: an aggregate or a built-in
    /// with an output in a clause of their own), outside recursion by §3.6. Their extensions
    /// are computed here, on the CPU (`relations`), and the bulk engine reads them as
    /// tables.
    computed: BTreeSet<Symbol>,
    /// The derived predicates the bulk engine evaluates, negated calls included.
    derived: Vec<&'p Symbol>,
}

/// Whether the clauses of `p` create values that the device cannot compute: a built-in
/// with an output other than the five of `int` (`arith`), a negated one, or a sum that does
/// not add integers. The other aggregates and the integer built-ins are rules for the
/// device.
fn values_beyond_the_device(prog: &Program, p: &Symbol) -> bool {
    prog.clauses.get(p).is_some_and(|clauses| beyond_the_device(clauses, false))
}

/// Whether some of the clauses create values that the device cannot compute, as for
/// [`values_beyond_the_device`]. With `sets_as_tables`, a call of `member`, negated or
/// not, reads the elements of a set as a table and creates nothing (an instance of a
/// relation value, `relations`).
pub(crate) fn beyond_the_device(clauses: &[PureClause], sets_as_tables: bool) -> bool {
    let table = |q: &Query| sets_as_tables && q.pred.as_str() == streamlog_core::MEMBER;
    clauses.iter().any(|c| {
        let mut g = &c.body;
        loop {
            match g {
                Goal::True => return false,
                Goal::Agg(a, rest) => {
                    if a.kind == AggKind::Sum && a.tuple.first().map(|(_, ty)| ty) != Some(&Ty::Int) {
                        return true;
                    }
                    g = rest;
                }
                Goal::Call(q, rest) => {
                    let value = builtin(q.pred.as_str()).is_some_and(|b| !b.is_test());
                    if value && computed_of(&q.pred).is_none() && !table(q) {
                        return true;
                    }
                    g = rest;
                }
                Goal::Not(q, rest) => {
                    if builtin(q.pred.as_str()).is_some_and(|b| !b.is_test()) && !table(q) {
                        return true;
                    }
                    g = rest;
                }
                Goal::Unify(_, _, rest) | Goal::Exists(_, _, rest) => g = rest,
            }
        }
    })
}

/// The GPU-eligible predicates of a program whose extensions are computed at load. Those
/// that reach relation positions are left out, since their extensions depend on the sets
/// of each query: they are computed when a query asks (`relations`), under `tabled all` by
/// the task, under `@gpu all` for the bulk engine, which matches the requests on the
/// device (`streamlog_delta::Instances`).
fn eligible(prog: &Program) -> Result<Taken<'_>, String> {
    let mut tables: BTreeMap<Symbol, TableRows> = BTreeMap::new();
    let (mut computed, mut derived): (Vec<&Symbol>, Vec<&Symbol>) = (Vec::new(), Vec::new());
    for p in prog
        .preds
        .keys()
        .filter(|p| gpu_eligible(prog, p).is_ok() && !streamlog_check::reaches_relation_positions(prog, p))
    {
        if prog.preds[p].kind == PredKind::Table {
            tables.insert(p.clone(), prog.tables.get(p).cloned().unwrap_or_default());
        } else if values_beyond_the_device(prog, p) {
            computed.push(p);
        } else {
            derived.push(p);
        }
    }
    if !computed.is_empty() {
        let relations = crate::relations::Relations::new(prog, computed.iter().copied());
        for p in &computed {
            let mut rows: Vec<Vec<Term>> = relations.ext_at(p, &[])?.iter().cloned().collect();
            rows.sort_by(|a, b| canon_cmp(&Term::Tup(a.clone().into()), &Term::Tup(b.clone().into())));
            tables.insert((*p).clone(), Table::from(rows).into());
        }
    }
    Ok(Taken { tables, computed: computed.into_iter().cloned().collect(), derived })
}

/// The variables of a clause as classes of equal variables, each with the constant it is
/// equated to, if any: the equations of the body, solved.
#[derive(Default)]
struct Classes {
    of: BTreeMap<Var, usize>,
    parent: Vec<usize>,
    constant: Vec<Option<Term>>,
}

impl Classes {
    fn class(&mut self, x: &Var) -> usize {
        let fresh = self.parent.len();
        let class = *self.of.entry(x.clone()).or_insert(fresh);
        if class == fresh {
            self.parent.push(fresh);
            self.constant.push(None);
        }
        self.root(class)
    }

    fn root(&self, mut class: usize) -> usize {
        while self.parent[class] != class {
            class = self.parent[class];
        }
        class
    }

    /// Records `a = b`. `Ok(false)`: the equation cannot hold.
    fn equate(&mut self, a: &Term, b: &Term) -> Result<bool, String> {
        let constant = |t: &Term| {
            if t.is_ground() { Ok(t.clone()) } else { Err(format!("`{t}` is not a variable or a constant")) }
        };
        Ok(match (a, b) {
            (Term::Var(x), Term::Var(y)) => {
                let (x, y) = (self.class(x), self.class(y));
                if x != y {
                    self.parent[y] = x;
                    match (self.constant[x].clone(), self.constant[y].take()) {
                        (Some(c), Some(d)) => return Ok(c == d),
                        (None, d) => self.constant[x] = d,
                        (Some(_), None) => {}
                    }
                }
                true
            }
            (Term::Var(x), t) | (t, Term::Var(x)) => {
                let (x, t) = (self.class(x), constant(t)?);
                match &self.constant[x] {
                    Some(c) => *c == t,
                    None => {
                        self.constant[x] = Some(t);
                        true
                    }
                }
            }
            (t, u) => constant(t)? == constant(u)?,
        })
    }

    /// The term as an argument of an atom: its constant, or its class.
    fn slot(&mut self, t: &Term) -> Result<Slot, String> {
        match t {
            Term::Var(x) => {
                let class = self.class(x);
                Ok(self.constant[class].clone().map_or(Slot::Var(class), Slot::Const))
            }
            t if t.is_ground() => Ok(Slot::Const(t.clone())),
            t => Err(format!("`{t}` is not a variable or a constant")),
        }
    }
}

/// The GPU-eligible part of the program as rules over variables and constants, for an
/// evaluator of `streamlog_delta::datalog`. A clause body is a conjunction, so its
/// equations are solved first: equal variables become one, a variable equated to a
/// constant becomes the constant, and a clause whose equations cannot hold is left out.
pub fn rules(prog: &Program) -> Result<Rules, String> {
    rules_with_origins(prog).map(|(rules, _)| rules)
}

/// A goal of a clause body as the rules take it: a call or a test with its arguments, and
/// whether its two arguments are swapped, or an aggregate with the atom it reads.
enum Item<'c> {
    Call(Symbol, Vec<Term>, bool),
    Agg(&'c streamlog_core::Aggregate, Symbol, Vec<Term>),
}

/// What a call of a clause body becomes in a rule: `Some` gives the predicate and the
/// arguments of its atom; `None` keeps the call as it is written (a predicate of the rules,
/// a test, or a computing built-in). Asked of the atoms of negated calls and aggregates too.
pub(crate) type Rename<'r> = dyn FnMut(&Query) -> Result<Option<(Symbol, Vec<Term>)>, String> + 'r;

/// As [`rules`], with the clause each rule comes from: its predicate and its index among
/// the predicate's clauses (a clause whose equations cannot hold gives no rule).
pub fn rules_with_origins(prog: &Program) -> Result<(Rules, Vec<(Symbol, usize)>), String> {
    let Taken { tables, computed, derived } = eligible(prog)?;
    let mut origins = Vec::new();
    let mut out = Rules::default();
    for p in tables.keys().chain(derived.iter().copied()) {
        out.arity.insert(p.clone(), prog.preds[p].params.len());
        // The column types: a column of type `int` holds numbers on the device.
        out.types.insert(p.clone(), prog.preds[p].params.iter().map(|(_, t)| t.clone()).collect());
    }
    out.tables = tables;
    out.computed = computed;
    for p in derived {
        for (index, clause) in prog.clauses.get(p).into_iter().flatten().enumerate() {
            let params: Vec<Term> = clause.params.iter().map(|y| Term::Var(y.clone())).collect();
            if let Some(rule) = clause_rule(p, p, &params, &clause.body, &mut |_| Ok(None))? {
                out.rules.push(rule);
                origins.push((p.clone(), index));
            }
        }
    }
    out.check()?;
    Ok((out, origins))
}

/// A clause of `p` as a rule whose head is `head(params)`: its equations solved, so that
/// equal variables are one and a variable equated to a constant is the constant; its calls,
/// tests and aggregates as atoms in the order of the body; its negated calls after them. A
/// call becomes what `rename` makes of it. `Ok(None)`: the equations cannot hold, and the
/// clause gives no rule.
pub(crate) fn clause_rule(
    p: &Symbol,
    head: &Symbol,
    params: &[Term],
    body: &Goal,
    rename: &mut Rename<'_>,
) -> Result<Option<Rule>, String> {
    let mut classes = Classes::default();
    // The calls and tests, each with whether its two arguments are swapped, and the
    // negated calls, which come after them: a negated call binds nothing, so where it
    // stands among the others changes no row.
    let mut calls: Vec<Item> = Vec::new();
    let mut negated: Vec<(Symbol, Vec<Term>)> = Vec::new();
    let mut goal = body;
    loop {
        goal = match goal {
            Goal::True => break,
            Goal::Exists(_, _, rest) => rest,
            Goal::Unify(a, b, rest) => {
                if !classes.equate(a, b).map_err(|why| format!("in a clause of `{p}`, {why}"))? {
                    return Ok(None);
                }
                rest
            }
            Goal::Call(q, rest) => {
                let (pred, args) = rename(q)?.unwrap_or_else(|| (q.pred.clone(), q.args.clone()));
                calls.push(Item::Call(pred, args, false));
                rest
            }
            // A negated test is the inverse test, its arguments swapped where the order
            // is strict: ¬(a < b) is b ≤ a.
            Goal::Not(q, rest) => {
                if let Some(atom) = rename(q)? {
                    negated.push(atom);
                    goal = rest;
                    continue;
                }
                let inverse = match q.pred.as_str() {
                    "ord::lt" => Some(("ord::le", true)),
                    "ord::le" => Some(("ord::lt", true)),
                    "ord::eq" => Some(("ord::ne", false)),
                    "ord::ne" => Some(("ord::eq", false)),
                    _ => None,
                };
                match inverse {
                    Some((test, swapped)) => {
                        calls.push(Item::Call(Symbol::new(test), q.args.clone(), swapped))
                    }
                    None if builtin(q.pred.as_str()).is_some() => {
                        return Err(format!(
                            "in a clause of `{p}`: the bulk engine does not evaluate the negated call of `{}` (specification v0.12)",
                            q.pred
                        ));
                    }
                    None => negated.push((q.pred.clone(), q.args.clone())),
                }
                rest
            }
            // An aggregate stays where it stands: it binds its destination.
            Goal::Agg(a, rest) => {
                let (pred, args) =
                    rename(&a.atom)?.unwrap_or_else(|| (a.atom.pred.clone(), a.atom.args.clone()));
                calls.push(Item::Agg(a, pred, args));
                rest
            }
        };
    }
    // The atoms are made when every equation is known.
    let mut atom = |pred: &Symbol,
                    args: &[Term],
                    negated: bool,
                    aggregate: Option<&streamlog_core::Aggregate>|
     -> Result<Atom, String> {
        let args: Result<Vec<Slot>, String> = args.iter().map(|t| classes.slot(t)).collect();
        let aggregate = match aggregate {
            None => None,
            Some(a) => {
                let mut tuple = Vec::with_capacity(a.tuple.len());
                for (z, _) in &a.tuple {
                    match classes.slot(&Term::Var(z.clone()))? {
                        Slot::Var(v) => tuple.push(v),
                        Slot::Const(_) => {
                            return Err(format!("in a clause of `{p}`, a tuple variable is a constant"));
                        }
                    }
                }
                let op = match a.kind {
                    AggKind::Count => COUNT,
                    AggKind::Sum => SUM,
                    AggKind::Min => LEAST,
                    AggKind::Max => GREATEST,
                };
                Some(Aggregate { op, result: classes.slot(&a.dest)?, tuple })
            }
        };
        Ok(Atom {
            pred: pred.clone(),
            args: args.map_err(|why| format!("in a clause of `{p}`, {why}"))?,
            negated,
            aggregate,
        })
    };
    let mut atoms = Vec::new();
    for item in calls {
        match item {
            Item::Call(pred, mut args, swapped) => {
                if swapped {
                    args.reverse();
                }
                atoms.push(atom(&pred, &args, false, None)?);
            }
            Item::Agg(a, pred, args) => atoms.push(atom(&pred, &args, false, Some(a))?),
        }
    }
    for (pred, args) in negated {
        atoms.push(atom(&pred, &args, true, None)?);
    }
    let head = atom(head, params, false, None)?;
    Ok(Some(Rule { head, body: atoms }))
}

/// `ext(p)` for every GPU-eligible predicate, with the rows of the derived predicates as
/// given: from an evaluation elsewhere, on a device say. Every derived predicate must be
/// there.
pub fn extensions_from(
    prog: &Program,
    mut derived_rows: BTreeMap<Symbol, Vec<Vec<Term>>>,
) -> Result<BTreeMap<Symbol, TableRows>, String> {
    let Taken { tables: mut out, derived, .. } = eligible(prog)?;
    for p in derived {
        let rows = derived_rows.remove(p).ok_or(format!("no extension was computed for `{p}`"))?;
        out.insert(p.clone(), Table::from(rows).into());
    }
    Ok(out)
}

/// `ext(p)` for every GPU-eligible predicate that the rules of an evaluation have: their tables
/// (the predicates computed on the CPU among them) and the derived predicates.
pub fn extensions_of(evaluation: Evaluation) -> Extensions {
    let mut out = evaluation.tables;
    out.extend(evaluation.ext);
    out
}

/// `ext(p)` for every GPU-eligible predicate of the program, each in ascending canonical
/// order. The eligible predicates are closed under reachability (§3.6), so one fixpoint
/// over all of them gives each its own; those with negated calls are not monotone and are
/// evaluated by `relations`, by components, after it.
pub fn extensions(prog: &Program) -> Result<BTreeMap<Symbol, TableRows>, String> {
    let Taken { tables, derived: all, .. } = eligible(prog)?;
    let (derived, negating): (Vec<&Symbol>, Vec<&Symbol>) =
        all.into_iter().partition(|p| !streamlog_check::needs_v012(prog, p));

    let mut full: BTreeMap<Symbol, Rows> = derived.iter().map(|p| ((*p).clone(), Rows::new())).collect();
    let mut delta: BTreeMap<Symbol, Rows> = full.clone();
    let mut first_round = true;
    loop {
        let mut added: BTreeMap<Symbol, Rows> = derived.iter().map(|p| ((*p).clone(), Rows::new())).collect();
        let mut failure = None;
        for p in &derived {
            for clause in prog.clauses.get(*p).into_iter().flatten() {
                let calls = derived_calls(&clause.body, &tables);
                // In the first round every clause is evaluated once, on the tables alone.
                // Later, once for each call to a derived predicate, which reads the delta.
                let variants: Vec<Option<usize>> =
                    if first_round { vec![None] } else { (0..calls).map(Some).collect() };
                for restricted in variants {
                    let facts = Facts { tables: &tables, full: &full, delta: &delta, restricted };
                    let mut found = |env: &Env| match head(p, clause, env) {
                        Ok(row) => {
                            if !full[*p].contains(&row) {
                                added.get_mut(*p).expect("a derived predicate").insert(row);
                            }
                        }
                        Err(why) => failure = Some(why),
                    };
                    solve(&clause.body, &mut Env::default(), &facts, 0, &mut found);
                }
            }
        }
        if let Some(why) = failure {
            return Err(why);
        }
        if added.values().all(Rows::is_empty) {
            break;
        }
        for (p, rows) in &added {
            full.get_mut(p).expect("a derived predicate").extend(rows.iter().cloned());
        }
        delta = added;
        first_round = false;
    }

    let mut out = tables;
    let ascending = |rows: &mut Vec<Vec<Term>>| {
        rows.sort_by(|a, b| canon_cmp(&Term::Tup(a.clone().into()), &Term::Tup(b.clone().into())));
    };
    for (p, rows) in full {
        let mut rows: Vec<Vec<Term>> = rows.into_iter().collect();
        ascending(&mut rows);
        out.insert(p, Table::from(rows).into());
    }
    if !negating.is_empty() {
        let relations = crate::relations::Relations::new(prog, negating.iter().copied());
        for p in negating {
            let mut rows: Vec<Vec<Term>> = relations.ext_at(p, &[])?.iter().cloned().collect();
            ascending(&mut rows);
            out.insert(p.clone(), Table::from(rows).into());
        }
    }
    Ok(out)
}
