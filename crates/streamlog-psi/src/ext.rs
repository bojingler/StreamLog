//! `ext(p)` for GPU-eligible predicates (specification §3.6): the least fixpoint of the
//! immediate-consequence operator `T_p`, obtained by naive iteration from `∅`. A clause may
//! call tests (§1.8): a test atom of a clause instance must be in `⟦b⟧`; it binds nothing.
//!
//! Two evaluators are provided. [`ext`] iterates `T_p` by evaluating clause bodies against
//! the current interpretation, binding variables as it goes. [`ext_literal`] follows the
//! definition to the letter: it enumerates every assignment `γ` of active-domain constants
//! to the variables of a clause. They compute the same sets; the second is exponential in
//! the number of clause variables and exists to check the first.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use streamlog_check::reach;
use streamlog_core::{
    AggKind, Aggregate, Goal, Mode, PredKind, PredSig, Program, PureClause, Query, Subst, Symbol, Term, Ty,
    Var, builtin, canon_cmp, mgu,
};

/// An interpretation `I ⊆ B_p`: for each predicate of `Reach(p)`, a set of constant tuples.
pub type Interp = BTreeMap<Symbol, BTreeSet<Vec<Term>>>;

fn clauses_of(prog: &Program, q: &Symbol) -> Vec<PureClause> {
    prog.pure_clauses(q).unwrap_or_default()
}

/// Whether the test atom `b(ā)` is in `⟦b⟧`. Its arguments must be values: a test is
/// reached with them ground in a well-moded clause (§3.6).
fn test_holds(pred: &Symbol, args: &[Term]) -> Result<bool, String> {
    let Some(b) = builtin(pred.as_str()).filter(|b| b.is_test()) else {
        return Err(format!("`{pred}` is a built-in with an output: the predicate is not GPU-eligible"));
    };
    if let Some(a) = args.iter().find(|a| !a.is_ground()) {
        return Err(format!("the test `{pred}` is reached with the argument `{a}` unbound: not well-moded"));
    }
    Ok(!b.completions(args)?.is_empty())
}

fn solve(goal: &Goal, env: Subst, interp: &Interp, out: &mut Vec<Subst>) -> Result<(), String> {
    match goal {
        Goal::True => out.push(env),
        Goal::Unify(a, b, rest) => {
            if let Some(eta) = mgu(&env.apply(a), &env.apply(b)) {
                solve(rest, compose(&env, &eta), interp, out)?;
            }
        }
        Goal::Exists(_, _, rest) => solve(rest, env, interp, out)?,
        Goal::Call(q, rest) if builtin(q.pred.as_str()).is_some() => {
            let args: Vec<Term> = q.args.iter().map(|a| env.apply(a)).collect();
            if test_holds(&q.pred, &args)? {
                solve(rest, env, interp, out)?;
            }
        }
        Goal::Call(q, rest) => {
            let args = Term::Tup(q.args.iter().map(|a| env.apply(a)).collect());
            for row in interp.get(&q.pred).into_iter().flatten() {
                if let Some(eta) = mgu(&args, &Term::Tup(row.clone().into())) {
                    solve(rest, compose(&env, &eta), interp, out)?;
                }
            }
        }
        Goal::Not(..) | Goal::Agg(..) => return Err(V012.into()),
    }
    Ok(())
}

/// `ext` and `ext_literal` evaluate the fragment of v0.11 by `T_p`; a predicate that needs
/// v0.12 is evaluated by components ([`ext_at`]).
const V012: &str = "a negated call or an aggregate is evaluated by components (`ext_at`), not by `T_p` (specification v0.12)";

/// `env` followed by `eta`, where `eta` binds variables that `env` leaves free.
fn compose(env: &Subst, eta: &Subst) -> Subst {
    let mut out: BTreeMap<Var, Term> = env.0.iter().map(|(x, t)| (x.clone(), eta.apply(t))).collect();
    for (x, t) in &eta.0 {
        out.entry(x.clone()).or_insert_with(|| t.clone());
    }
    Subst(out)
}

/// One application of `T_p` to `interp`, by evaluation of clause bodies.
fn consequences(prog: &Program, preds: &BTreeSet<Symbol>, interp: &Interp) -> Result<Interp, String> {
    let mut next = Interp::new();
    for q in preds {
        let rows = next.entry(q.clone()).or_default();
        for clause in clauses_of(prog, q) {
            let mut envs = Vec::new();
            solve(&clause.body, Subst::new(), interp, &mut envs)?;
            for env in envs {
                let head: Vec<Term> =
                    clause.params.iter().map(|y| env.apply(&Term::Var(y.clone()))).collect();
                if !head.iter().all(Term::is_ground) {
                    return Err(format!("a clause of `{q}` derives a non-ground atom: it is not well-moded"));
                }
                rows.insert(head);
            }
        }
    }
    Ok(next)
}

fn sorted(rows: &BTreeSet<Vec<Term>>) -> Vec<Vec<Term>> {
    let mut v: Vec<Vec<Term>> = rows.iter().cloned().collect();
    v.sort_by(|a, b| canon_cmp(&Term::Tup(a.clone().into()), &Term::Tup(b.clone().into())));
    v
}

fn lfp(
    prog: &Program,
    p: &Symbol,
    step: impl Fn(&BTreeSet<Symbol>, &Interp) -> Result<Interp, String>,
) -> Result<Vec<Vec<Term>>, String> {
    let preds = reach(prog, p);
    let mut interp: Interp = preds.iter().map(|q| (q.clone(), BTreeSet::new())).collect();
    loop {
        // T_p is monotone, so T_p^k(∅) increases until it reaches the least fixpoint.
        let next = step(&preds, &interp)?;
        if next == interp {
            return Ok(sorted(&interp[p]));
        }
        interp = next;
    }
}

/// `ext(p) = { ā | p(ā) ∈ lfp(T_p) }`, in ascending canonical order. `p` must be
/// GPU-eligible.
pub fn ext(prog: &Program, p: &Symbol) -> Result<Vec<Vec<Term>>, String> {
    lfp(prog, p, |preds, interp| consequences(prog, preds, interp))
}

// ---------------------------------------------------------------------------------------
// Stages and derivations (`streamlog explain`)

/// The stage of every atom of `lfp(T_p)`: the least `k` with the atom in `T_p^k(∅)`, so a
/// row of a table has stage 1. The atoms of `Reach(p)`, each predicate's in a map.
pub type Stages = BTreeMap<Symbol, BTreeMap<Vec<Term>, usize>>;

/// The stages of the atoms of `Reach(p)`, by naive iteration of `T_p`. `p` must be
/// GPU-eligible.
pub fn stages(prog: &Program, p: &Symbol) -> Result<Stages, String> {
    match stages_within(prog, p, u64::MAX, &mut || false)? {
        Staged::Done(stages) => Ok(stages),
        Staged::Budget | Staged::Stopped => unreachable!("no budget and no stop"),
    }
}

/// How a bounded iteration ended.
pub enum Staged {
    Done(Stages),
    /// The budget was spent before the fixpoint was reached.
    Budget,
    /// `stop` said so, between two iterations.
    Stopped,
}

/// As [`stages`], within a budget of work: each iteration of `T_p` costs the atoms it
/// derives, all of them, since the naive iteration derives the old atoms again; so the same
/// program and budget end the same way on every run. `stop` is asked between iterations.
pub fn stages_within(
    prog: &Program,
    p: &Symbol,
    budget: u64,
    stop: &mut dyn FnMut() -> bool,
) -> Result<Staged, String> {
    if streamlog_check::needs_v012(prog, p) {
        return stages_by_components(prog, p, budget, stop);
    }
    let preds = reach(prog, p);
    let mut interp: Interp = preds.iter().map(|q| (q.clone(), BTreeSet::new())).collect();
    let mut stages: Stages = preds.iter().map(|q| (q.clone(), BTreeMap::new())).collect();
    let mut spent: u64 = 0;
    for k in 1.. {
        if stop() {
            return Ok(Staged::Stopped);
        }
        let next = consequences(prog, &preds, &interp)?;
        spent = spent.saturating_add(next.values().map(|rows| rows.len() as u64).sum());
        if spent > budget {
            return Ok(Staged::Budget);
        }
        if next == interp {
            break;
        }
        for (q, rows) in &next {
            let staged = stages.entry(q.clone()).or_default();
            for row in rows {
                staged.entry(row.clone()).or_insert(k);
            }
        }
        interp = next;
    }
    Ok(Staged::Done(stages))
}

/// A premise of a step of a derivation: an atom of a predicate, derived in turn, or a test
/// of a built-in, which holds; and with specification v0.12, a negated call, whose atom has
/// no row, and an aggregate.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Premise {
    Atom(Symbol, Vec<Term>),
    /// A built-in under the clause instance, outputs included: it holds.
    Test(Symbol, Vec<Term>),
    /// The atom of a negated call: it is not in the extension of its predicate.
    Absent(Symbol, Vec<Term>),
    Aggregate(Aggregated),
}

/// An aggregate `(t = agg{z̄ | q(ū)})` under a clause instance: `args` is `ū` with the
/// tuple variables `z̄` free, `value` what the aggregate gives, and `members` the rows of
/// `q` its tuples come from, each an atom derived in turn (for `member`, none).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Aggregated {
    pub kind: AggKind,
    pub tuple: Vec<Var>,
    pub atom: Symbol,
    pub args: Vec<Term>,
    pub value: Term,
    pub members: Vec<Vec<Term>>,
}

/// How an atom is derived: the clause (its index among the predicate's clauses, for a table
/// the index of the row among its rows), and the premises of that clause instance in the
/// order of the body.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Step {
    pub clause: usize,
    pub stage: usize,
    pub premises: Vec<Premise>,
}

/// Solves `goal` with the atoms of a stage below `below` only.
fn solve_below(
    goal: &Goal,
    env: Subst,
    stages: &Stages,
    below: usize,
    out: &mut Vec<Subst>,
) -> Result<(), String> {
    match goal {
        Goal::True => out.push(env),
        Goal::Unify(a, b, rest) => {
            if let Some(eta) = mgu(&env.apply(a), &env.apply(b)) {
                solve_below(rest, compose(&env, &eta), stages, below, out)?;
            }
        }
        Goal::Exists(_, _, rest) => solve_below(rest, env, stages, below, out)?,
        Goal::Call(q, rest) if builtin(q.pred.as_str()).is_some() => {
            for eta in builtin_answers(q, &env)? {
                solve_below(rest, compose(&env, &eta), stages, below, out)?;
            }
        }
        Goal::Call(q, rest) => {
            let args = Term::Tup(q.args.iter().map(|a| env.apply(a)).collect());
            for (row, _) in stages.get(&q.pred).into_iter().flatten().filter(|(_, k)| **k < below) {
                if let Some(eta) = mgu(&args, &Term::Tup(row.clone().into())) {
                    solve_below(rest, compose(&env, &eta), stages, below, out)?;
                }
            }
        }
        // A negated call and an aggregate read predicates of components below, which are
        // complete and of lower stages (`stages_by_components`): every row counts.
        Goal::Not(q, rest) => {
            if absent(q, &env, stages)? {
                solve_below(rest, env, stages, below, out)?;
            }
        }
        Goal::Agg(a, rest) => {
            if let Some(found) = aggregated(a, &env, stages)? {
                if let Some(eta) = mgu(&env.apply(&a.dest), &found.value) {
                    solve_below(rest, compose(&env, &eta), stages, below, out)?;
                }
            }
        }
    }
    Ok(())
}

/// The answers of a built-in under `env`, whose inputs are values there: a substitution of
/// its outputs per completion (one, empty, for a test that holds).
fn builtin_answers(q: &Query, env: &Subst) -> Result<Vec<Subst>, String> {
    let b = builtin(q.pred.as_str()).ok_or_else(|| format!("`{}` is not a built-in", q.pred))?;
    let (mut ins, mut outs) = (Vec::new(), Vec::new());
    for ((m, _), a) in b.params.iter().zip(&q.args) {
        match m {
            Mode::In => ins.push(env.apply(a)),
            Mode::Out => outs.push(env.apply(a)),
        }
    }
    if let Some(a) = ins.iter().find(|a| !a.is_ground()) {
        return Err(format!("`{}` is reached with the input `{a}` unbound: not well-moded", q.pred));
    }
    Ok(b.completions(&ins)?
        .into_iter()
        .filter_map(|w| mgu(&Term::Tup(outs.clone().into()), &Term::Tup(w.into())))
        .collect())
}

/// Whether the atom of a negated call, ground under `env`, has no row (or, for a built-in,
/// does not hold).
fn absent(q: &Query, env: &Subst, stages: &Stages) -> Result<bool, String> {
    let args: Vec<Term> = q.args.iter().map(|a| env.apply(a)).collect();
    if let Some(a) = args.iter().find(|a| !a.is_ground()) {
        return Err(format!("the negated call of `{}` is reached with `{a}` unbound", q.pred));
    }
    if builtin(q.pred.as_str()).is_some() {
        return Ok(builtin_answers(q, env)?.is_empty());
    }
    Ok(!stages.get(&q.pred).is_some_and(|rows| rows.contains_key(&args)))
}

/// The aggregate under `env`: its tuples are those of the rows of its atom's predicate (or
/// the answers of `member`) that agree with `env` outside the tuple variables. `None` where
/// the aggregate has no value (`min` and `max` of no tuple).
fn aggregated(
    a: &streamlog_core::Aggregate,
    env: &Subst,
    stages: &Stages,
) -> Result<Option<Aggregated>, String> {
    // The tuple variables are bound in the atom only: free there, whatever `env` says.
    let inner = Subst(
        env.0
            .iter()
            .filter(|(x, _)| !a.tuple.iter().any(|(z, _)| z == *x))
            .map(|(x, t)| (x.clone(), t.clone()))
            .collect(),
    );
    let args: Vec<Term> = a.atom.args.iter().map(|u| inner.apply(u)).collect();
    let mut answers: Vec<(Subst, Option<Vec<Term>>)> = Vec::new();
    if builtin(a.atom.pred.as_str()).is_some() {
        answers.extend(builtin_answers(&a.atom, &inner)?.into_iter().map(|eta| (eta, None)));
    } else {
        for row in stages.get(&a.atom.pred).into_iter().flatten().map(|(row, _)| row) {
            if let Some(eta) = mgu(&Term::Tup(args.clone().into()), &Term::Tup(row.clone().into())) {
                answers.push((eta, Some(row.clone())));
            }
        }
    }
    let mut tuples: Vec<Vec<Term>> = Vec::new();
    let mut members = Vec::new();
    for (eta, row) in answers {
        let tuple: Vec<Term> = a.tuple.iter().map(|(z, _)| eta.apply(&Term::Var(z.clone()))).collect();
        if !tuple.iter().all(Term::is_ground) {
            return Err(format!(
                "an answer of `{}` leaves a tuple variable without a value (spec/ERRATA.md, E2)",
                a.atom.pred
            ));
        }
        if !tuples.contains(&tuple) {
            tuples.push(tuple);
        }
        members.extend(row);
    }
    let Some(value) = crate::search::aggregate(a.kind, a.tuple.first().map(|(_, t)| t), &tuples)? else {
        return Ok(None);
    };
    members.sort_by(|x, y| canon_cmp(&Term::Tup(x.clone().into()), &Term::Tup(y.clone().into())));
    Ok(Some(Aggregated {
        kind: a.kind,
        tuple: a.tuple.iter().map(|(z, _)| z.clone()).collect(),
        atom: a.atom.pred.clone(),
        args,
        value,
        members,
    }))
}

/// The premises of a clause body under `env`, in the order of the body.
fn premises(goal: &Goal, env: &Subst, stages: &Stages, out: &mut Vec<Premise>) -> Result<(), String> {
    let mut at = goal;
    loop {
        match at {
            Goal::True => return Ok(()),
            Goal::Unify(_, _, rest) | Goal::Exists(_, _, rest) => at = rest,
            Goal::Not(q, rest) => {
                out.push(Premise::Absent(q.pred.clone(), q.args.iter().map(|a| env.apply(a)).collect()));
                at = rest;
            }
            Goal::Agg(a, rest) => {
                let found = aggregated(a, env, stages)?.ok_or_else(|| {
                    format!("an aggregate of `{}` has no value: an internal error", a.atom.pred)
                })?;
                out.push(Premise::Aggregate(found));
                at = rest;
            }
            Goal::Call(q, rest) => {
                let args: Vec<Term> = q.args.iter().map(|a| env.apply(a)).collect();
                out.push(if builtin(q.pred.as_str()).is_some() {
                    Premise::Test(q.pred.clone(), args)
                } else {
                    Premise::Atom(q.pred.clone(), args)
                });
                at = rest;
            }
        }
    }
}

/// One step for the atom `q(row)` of stage `k`: the first clause with an instance whose
/// premises all have a stage below `k`, and of its instances the one whose premises are
/// least in `≺`, compared as a sequence. Such a step exists for every atom of the fixpoint.
fn step(prog: &Program, stages: &Stages, q: &Symbol, row: &[Term], k: usize) -> Result<Step, String> {
    let head_row = Term::Tup(row.to_vec().into());
    for (i, clause) in clauses_of(prog, q).iter().enumerate() {
        let head = Term::Tup(clause.params.iter().map(|y| Term::Var(y.clone())).collect());
        let Some(env) = mgu(&head, &head_row) else { continue };
        let mut envs = Vec::new();
        solve_below(&clause.body, env, stages, k, &mut envs)?;
        let mut candidates = Vec::with_capacity(envs.len());
        for env in &envs {
            let mut ps = Vec::new();
            premises(&clause.body, env, stages, &mut ps)?;
            candidates.push(ps);
        }
        let least = candidates.into_iter().min_by(|a, b| {
            let tup = |ps: &[Premise]| {
                Term::Tup(
                    ps.iter()
                        .map(|p| match p {
                            Premise::Atom(_, args) | Premise::Test(_, args) | Premise::Absent(_, args) => {
                                Term::Tup(args.clone().into())
                            }
                            Premise::Aggregate(found) => found.value.clone(),
                        })
                        .collect(),
                )
            };
            canon_cmp(&tup(a), &tup(b))
        });
        if let Some(premises) = least {
            return Ok(Step { clause: i, stage: k, premises });
        }
    }
    Err(format!("no clause of `{q}` derives a row of stage {k}: an internal error"))
}

/// The derivation of each atom needed to derive `q(row)`, which must be in `lfp(T_q)`: one
/// step per atom, the same on every run and device (`streamlog explain`). Atoms are visited
/// from a work list, so a derivation thousands of stages deep needs no deep stack.
pub fn derivations(
    prog: &Program,
    stages: &Stages,
    q: &Symbol,
    row: &[Term],
) -> Result<BTreeMap<(Symbol, Vec<Term>), Step>, String> {
    let mut out = BTreeMap::new();
    let mut work = vec![(q.clone(), row.to_vec())];
    while let Some((q, row)) = work.pop() {
        if out.contains_key(&(q.clone(), row.clone())) {
            continue;
        }
        let Some(&k) = stages.get(&q).and_then(|s| s.get(&row)) else {
            return Err(format!("`{q}` has no such row: it is not in ext({q})"));
        };
        let step = step(prog, stages, &q, &row, k)?;
        for p in &step.premises {
            match p {
                Premise::Atom(r, args) => work.push((r.clone(), args.clone())),
                Premise::Aggregate(found) => {
                    work.extend(found.members.iter().map(|row| (found.atom.clone(), row.clone())));
                }
                Premise::Test(..) | Premise::Absent(..) => {}
            }
        }
        out.insert((q, row), step);
    }
    Ok(out)
}

// ---------------------------------------------------------------------------------------
// The definition, literally

/// Whether a term is a constant: a literal or a nullary constructor.
fn is_constant(t: &Term) -> bool {
    matches!(t, Term::Int(_) | Term::Rat(_) | Term::Str(_))
        || matches!(t, Term::Ctor(_, args) if args.is_empty())
}

/// Whether the constant `c` has the type `τ`. A constant belongs to every type it has: an
/// integer literal is an `int` and a `rat`, and a constant of a declaration with parameters
/// has every instance of it (§1.2, §3.6).
fn constant_has_type(prog: &Program, c: &Term, ty: &Ty) -> bool {
    match (c, ty) {
        (Term::Int(_), Ty::Int | Ty::Rat) | (Term::Rat(_), Ty::Rat) | (Term::Str(_), Ty::Str) => true,
        (Term::Ctor(k, args), Ty::Data(d, _)) if args.is_empty() => {
            prog.ctor(&k.name).is_some_and(|(decl, _, _)| &decl.name == d)
        }
        _ => false,
    }
}

fn goal_constants(g: &Goal, consts: &mut BTreeSet<Term>) {
    let mut note = |t: &Term| {
        if is_constant(t) {
            consts.insert(t.clone());
        }
    };
    match g {
        Goal::True => {}
        Goal::Unify(a, b, rest) => {
            note(a);
            note(b);
            goal_constants(rest, consts);
        }
        Goal::Call(q, rest) | Goal::Not(q, rest) => {
            q.args.iter().for_each(&mut note);
            goal_constants(rest, consts);
        }
        Goal::Agg(a, rest) => {
            note(&a.dest);
            a.atom.args.iter().for_each(&mut note);
            goal_constants(rest, consts);
        }
        Goal::Exists(_, _, rest) => goal_constants(rest, consts),
    }
}

/// The constants that occur in `Cls_p`, in clause bodies or in rows of reachable tables.
fn constants(prog: &Program, p: &Symbol) -> BTreeSet<Term> {
    let mut consts = BTreeSet::new();
    for q in reach(prog, p) {
        if prog.preds.get(&q).map(|s| s.kind) == Some(PredKind::Table) {
            for row in prog.tables.get(&q).into_iter().flat_map(|rows| rows.iter()) {
                consts.extend(row.iter().filter(|c| is_constant(c)).cloned());
            }
        }
        for clause in prog.clauses.get(&q).into_iter().flatten() {
            goal_constants(&clause.body, &mut consts);
        }
    }
    consts
}

/// The typed active domain `adom_τ(p)` for the given types: the constants of type `τ` that
/// occur in `Cls_p`, in clause bodies or in rows of reachable tables.
pub fn active_domain<'t>(
    prog: &Program,
    p: &Symbol,
    tys: impl IntoIterator<Item = &'t Ty>,
) -> BTreeMap<Ty, BTreeSet<Term>> {
    let consts = constants(prog, p);
    tys.into_iter()
        .map(|ty| (ty.clone(), consts.iter().filter(|c| constant_has_type(prog, c, ty)).cloned().collect()))
        .collect()
}

fn clause_vars(prog: &Program, q: &Symbol, clause: &PureClause) -> Vec<(Var, Ty)> {
    let mut vars: Vec<(Var, Ty)> = Vec::new();
    if let Some(sig) = prog.preds.get(q) {
        debug_assert!(sig.params.iter().all(|(m, _)| *m == Mode::Out));
        vars.extend(clause.params.iter().cloned().zip(sig.params.iter().map(|(_, t)| t.clone())));
    }
    fn locals(g: &Goal, out: &mut Vec<(Var, Ty)>) {
        match g {
            Goal::True => {}
            // The tuple of an aggregate binds its variables in the atom only.
            Goal::Unify(_, _, rest) | Goal::Call(_, rest) | Goal::Not(_, rest) | Goal::Agg(_, rest) => {
                locals(rest, out)
            }
            Goal::Exists(x, ty, rest) => {
                out.push((x.clone(), ty.clone()));
                locals(rest, out);
            }
        }
    }
    locals(&clause.body, &mut vars);
    vars
}

fn holds(goal: &Goal, gamma: &Subst, interp: &Interp) -> Result<bool, String> {
    Ok(match goal {
        Goal::True => true,
        Goal::Unify(a, b, rest) => gamma.apply(a) == gamma.apply(b) && holds(rest, gamma, interp)?,
        Goal::Exists(_, _, rest) => holds(rest, gamma, interp)?,
        Goal::Call(q, rest) => {
            let atom: Vec<Term> = q.args.iter().map(|a| gamma.apply(a)).collect();
            // A test atom must be in `⟦b⟧`; a call atom of `Reach(p)` in `I`.
            let atom_holds = if builtin(q.pred.as_str()).is_some() {
                test_holds(&q.pred, &atom)?
            } else {
                interp.get(&q.pred).is_some_and(|rows| rows.contains(&atom))
            };
            atom_holds && holds(rest, gamma, interp)?
        }
        Goal::Not(..) | Goal::Agg(..) => return Err(V012.into()),
    })
}

/// `ext(p)` by the definition of `T_p` itself: every assignment `γ` of active-domain
/// constants to all the variables of a clause is tried. Induced table clauses are the
/// rows. `limit` bounds the number of assignments tried per clause and per round.
pub fn ext_literal(prog: &Program, p: &Symbol, limit: usize) -> Result<Vec<Vec<Term>>, String> {
    let mut tys: Vec<Ty> = Vec::new();
    for q in reach(prog, p) {
        for clause in prog.clauses.get(&q).into_iter().flatten() {
            tys.extend(clause_vars(prog, &q, clause).into_iter().map(|(_, t)| t));
        }
    }
    let adom = active_domain(prog, p, &tys);
    let empty = BTreeSet::new();
    lfp(prog, p, |preds, interp| {
        let mut next = Interp::new();
        for q in preds {
            let rows = next.entry(q.clone()).or_default();
            if prog.preds.get(q).map(|s| s.kind) == Some(PredKind::Table) {
                rows.extend(prog.tables.get(q).into_iter().flat_map(|rows| rows.iter()).map(Cow::into_owned));
                continue;
            }
            for clause in prog.clauses.get(q).into_iter().flatten() {
                let vars = clause_vars(prog, q, clause);
                let domains: Vec<Vec<&Term>> =
                    vars.iter().map(|(_, ty)| adom.get(ty).unwrap_or(&empty).iter().collect()).collect();
                let total = domains.iter().try_fold(1usize, |n, d| n.checked_mul(d.len()));
                match total {
                    Some(n) if n <= limit => {}
                    _ => return Err(format!("the literal evaluation of `{q}` exceeds {limit} assignments")),
                }
                let mut choice = vec![0usize; vars.len()];
                'assignments: loop {
                    if domains.iter().any(Vec::is_empty) {
                        break;
                    }
                    let gamma = Subst(
                        vars.iter()
                            .zip(&choice)
                            .zip(&domains)
                            .map(|(((x, _), i), d)| (x.clone(), d[*i].clone()))
                            .collect(),
                    );
                    if holds(&clause.body, &gamma, interp)? {
                        rows.insert(
                            clause.params.iter().map(|y| gamma.apply(&Term::Var(y.clone()))).collect(),
                        );
                    }
                    for k in (0..choice.len()).rev() {
                        choice[k] += 1;
                        if choice[k] < domains[k].len() {
                            continue 'assignments;
                        }
                        choice[k] = 0;
                    }
                    break;
                }
            }
        }
        Ok(next)
    })
}

// ---------------------------------------------------------------------------------------
// Specification v0.12: relation instances, components and their extensions (§3.6)

/// A relation instance `q[W̄]`: a table or flat predicate with the set values `W̄` at its
/// relation positions, in order (none for a predicate without them).
pub type Instance = (Symbol, Vec<Term>);

/// `Rel(q[W̄])` of the instances computed so far: tuples at the output positions.
type Rels = BTreeMap<Instance, BTreeSet<Vec<Term>>>;

/// The relation positions of `q` (§3.6). In a GPU-eligible predicate every `+` position is
/// one, so they are its `+` positions; a table has none.
pub fn relation_positions(prog: &Program, q: &Symbol) -> Vec<usize> {
    prog.preds
        .get(q)
        .map(|sig| {
            sig.params.iter().enumerate().filter(|(_, (m, _))| *m == Mode::In).map(|(i, _)| i).collect()
        })
        .unwrap_or_default()
}

/// The instance an atom of `q` names under `env`: its relation arguments, which are
/// relation parameters of the clause and so values under `env`.
fn instance_of(prog: &Program, q: &streamlog_core::Query, env: &Subst) -> Result<Instance, String> {
    let ws: Vec<Term> = relation_positions(prog, &q.pred).iter().map(|&i| env.apply(&q.args[i])).collect();
    if let Some(w) = ws.iter().find(|w| !w.is_ground()) {
        return Err(format!("the relation argument `{w}` of a call of `{}` is not a value", q.pred));
    }
    Ok((q.pred.clone(), ws))
}

/// The atoms of a body that name relation instances: calls, negated calls and the atoms of
/// aggregates, of tables and declared predicates.
fn instance_atoms(g: &Goal) -> Vec<&streamlog_core::Query> {
    let mut out = Vec::new();
    let mut g = g;
    loop {
        let (q, rest) = match g {
            Goal::True => return out,
            Goal::Unify(_, _, rest) | Goal::Exists(_, _, rest) => {
                g = rest;
                continue;
            }
            Goal::Call(q, rest) | Goal::Not(q, rest) => (q, rest),
            Goal::Agg(a, rest) => (&a.atom, rest),
        };
        if builtin(q.pred.as_str()).is_none() {
            out.push(q);
        }
        g = rest;
    }
}

/// The environment of a clause of `q[W̄]`: its relation parameters bound to `W̄`.
fn clause_env(prog: &Program, clause: &PureClause, inst: &Instance) -> Subst {
    let positions = relation_positions(prog, &inst.0);
    Subst(positions.iter().zip(&inst.1).map(|(&i, w)| (clause.params[i].clone(), w.clone())).collect())
}

/// The output positions of `q`: all others than its relation positions.
fn outputs(prog: &Program, q: &Symbol, arity: usize) -> Vec<usize> {
    let rel = relation_positions(prog, q);
    (0..arity).filter(|i| !rel.contains(i)).collect()
}

/// Where the atoms of a clause body are read: the instances of the component being
/// computed in `inner`, all others in `below`, which are complete.
struct Reading<'a> {
    prog: &'a Program,
    component: &'a BTreeSet<Instance>,
    inner: &'a Rels,
    below: &'a Rels,
}

impl Reading<'_> {
    fn rows(&self, inst: &Instance, negative: bool) -> Result<&BTreeSet<Vec<Term>>, String> {
        if self.component.contains(inst) {
            if negative {
                return Err(format!(
                    "`{}` is used negatively within its own component: the program is not stratified",
                    inst.0
                ));
            }
            return self.inner.get(inst).ok_or_else(|| format!("no relation for `{}`", inst.0));
        }
        self.below.get(inst).ok_or_else(|| format!("`{}` is used before its component is computed", inst.0))
    }

    /// Whether the atom `q(ū)`, ground under `env`, holds: in `⟦b⟧` for a built-in, in
    /// `Rel` of its instance otherwise. A negated call and an aggregate read the latter
    /// below the component only.
    fn holds(&self, q: &streamlog_core::Query, env: &Subst) -> Result<bool, String> {
        let args: Vec<Term> = q.args.iter().map(|a| env.apply(a)).collect();
        if let Some(a) = args.iter().find(|a| !a.is_ground()) {
            return Err(format!("the negated call of `{}` is reached with `{a}` unbound", q.pred));
        }
        if let Some(b) = builtin(q.pred.as_str()) {
            let (ins, outs): (Vec<_>, Vec<_>) =
                b.params.iter().zip(args).partition(|((m, _), _)| *m == Mode::In);
            let ins: Vec<Term> = ins.into_iter().map(|(_, a)| a).collect();
            let outs: Vec<Term> = outs.into_iter().map(|(_, a)| a).collect();
            return Ok(b.completions(&ins)?.contains(&outs));
        }
        let inst = instance_of(self.prog, q, env)?;
        let out: Vec<Term> =
            outputs(self.prog, &q.pred, args.len()).into_iter().map(|i| args[i].clone()).collect();
        Ok(self.rows(&inst, true)?.contains(&out))
    }

    /// The solutions of a clause body: every extension of `env` under which each goal holds
    /// (§3.6, the conditions of `T_C`), found from left to right.
    fn solve(&self, goal: &Goal, env: Subst, out: &mut Vec<Subst>) -> Result<(), String> {
        match goal {
            Goal::True => out.push(env),
            Goal::Unify(a, b, rest) => {
                if let Some(eta) = mgu(&env.apply(a), &env.apply(b)) {
                    self.solve(rest, compose(&env, &eta), out)?;
                }
            }
            Goal::Exists(_, _, rest) => self.solve(rest, env, out)?,
            Goal::Call(q, rest) => {
                let args: Vec<Term> = q.args.iter().map(|a| env.apply(a)).collect();
                if let Some(b) = builtin(q.pred.as_str()) {
                    // A test, a computing built-in, or `member` on a relation parameter.
                    let mut ins = Vec::new();
                    let mut outs = Vec::new();
                    for ((m, _), a) in b.params.iter().zip(&args) {
                        match m {
                            Mode::In => ins.push(a.clone()),
                            Mode::Out => outs.push(a.clone()),
                        }
                    }
                    if let Some(a) = ins.iter().find(|a| !a.is_ground()) {
                        return Err(format!(
                            "`{}` is reached with the input `{a}` unbound: not well-moded",
                            q.pred
                        ));
                    }
                    for w in b.completions(&ins)? {
                        if let Some(eta) = mgu(&Term::Tup(outs.clone().into()), &Term::Tup(w.into())) {
                            self.solve(rest, compose(&env, &eta), out)?;
                        }
                    }
                } else {
                    let inst = instance_of(self.prog, q, &env)?;
                    let at: Vec<Term> = outputs(self.prog, &q.pred, args.len())
                        .into_iter()
                        .map(|i| args[i].clone())
                        .collect();
                    for row in self.rows(&inst, false)? {
                        if let Some(eta) = mgu(&Term::Tup(at.clone().into()), &Term::Tup(row.clone().into()))
                        {
                            self.solve(rest, compose(&env, &eta), out)?;
                        }
                    }
                }
            }
            Goal::Not(q, rest) => {
                if !self.holds(q, &env)? {
                    self.solve(rest, env, out)?;
                }
            }
            Goal::Agg(a, rest) => {
                // S = { z̄γ' | γ' agrees with γ outside z̄, and the atom holds }, read below
                // the component (or in a relation argument, for `member`).
                if let Some(inst) = (builtin(a.atom.pred.as_str()).is_none())
                    .then(|| instance_of(self.prog, &a.atom, &env))
                    .transpose()?
                {
                    if self.component.contains(&inst) {
                        return Err(format!(
                            "`{}` is aggregated over within its own component: the program is not stratified",
                            inst.0
                        ));
                    }
                }
                let mut answers = Vec::new();
                self.solve(&Goal::Call(a.atom.clone(), Box::new(Goal::True)), env.clone(), &mut answers)?;
                let mut tuples: Vec<Vec<Term>> = Vec::new();
                for gamma in answers {
                    let tuple: Vec<Term> =
                        a.tuple.iter().map(|(z, _)| gamma.apply(&Term::Var(z.clone()))).collect();
                    if !tuple.iter().all(Term::is_ground) {
                        return Err(format!(
                            "an answer of `{}` leaves a tuple variable without a value (spec/ERRATA.md, E2)",
                            a.atom.pred
                        ));
                    }
                    if !tuples.contains(&tuple) {
                        tuples.push(tuple);
                    }
                }
                if let Some(v) = crate::search::aggregate(a.kind, a.tuple.first().map(|(_, t)| t), &tuples)? {
                    if let Some(eta) = mgu(&env.apply(&a.dest), &v) {
                        self.solve(rest, compose(&env, &eta), out)?;
                    }
                }
            }
        }
        Ok(())
    }
}

/// `Inst(p[V̄])` and the *uses* between its instances.
fn instances(prog: &Program, root: &Instance) -> Result<BTreeMap<Instance, BTreeSet<Instance>>, String> {
    let mut uses: BTreeMap<Instance, BTreeSet<Instance>> = BTreeMap::new();
    let mut todo = vec![root.clone()];
    while let Some(inst) = todo.pop() {
        if uses.contains_key(&inst) {
            continue;
        }
        let mut used = BTreeSet::new();
        for clause in clauses_of(prog, &inst.0) {
            let env = clause_env(prog, &clause, &inst);
            for q in instance_atoms(&clause.body) {
                used.insert(instance_of(prog, q, &env)?);
            }
        }
        todo.extend(used.iter().cloned());
        uses.insert(inst, used);
    }
    Ok(uses)
}

/// The components of `Inst(p[V̄])` in an order in which each comes after those it uses.
fn components(uses: &BTreeMap<Instance, BTreeSet<Instance>>) -> Vec<BTreeSet<Instance>> {
    let reach = |from: &Instance| -> BTreeSet<Instance> {
        let mut seen = BTreeSet::new();
        let mut todo: Vec<Instance> = uses[from].iter().cloned().collect();
        while let Some(i) = todo.pop() {
            if seen.insert(i.clone()) {
                todo.extend(uses[&i].iter().cloned());
            }
        }
        seen
    };
    let reaches: BTreeMap<&Instance, BTreeSet<Instance>> = uses.keys().map(|i| (i, reach(i))).collect();
    let mut comps: Vec<BTreeSet<Instance>> = Vec::new();
    for i in uses.keys() {
        if comps.iter().any(|c| c.contains(i)) {
            continue;
        }
        let mut c: BTreeSet<Instance> =
            reaches[i].iter().filter(|j| reaches[*j].contains(i)).cloned().collect();
        c.insert(i.clone());
        comps.push(c);
    }
    // Each after those it uses: a component is ready when every instance its members use
    // outside it belongs to a component already placed.
    let mut ordered: Vec<BTreeSet<Instance>> = Vec::new();
    let mut placed: BTreeSet<Instance> = BTreeSet::new();
    while ordered.len() < comps.len() {
        let next = comps
            .iter()
            .find(|c| {
                !ordered.contains(c)
                    && c.iter().all(|i| uses[i].iter().all(|j| c.contains(j) || placed.contains(j)))
            })
            .expect("the components of a finite graph can be ordered")
            .clone();
        placed.extend(next.iter().cloned());
        ordered.push(next);
    }
    ordered
}

/// A program in which the relation instances of a predicate are predicates of their own.
pub struct Specialized {
    pub prog: Program,
    /// The predicate that stands for `p[V̄]`.
    pub root: Symbol,
    /// The instance that each of the new predicates stands for. An instance without relation
    /// arguments keeps its predicate.
    pub instances: BTreeMap<Symbol, Instance>,
}

/// `p[V̄]` and every relation instance it reaches (§3.6) as predicates without relation
/// positions, whose clauses have the values in the place of the relation parameters: `ext` of the
/// new predicate is `ext(p)(V̄)`, and its atoms have derivations as those of any other
/// (`streamlog explain`).
pub fn specialized(prog: &Program, p: &Symbol, vs: &[Term]) -> Result<Specialized, String> {
    let root: Instance = (p.clone(), vs.to_vec());
    let uses = instances(prog, &root)?;
    let names: BTreeMap<&Instance, Symbol> = uses
        .keys()
        .enumerate()
        .map(|(i, inst)| {
            let name =
                if inst.1.is_empty() { inst.0.clone() } else { Symbol::new(&format!("{}#{i}", inst.0)) };
            (inst, name)
        })
        .collect();
    let mut out = prog.clone();
    for (inst, name) in names.iter().filter(|(inst, _)| !inst.1.is_empty()) {
        let sig = prog.preds.get(&inst.0).ok_or_else(|| format!("`{}` is not declared", inst.0))?;
        let kept = outputs(prog, &inst.0, sig.params.len());
        let params = kept.iter().map(|&i| sig.params[i].clone()).collect();
        let mut clauses = Vec::new();
        for clause in clauses_of(prog, &inst.0) {
            let env = clause_env(prog, &clause, inst);
            clauses.push(PureClause {
                params: kept.iter().map(|&i| clause.params[i].clone()).collect(),
                body: at_instance(prog, &clause.body, &env, &names)?,
            });
        }
        out.preds.insert(name.clone(), PredSig { kind: PredKind::Pred, params });
        out.clauses.insert(name.clone(), clauses);
    }
    let instances = names.iter().map(|(inst, name)| (name.clone(), (*inst).clone()));
    let instances = instances.filter(|(_, inst)| !inst.1.is_empty()).collect();
    Ok(Specialized { root: names[&root].clone(), prog: out, instances })
}

/// A clause body with the relation parameters replaced by their values and each atom that names a
/// relation instance by one of its predicate in `names`.
fn at_instance(
    prog: &Program,
    goal: &Goal,
    env: &Subst,
    names: &BTreeMap<&Instance, Symbol>,
) -> Result<Goal, String> {
    let atom = |q: &Query| -> Result<Query, String> {
        let args: Vec<Term> = q.args.iter().map(|a| env.apply(a)).collect();
        if builtin(q.pred.as_str()).is_some() {
            return Ok(Query { pred: q.pred.clone(), args });
        }
        let inst = instance_of(prog, q, env)?;
        let kept = outputs(prog, &q.pred, args.len());
        Ok(Query { pred: names[&inst].clone(), args: kept.into_iter().map(|i| args[i].clone()).collect() })
    };
    let rest = |g: &Goal| at_instance(prog, g, env, names).map(Box::new);
    Ok(match goal {
        Goal::True => Goal::True,
        Goal::Unify(a, b, g) => Goal::Unify(env.apply(a), env.apply(b), rest(g)?),
        Goal::Exists(x, ty, g) => Goal::Exists(x.clone(), ty.clone(), rest(g)?),
        Goal::Call(q, g) => Goal::Call(atom(q)?, rest(g)?),
        Goal::Not(q, g) => Goal::Not(atom(q)?, rest(g)?),
        Goal::Agg(a, g) => {
            let found = Aggregate { dest: env.apply(&a.dest), atom: atom(&a.atom)?, ..(**a).clone() };
            Goal::Agg(Box::new(found), rest(g)?)
        }
    })
}

/// `ext(p)(V̄) = Rel(p[V̄])` (§3.6), in ascending canonical order: the components of
/// `Inst(p[V̄])` are computed one after the other, each by naive iteration of `T_C` from
/// `∅` with the components it uses complete. `p` must be GPU-eligible and `vs` the set
/// values at its relation positions.
pub fn ext_at(prog: &Program, p: &Symbol, vs: &[Term]) -> Result<Vec<Vec<Term>>, String> {
    let root: Instance = (p.clone(), vs.to_vec());
    let uses = instances(prog, &root)?;
    let mut below = Rels::new();
    for component in components(&uses) {
        let mut inner: Rels = component.iter().map(|i| (i.clone(), BTreeSet::new())).collect();
        loop {
            // T_C is monotone in the relations of C: iterate until nothing changes.
            let next = component_step(prog, &component, &inner, &below)?;
            if next == inner {
                break;
            }
            inner = next;
        }
        below.extend(inner);
    }
    Ok(sorted(&below.remove(&root).unwrap_or_default()))
}

/// One application of `T_C` to the relations `inner` of the component, with the
/// components below complete in `below`.
fn component_step(
    prog: &Program,
    component: &BTreeSet<Instance>,
    inner: &Rels,
    below: &Rels,
) -> Result<Rels, String> {
    let reading = Reading { prog, component, inner, below };
    let mut next: Rels = component.iter().map(|i| (i.clone(), BTreeSet::new())).collect();
    for inst in component {
        for clause in clauses_of(prog, &inst.0) {
            let mut envs = Vec::new();
            reading.solve(&clause.body, clause_env(prog, &clause, inst), &mut envs)?;
            let outs = outputs(prog, &inst.0, clause.params.len());
            for env in envs {
                let row: Vec<Term> =
                    outs.iter().map(|&i| env.apply(&Term::Var(clause.params[i].clone()))).collect();
                if !row.iter().all(Term::is_ground) {
                    return Err(format!(
                        "a clause of `{}` derives a non-ground atom: it is not well-moded",
                        inst.0
                    ));
                }
                next.get_mut(inst).expect("an instance of the component").insert(row);
            }
        }
    }
    Ok(next)
}

/// [`stages_within`] for a predicate that only v0.12 makes eligible (`streamlog explain`):
/// the components of its instances in an order of use, each by naive iteration with the
/// components below complete, its stages counted on from where the components before it
/// ended. A positive premise then always has a lower stage than its conclusion, and a
/// negated call or an aggregate reads complete components of lower stages, so a step of a
/// derivation exists for every atom ([`step`]). The root, the query's predicate, has no
/// relation positions, and a relation argument is a relation parameter of its clause, so
/// no instance it reaches has relation arguments: an atom is a predicate and a row of all
/// its arguments, as before v0.12. A query that gives relations is made such a program
/// first ([`specialized`]).
fn stages_by_components(
    prog: &Program,
    p: &Symbol,
    budget: u64,
    stop: &mut dyn FnMut() -> bool,
) -> Result<Staged, String> {
    let uses = instances(prog, &(p.clone(), Vec::new()))?;
    if let Some((q, _)) = uses.keys().find(|(_, ws)| !ws.is_empty()) {
        return Err(format!("`{q}` is reached with relation arguments, which derivations do not show"));
    }
    let mut stages: Stages = uses.keys().map(|(q, _)| (q.clone(), BTreeMap::new())).collect();
    let (mut below, mut offset, mut spent) = (Rels::new(), 0, 0u64);
    for component in components(&uses) {
        let mut inner: Rels = component.iter().map(|i| (i.clone(), BTreeSet::new())).collect();
        let mut k = 0;
        loop {
            if stop() {
                return Ok(Staged::Stopped);
            }
            let next = component_step(prog, &component, &inner, &below)?;
            spent = spent.saturating_add(next.values().map(|rows| rows.len() as u64).sum());
            if spent > budget {
                return Ok(Staged::Budget);
            }
            if next == inner {
                break;
            }
            k += 1;
            for ((q, _), rows) in &next {
                let staged = stages.entry(q.clone()).or_default();
                for row in rows {
                    staged.entry(row.clone()).or_insert(offset + k);
                }
            }
            inner = next;
        }
        offset += k;
        below.extend(inner);
    }
    Ok(Staged::Done(stages))
}
