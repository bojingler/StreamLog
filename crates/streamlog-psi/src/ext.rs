//! `ext(p)` for GPU-eligible predicates (specification §3.6): the least fixpoint of the
//! immediate-consequence operator `T_p`, obtained by naive iteration from `∅`. A clause may
//! call tests (§1.8): a test atom of a clause instance must be in `⟦b⟧`; it binds nothing.
//!
//! Two evaluators are provided. [`ext`] iterates `T_p` by evaluating clause bodies against
//! the current interpretation, binding variables as it goes. [`ext_literal`] follows the
//! definition to the letter: it enumerates every assignment `γ` of active-domain constants
//! to the variables of a clause. They compute the same sets; the second is exponential in
//! the number of clause variables and exists to check the first.

use std::collections::{BTreeMap, BTreeSet};
use streamlog_check::reach;
use streamlog_core::{
    Goal, Mode, PredKind, Program, PureClause, Subst, Symbol, Term, Ty, Var, builtin, canon_cmp, mgu,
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
                if let Some(eta) = mgu(&args, &Term::Tup(row.clone())) {
                    solve(rest, compose(&env, &eta), interp, out)?;
                }
            }
        }
    }
    Ok(())
}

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
    v.sort_by(|a, b| canon_cmp(&Term::Tup(a.clone()), &Term::Tup(b.clone())));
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
        Goal::Call(q, rest) => {
            q.args.iter().for_each(&mut note);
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
            for row in prog.tables.get(&q).into_iter().flatten() {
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
            Goal::Unify(_, _, rest) | Goal::Call(_, rest) => locals(rest, out),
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
                rows.extend(prog.tables.get(q).into_iter().flatten().cloned());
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
