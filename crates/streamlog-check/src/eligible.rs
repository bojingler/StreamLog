//! GPU eligibility (specification §3.6): the decidable fragment on which `tabled all` and
//! `@gpu all` are defined, i.e. positive function-free Datalog over all-output predicates,
//! whose clauses may call tests (§1.8) but no other built-in.

use std::collections::BTreeSet;
use streamlog_core::{Goal, Mode, PredKind, Program, Symbol, Term, builtin, is_builtin_symbol};

fn function_free(t: &Term) -> bool {
    match t {
        Term::Var(_) | Term::Int(_) | Term::Str(_) => true,
        Term::Ctor(_, args) => args.is_empty(),
        Term::Name(_) | Term::Set(_) | Term::Tup(_) => false,
    }
}

fn calls(g: &Goal, out: &mut Vec<Symbol>) {
    match g {
        Goal::True => {}
        Goal::Unify(_, _, rest) | Goal::Exists(_, _, rest) => calls(rest, out),
        Goal::Call(q, rest) => {
            // A built-in is not a predicate of `Reach(p)`: it has no clauses (§3.6).
            if !is_builtin_symbol(q.pred.as_str()) {
                out.push(q.pred.clone());
            }
            calls(rest, out);
        }
    }
}

fn goal_function_free(g: &Goal) -> Result<(), String> {
    match g {
        Goal::True => Ok(()),
        Goal::Unify(a, b, rest) => {
            if !function_free(a) || !function_free(b) {
                return Err(format!("the equation `{a} = {b}` is not function-free"));
            }
            goal_function_free(rest)
        }
        Goal::Call(q, rest) => {
            if is_builtin_symbol(q.pred.as_str()) && !builtin(q.pred.as_str()).is_some_and(|b| b.is_test()) {
                return Err(format!(
                    "it calls the built-in `{}`, which has an output; of the built-ins only tests may occur (§3.6)",
                    q.pred
                ));
            }
            if let Some(bad) = q.args.iter().find(|t| !function_free(t)) {
                return Err(format!(
                    "the call `{}(…)` has the argument `{bad}`, which is not a variable or a constant",
                    q.pred
                ));
            }
            goal_function_free(rest)
        }
        Goal::Exists(_, _, rest) => goal_function_free(rest),
    }
}

/// `Reach(p)`: the predicates reachable from `p` through clause bodies, including `p`.
pub fn reach(prog: &Program, p: &Symbol) -> BTreeSet<Symbol> {
    let mut seen = BTreeSet::new();
    let mut todo = vec![p.clone()];
    while let Some(q) = todo.pop() {
        if !seen.insert(q.clone()) {
            continue;
        }
        for clause in prog.clauses.get(&q).into_iter().flatten() {
            calls(&clause.body, &mut todo);
        }
    }
    seen
}

/// Whether `p` is GPU-eligible, and if not, why.
///
/// 1. `p` is a table, or is declared with all parameters of mode `−`;
/// 2. every clause of `p` and of every predicate reachable from it is function-free (its
///    terms are variables and constants only: no constructors and no set values), its only
///    built-in calls are tests (`member` and every built-in with an output are excluded),
///    and every reachable predicate is a table or itself all-output.
pub fn gpu_eligible(prog: &Program, p: &Symbol) -> Result<(), String> {
    if is_builtin_symbol(p.as_str()) {
        return Err(format!("`{p}` is a built-in, not a table or an all-output predicate"));
    }
    for q in reach(prog, p) {
        let Some(sig) = prog.preds.get(&q) else {
            return Err(format!("it reaches `{q}`, which is not declared"));
        };
        if sig.kind == PredKind::Pred && sig.params.iter().any(|(m, _)| *m != Mode::Out) {
            return Err(if &q == p {
                "it has an input parameter".to_string()
            } else {
                format!("it reaches `{q}`, which has an input parameter")
            });
        }
        for clause in prog.clauses.get(&q).into_iter().flatten() {
            goal_function_free(&clause.body).map_err(|why| format!("in a clause of `{q}`, {why}"))?;
        }
    }
    Ok(())
}
