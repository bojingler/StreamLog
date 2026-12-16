//! Pure search (specification §3.4): the relation `Ξ ⇝ Ξ'`, variant equivalence `≐`, and
//! the reference traversal (the exhaustive iterator, D-STEP and D-YIELD).

use crate::instance::{SearchTypes, instance};
use std::collections::BTreeMap;
use streamlog_core::{
    AggKind, Goal, Instantiate, Integer, Mode, Program, Query, Subst, Supply, Term, Ty, Var, builtin,
    canon_cmp, is_builtin_symbol, mgu, variant_pure_clause,
};

/// A branch `⟨r, G⟩`: the current instance of the query's argument tuple and the
/// remaining goal. `⟨r, 0⟩` is an answer.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Branch {
    pub r: Term,
    pub goal: Goal,
}

impl Branch {
    pub fn is_answer(&self) -> bool {
        self.goal == Goal::True
    }
}

/// A search stack `Ξ`. The top of the stack is the **last** element.
pub type Stack = Vec<Branch>;

/// The root stack of a query: `[⟨tup(ū), p(ū) . 0⟩]`.
pub fn root(q: &Query) -> Stack {
    vec![Branch { r: q.tuple(), goal: Goal::Call(q.clone(), Box::new(Goal::True)) }]
}

/// The S-rule that fired.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SRule {
    Unify,
    Fail,
    Exists,
    Call,
    Builtin,
    /// S-NOT, decided: the branch is dropped or goes on.
    Not,
    /// S-AGG, decided: the branch goes on with the value, or is dropped.
    Agg,
    /// S-NOT or S-AGG with its sub-traversal not decided within the step: the stack steps
    /// to itself, as in the rules' last cases.
    Undecided,
}

/// The sub-steps that one step of S-NOT or S-AGG may take, nested sub-traversals included,
/// before the step is taken as the rule's self-loop.
pub const SUB_STEPS: u64 = 100_000;

/// The reference traversal of a negated call or of the atom of an aggregate (§3.4), carried
/// from one step of the search to the next while it is not decided. S-NOT and S-AGG decide
/// by the whole traversal; the reference machine runs it in parts of [`SUB_STEPS`] and,
/// until it decides, takes the rule's self-loop, which leaves the stack unchanged: the step
/// the specification prescribes for a traversal that does not end, and for one that ends
/// later, an extra `τ` step of the task that changes nothing. This is bookkeeping, as the
/// traversal witness is (§4.1): no rule reads it, and since a traversal is determined by
/// its start, `steps` identifies it.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Pending {
    /// The branch whose goal begins with the negated call or the aggregate.
    pub branch: Branch,
    pub traversal: Traversal,
    /// The sub-steps taken so far.
    pub steps: u64,
}

/// One step `Ξ ⇝ Ξ'` on the top branch, which must not be an answer. Exactly one rule
/// applies, chosen by the head of the goal (disjoint dispatch). `Err` reports a
/// configuration for which the specification has no rule; it is unreachable from a
/// realized query of a well-typed program.
///
/// `types` holds the types of the variables and names the goals mention. S-EXISTS adds the
/// type of the variable it opens, and S-CALL takes its variants at the closed instance of
/// the call that these types give (§1.7, v0.10.1); no rule reads them otherwise.
///
/// `pending` carries the sub-traversal of S-NOT or S-AGG from one step to the next
/// ([`Pending`]); each search keeps its own.
pub fn s_step(
    prog: &Program,
    stack: &mut Stack,
    supply: &mut Supply,
    types: &mut SearchTypes,
    pending: &mut Option<Box<Pending>>,
) -> Result<SRule, String> {
    let mut budget = SUB_STEPS;
    s_step_within(prog, stack, supply, types, pending, &mut budget)
}

/// [`s_step`] with the sub-steps it may still take.
fn s_step_within(
    prog: &Program,
    stack: &mut Stack,
    supply: &mut Supply,
    types: &mut SearchTypes,
    pending: &mut Option<Box<Pending>>,
    budget: &mut u64,
) -> Result<SRule, String> {
    if matches!(stack.last(), Some(Branch { goal: Goal::Not(..) | Goal::Agg(..), .. })) {
        let branch = stack.pop().expect("a branch");
        return sub_step(prog, stack, branch, supply, types, pending, budget);
    }
    let Some(Branch { r, goal }) = stack.pop() else {
        return Err("no search step on the empty stack".into());
    };
    match goal {
        Goal::True => {
            Err("the top of the stack is an answer; it is consumed by its consumer, not by ⇝".into())
        }
        Goal::Unify(t1, t2, rest) => match mgu(&t1, &t2) {
            Some(eta) => {
                let (mut r, mut goal) = (r, *rest);
                eta.apply_mut(&mut r);
                eta.apply_goal_mut(&mut goal);
                stack.push(Branch { r, goal });
                Ok(SRule::Unify)
            }
            None => Ok(SRule::Fail),
        },
        // Binder identifiers are unique within the task, so the variable itself is fresh.
        Goal::Exists(x, ty, rest) => {
            types.vars.insert(x, ty);
            stack.push(Branch { r, goal: *rest });
            Ok(SRule::Exists)
        }
        Goal::Call(q, rest) if is_builtin_symbol(q.pred.as_str()) => {
            let Some(b) = builtin(q.pred.as_str()) else {
                return Err(format!("S-BUILTIN has no instance: `{}` is not in the table of §1.8", q.pred));
            };
            if b.arity() != q.args.len() {
                return Err(format!("S-BUILTIN: `{}` called with the wrong number of arguments", q.pred));
            }
            let (mut inputs, mut outputs) = (Vec::new(), Vec::new());
            for ((mode, _), u) in b.params.iter().zip(&q.args) {
                match mode {
                    Mode::In => inputs.push(u.clone()),
                    Mode::Out => outputs.push(u),
                }
            }
            if let Some(u) = inputs.iter().find(|u| !u.is_ground()) {
                return Err(format!(
                    "S-BUILTIN has no instance: the input `{u}` of `{}` is not a value (the query is not realized)",
                    q.pred
                ));
            }
            // One branch per completion, in ascending canonical order of the tuples, the
            // least on top; each puts the equations `out(ū) = w̄` in front of the goal, none
            // for a test.
            for w in b.completions(&inputs)?.into_iter().rev() {
                let mut goal = (*rest).clone();
                for (t, v) in outputs.iter().zip(w).rev() {
                    goal = Goal::Unify((*t).clone(), v, Box::new(goal));
                }
                stack.push(Branch { r: r.clone(), goal });
            }
            Ok(SRule::Builtin)
        }
        Goal::Call(q, rest) => {
            let Some(clauses) = prog.pure_clauses(&q.pred) else {
                return Err(format!("S-CALL has no instance: `{}` is not declared", q.pred));
            };
            // The closed instance of the call, if the predicate has type parameters (§1.7).
            let sigma = prog.preds.get(&q.pred).and_then(|sig| {
                let params = streamlog_check::sig_params(sig.params.iter().map(|(_, t)| t));
                if params.is_empty() || sig.params.len() != q.args.len() {
                    return None;
                }
                let terms: Vec<(&Term, &streamlog_core::Ty)> =
                    q.args.iter().zip(sig.params.iter().map(|(_, t)| t)).collect();
                Some(instance(prog, &params, &terms, &[], &types.vars, &|n| types.names.get(n).cloned()))
            });
            // Fresh variants in textual order; the first clause ends up on top.
            let mut branches = Vec::with_capacity(clauses.len());
            for clause in &clauses {
                let mut variant = variant_pure_clause(clause, supply);
                if let Some(sigma) = &sigma {
                    variant.body = variant.body.map(&mut Instantiate(sigma));
                }
                if variant.params.len() != q.args.len() {
                    return Err(format!("S-CALL: `{}` called with the wrong number of arguments", q.pred));
                }
                let theta = Subst(variant.params.iter().cloned().zip(q.args.iter().cloned()).collect());
                let mut goal = variant.body.threaded((*rest).clone());
                theta.apply_goal_mut(&mut goal);
                branches.push(Branch { r: r.clone(), goal });
            }
            stack.extend(branches.into_iter().rev());
            Ok(SRule::Call)
        }
        Goal::Not(..) | Goal::Agg(..) => unreachable!("taken by `sub_step`"),
    }
}

/// S-NOT and S-AGG (§3.4) for the branch `branch`, taken off the stack: the reference
/// traversal of the negated call, or of the aggregate's atom, run within `budget`.
fn sub_step(
    prog: &Program,
    stack: &mut Stack,
    branch: Branch,
    supply: &Supply,
    types: &SearchTypes,
    pending: &mut Option<Box<Pending>>,
    budget: &mut u64,
) -> Result<SRule, String> {
    let query = match &branch.goal {
        Goal::Not(q, _) => {
            if let Some(u) = q.args.iter().find(|u| !u.is_ground()) {
                return Err(format!("S-NOT has no instance: the argument `{u}` is not a value"));
            }
            q.clone()
        }
        Goal::Agg(a, _) => a.atom.clone(),
        _ => unreachable!("a negated call or an aggregate"),
    };
    // The traversal carried from the step before, if it is this branch's; else a new one.
    let mut current = match pending.take() {
        Some(p) if p.branch == branch => *p,
        _ => {
            let mut sub_types = types.clone();
            if let Goal::Agg(a, _) = &branch.goal {
                for (z, ty) in &a.tuple {
                    sub_types.vars.insert(z.clone(), ty.clone());
                }
            }
            Pending {
                traversal: Traversal::start_typed(&query, supply.clone(), sub_types),
                branch: branch.clone(),
                steps: 0,
            }
        }
    };
    let negated = matches!(branch.goal, Goal::Not(..));
    let start = *budget;
    // Run the traversal until it decides the rule, or the budget is spent.
    let decided = loop {
        let t = &current.traversal;
        if negated && !t.yielded.is_empty() || t.exhausted() {
            break true;
        }
        if *budget == 0 {
            break false;
        }
        *budget -= 1;
        current.traversal.advance_within(prog, budget)?;
    };
    current.steps += start - *budget;
    if !decided {
        *pending = Some(Box::new(current));
        stack.push(branch);
        return Ok(SRule::Undecided);
    }
    let Pending { traversal, .. } = current;
    match branch.goal {
        Goal::Not(_, rest) => {
            // An answer drops the branch; an exhausted traversal without one lets it go on.
            if traversal.yielded.is_empty() {
                stack.push(Branch { r: branch.r, goal: *rest });
            }
            Ok(SRule::Not)
        }
        Goal::Agg(a, rest) => {
            let mut tuples: Vec<Vec<Term>> = Vec::new();
            for eta in &traversal.yielded {
                let tuple: Option<Vec<Term>> = a
                    .tuple
                    .iter()
                    .map(|(z, _)| eta.iter().find(|(x, _)| x == z).map(|(_, v)| v.clone()))
                    .collect();
                let Some(tuple) = tuple.filter(|t| t.iter().all(Term::is_ground)) else {
                    return Err(format!(
                        "S-AGG: an answer of `{}` leaves a tuple variable without a value (spec/ERRATA.md, E2)",
                        a.atom.pred
                    ));
                };
                // `S` is a set of tuples: an answer yielded twice counts once.
                if !tuples.contains(&tuple) {
                    tuples.push(tuple);
                }
            }
            if let Some(v) = aggregate(a.kind, a.tuple.first().map(|(_, t)| t), &tuples)? {
                stack.push(Branch { r: branch.r, goal: Goal::Unify(a.dest, v, rest) });
            }
            Ok(SRule::Agg)
        }
        _ => unreachable!("a negated call or an aggregate"),
    }
}

/// `agg(S)` for a finite set `S` of tuples of values (§3.4); `None` where it is undefined.
/// `ty` is the type of the first components, which decides the addition of `sum`.
pub fn aggregate(kind: AggKind, ty: Option<&Ty>, tuples: &[Vec<Term>]) -> Result<Option<Term>, String> {
    let firsts = || tuples.iter().filter_map(|t| t.first());
    Ok(match kind {
        AggKind::Count => Some(Term::Int(Integer::from(tuples.len() as i64))),
        AggKind::Sum => {
            let add =
                builtin(if ty == Some(&Ty::Rat) { "rat::add" } else { "int::add" }).expect("a built-in");
            let mut acc = Term::Int(Integer::from(0i64));
            for v in firsts() {
                let sum = add.completions(&[acc.clone(), v.clone()])?;
                acc = sum
                    .into_iter()
                    .next()
                    .and_then(|w| w.into_iter().next())
                    .ok_or_else(|| format!("S-AGG: `{acc} + {v}` has no value"))?;
            }
            Some(acc)
        }
        AggKind::Min => firsts().min_by(|a, b| canon_cmp(a, b)).cloned(),
        AggKind::Max => firsts().max_by(|a, b| canon_cmp(a, b)).cloned(),
    })
}

/// The answer substitution `η_r = mgu(tup(ū), r)` restricted to `vars(ū)` of a success leaf.
pub fn answer_subst(q: &Query, r: &Term) -> Option<Subst> {
    let mut vars = std::collections::BTreeSet::new();
    q.collect_vars(&mut vars);
    mgu(&q.tuple(), r).map(|eta| eta.restrict(&vars))
}

// ---------------------------------------------------------------------------------------
// Variant equivalence

fn goal_terms<'a>(g: &'a Goal, out: &mut Vec<&'a Term>) {
    // Collects the terms of a goal in order; binders are recorded by the caller.
    match g {
        Goal::True => {}
        Goal::Unify(a, b, rest) => {
            out.push(a);
            out.push(b);
            goal_terms(rest, out)
        }
        Goal::Call(q, rest) => {
            out.extend(q.args.iter());
            goal_terms(rest, out)
        }
        Goal::Exists(_, _, rest) => goal_terms(rest, out),
        Goal::Not(q, rest) => {
            out.extend(q.args.iter());
            goal_terms(rest, out)
        }
        Goal::Agg(a, rest) => {
            out.push(&a.dest);
            out.extend(a.atom.args.iter());
            goal_terms(rest, out)
        }
    }
}

fn same_shape(a: &Goal, b: &Goal, binders: &mut Vec<(Var, Var)>) -> bool {
    match (a, b) {
        (Goal::True, Goal::True) => true,
        (Goal::Unify(_, _, ra), Goal::Unify(_, _, rb)) => same_shape(ra, rb, binders),
        (Goal::Call(qa, ra), Goal::Call(qb, rb)) | (Goal::Not(qa, ra), Goal::Not(qb, rb)) => {
            qa.pred == qb.pred && qa.args.len() == qb.args.len() && same_shape(ra, rb, binders)
        }
        (Goal::Agg(aa, ra), Goal::Agg(ab, rb)) => {
            let same = aa.kind == ab.kind
                && aa.atom.pred == ab.atom.pred
                && aa.atom.args.len() == ab.atom.args.len()
                && aa.tuple.len() == ab.tuple.len()
                && aa.tuple.iter().zip(&ab.tuple).all(|((_, ta), (_, tb))| ta == tb);
            binders.extend(aa.tuple.iter().zip(&ab.tuple).map(|((za, _), (zb, _))| (za.clone(), zb.clone())));
            same && same_shape(ra, rb, binders)
        }
        (Goal::Exists(xa, ta, ra), Goal::Exists(xb, tb, rb)) => {
            binders.push((xa.clone(), xb.clone()));
            ta == tb && same_shape(ra, rb, binders)
        }
        _ => false,
    }
}

/// Whether the terms differ by the bijective renaming of variables recorded in `fwd` and
/// `bwd`, extended as needed. A term may be deeper than the thread's stack, so the pairs of
/// subterms wait on a stack in the heap, the first on top.
fn match_terms(a: &Term, b: &Term, fwd: &mut BTreeMap<Var, Var>, bwd: &mut BTreeMap<Var, Var>) -> bool {
    let mut stack = vec![(a, b)];
    while let Some((a, b)) = stack.pop() {
        match (a, b) {
            (Term::Var(x), Term::Var(y)) => {
                let f = fwd.entry(x.clone()).or_insert_with(|| y.clone());
                let g = bwd.entry(y.clone()).or_insert_with(|| x.clone());
                if f != y || g != x {
                    return false;
                }
            }
            (Term::Ctor(c, xs), Term::Ctor(d, ys)) if c.name == d.name && xs.len() == ys.len() => {
                stack.extend(xs.iter().zip(ys).rev());
            }
            (Term::Tup(xs), Term::Tup(ys)) if xs.len() == ys.len() => stack.extend(xs.iter().zip(ys).rev()),
            (Term::Ctor(..), Term::Ctor(..)) | (Term::Tup(_), Term::Tup(_)) => return false,
            (Term::Var(_), _) | (_, Term::Var(_)) => return false,
            _ => {
                if a != b {
                    return false;
                }
            }
        }
    }
    true
}

/// `⟨r, G⟩ ≐ ⟨r', G'⟩`: the two branches differ by a bijective renaming of variables.
pub fn branch_variant(a: &Branch, b: &Branch) -> bool {
    let mut binders = Vec::new();
    if !same_shape(&a.goal, &b.goal, &mut binders) {
        return false;
    }
    let (mut fwd, mut bwd) = (BTreeMap::new(), BTreeMap::new());
    for (x, y) in binders {
        if fwd.insert(x.clone(), y.clone()).is_some() || bwd.insert(y, x).is_some() {
            return false;
        }
    }
    let (mut ta, mut tb) = (vec![&a.r], vec![&b.r]);
    goal_terms(&a.goal, &mut ta);
    goal_terms(&b.goal, &mut tb);
    ta.len() == tb.len() && ta.iter().zip(&tb).all(|(x, y)| match_terms(x, y, &mut fwd, &mut bwd))
}

/// `Ξ ≐ Ξ'`: same length and branch-wise variants, each pair by its own renaming. Equal
/// branches are variants by the identity, and are found so first: a task's search and its
/// traversal witness draw the same fresh variables, so their branches are mostly equal, and
/// the validator compares them after every transition.
pub fn stack_variant(a: &Stack, b: &Stack) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x == y || branch_variant(x, y))
}

// ---------------------------------------------------------------------------------------
// The reference traversal

/// An iterator configuration `(Ξ, Y)` of the reference traversal of a query, with the
/// supply from which its own fresh variants are drawn.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Traversal {
    pub query: Query,
    pub stack: Stack,
    /// `Y`: the answer substitutions yielded so far, in order and with multiplicity.
    pub yielded: Vec<Vec<(Var, Term)>>,
    pub supply: Supply,
    /// The types of the variables and names of its goals (§1.7).
    pub types: SearchTypes,
    /// The sub-traversal of S-NOT or S-AGG at its top, while undecided ([`Pending`]).
    pub pending: Option<Box<Pending>>,
}

impl Traversal {
    /// `D₀ = ([⟨tup(ū), p(ū) . 0⟩], ε)`.
    pub fn start(q: &Query, supply: Supply) -> Traversal {
        Traversal::start_typed(q, supply, SearchTypes::default())
    }

    /// The traversal of a query whose variables and names have the given types: a variant
    /// is then taken at the closed instance of each call (§1.7). Without types, an instance
    /// is closed with `int`, which changes no answer (Lemma 10(d)).
    pub fn start_typed(q: &Query, supply: Supply, types: SearchTypes) -> Traversal {
        Traversal { query: q.clone(), stack: root(q), yielded: Vec::new(), supply, types, pending: None }
    }

    pub fn exhausted(&self) -> bool {
        self.stack.is_empty()
    }

    /// One step `↦`: D-YIELD if the top is an answer, D-STEP otherwise. Returns `false`
    /// if the configuration has no step (the iterator is exhausted).
    pub fn advance(&mut self, prog: &Program) -> Result<bool, String> {
        let mut budget = SUB_STEPS;
        self.advance_within(prog, &mut budget)
    }

    /// [`Self::advance`], with the sub-steps that S-NOT and S-AGG may still take.
    fn advance_within(&mut self, prog: &Program, budget: &mut u64) -> Result<bool, String> {
        match self.stack.last() {
            None => Ok(false),
            Some(top) if top.is_answer() => {
                let top = self.stack.pop().expect("nonempty");
                let eta = answer_subst(&self.query, &top.r)
                    .ok_or_else(|| "D-YIELD: the answer is not an instance of the query tuple".to_string())?;
                self.yielded.push(eta.0.into_iter().collect());
                Ok(true)
            }
            Some(_) => {
                s_step_within(
                    prog,
                    &mut self.stack,
                    &mut self.supply,
                    &mut self.types,
                    &mut self.pending,
                    budget,
                )?;
                Ok(true)
            }
        }
    }

    /// The projections `{ tη | η occurs in Y }` of the answers yielded so far.
    pub fn collected(&self, template: &Term) -> std::collections::BTreeSet<Term> {
        self.yielded.iter().map(|eta| Subst(eta.iter().cloned().collect()).apply(template)).collect()
    }
}
