//! Well-formedness and the static semantics of StreamLog (specification §1.2, §1.6, §1.9,
//! §2, §3.6): a program that passes [`check_program`] is accepted in the sense of §2.5, so it
//! satisfies the standing hypotheses of §4.

mod elaborate;
mod eligible;
mod typing;

pub use eligible::{bulk_query_needs_v012, gpu_eligible, needs_v012, reach, reaches_relation_positions};
pub use typing::{
    CallInstance, Caps, Checker, Delta, Gamma, Notes, Obligations, Sigma, cap_name, ground, mark_ground,
    mark_unify, sig_params,
};

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;
use streamlog_core::threads::in_parts;
use streamlog_core::{
    Action, Cap, Column, DataDecl, Goal, Infer, Mapper, Mode, ParamTy, Proc, Program, Query, Symbol, Table,
    Term, Ty, Var, is_builtin_symbol, notation,
};

/// A rejection of a program: where it was found and why.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CheckError {
    pub place: String,
    pub msg: String,
    /// The node of a body the message belongs to, if it belongs to one: the key of the
    /// body in `streamlog_core::Sources::spans` and the number of the node there.
    pub at: Option<(String, usize)>,
}

impl fmt::Display for CheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.place, self.msg)
    }
}

impl std::error::Error for CheckError {}

/// Name-free types (§1.2): none of `ch(·)`, `fut(·)` and an unrestricted type parameter
/// occurs in the type or in the constructor argument types of an instance reachable from
/// it. A name-free parameter `⋄α` counts as name-free.
pub fn name_free(prog: &Program, ty: &Ty) -> bool {
    Infer::new(&prog.datas).name_free(ty)
}

/// Whether a closed name-free type is inhabited (§1.2): the least set such that base types
/// and set types are inhabited, and `δ(τ̄)` is if its declaration has a constant, or a
/// constructor all of whose argument types at `τ̄` are inhabited. Finitely many instances
/// are reachable from a closed type (§1.9), so the search ends; an instance met again on
/// the way contributes nothing, since a value is finite.
fn inhabited(prog: &Program, ty: &Ty, visiting: &mut Vec<Ty>) -> bool {
    match ty {
        Ty::Int | Ty::Rat | Ty::Str | Ty::Set(_) => true,
        Ty::Ch(..) | Ty::Fut(_) | Ty::Param(..) | Ty::Meta(_) => false,
        Ty::Data(d, args) => {
            if visiting.contains(ty) {
                return false;
            }
            let Some(decl) = prog.data(d) else { return false };
            visiting.push(ty.clone());
            let sigma = decl.sigma(args);
            let found = decl
                .alts
                .iter()
                .any(|(_, tys)| tys.iter().all(|t| inhabited(prog, &t.instantiate(&sigma), visiting)));
            visiting.pop();
            found
        }
    }
}

/// External types (§1.2): closed, name-free and inhabited. Every value of an external type
/// is typable in the empty world, and at least one exists.
pub fn external(prog: &Program, ty: &Ty) -> bool {
    ty.is_closed() && name_free(prog, ty) && inhabited(prog, ty, &mut Vec::new())
}

/// Which type parameters a type written in the program may mention.
#[derive(Clone, Copy)]
enum Scope<'s> {
    /// None: tables, environment channels, the initial process (§1.9).
    Closed,
    /// Those listed: the parameters of a data declaration, or of the signature whose clause
    /// the type is written in.
    Only(&'s [(Symbol, bool)]),
    /// Any: a signature, whose parameters are those that occur in it.
    Signature,
}

/// Every type written in the program is well-formed (§1.2, §1.9): data types are declared and
/// applied to as many types as they have parameters, a marked parameter of a declaration
/// is given a name-free type, set element types are name-free, and the type parameters are
/// those in scope.
fn type_ok(prog: &Program, inf: &Infer<'_>, ty: &Ty, scope: Scope<'_>) -> Result<(), String> {
    match ty {
        Ty::Int | Ty::Rat | Ty::Str => Ok(()),
        Ty::Param(a, nf) => match scope {
            Scope::Signature => Ok(()),
            Scope::Only(params) if params.iter().any(|(b, m)| b == a && m == nf) => Ok(()),
            Scope::Only(params) => {
                let other = params.iter().find(|(b, m)| b == a && m != nf);
                let hint = match other {
                    Some((b, m)) => format!(
                        "; {} is, and the mark is part of the spelling of a parameter, so write it the same way everywhere",
                        Ty::Param(b.clone(), *m)
                    ),
                    None => String::new(),
                };
                Err(format!(
                    "the type parameter {ty} is not in scope here{hint}: a clause may mention the parameters of its signature only, and a data declaration those it lists (§1.9)"
                ))
            }
            Scope::Closed => Err(format!(
                "the type {ty} is a type parameter, and types here must be closed: tables, environment channels, the initial process and GPU-eligible predicates have no parameters (§1.9)"
            )),
        },
        Ty::Data(d, args) => {
            let Some(decl) = prog.data(d) else {
                return Err(format!("the data type `{d}` is not declared"));
            };
            if args.len() != decl.params.len() {
                return Err(format!(
                    "the data type `{d}` takes {} type argument(s), {} given (§1.9)",
                    decl.params.len(),
                    args.len()
                ));
            }
            for (arg, (p, nf)) in args.iter().zip(&decl.params) {
                type_ok(prog, inf, arg, scope)?;
                if *nf && !inf.name_free(arg) {
                    let hint = match arg {
                        Ty::Param(a, false) => format!(
                            "; mark the parameter `{}` in this declaration as well, since the mark propagates",
                            Ty::Param(a.clone(), true)
                        ),
                        _ => String::new(),
                    };
                    return Err(format!(
                        "{ty}: the parameter {} of `{d}` is name-free, and {arg} is not a name-free type (§1.9){hint}",
                        streamlog_core::param_to_string(p, true)
                    ));
                }
            }
            Ok(())
        }
        Ty::Ch(_, msg) => msg.iter().try_for_each(|t| type_ok(prog, inf, t, scope)),
        Ty::Fut(t) => type_ok(prog, inf, t, scope),
        Ty::Set(t) => {
            type_ok(prog, inf, t, scope)?;
            if inf.name_free(t) {
                Ok(())
            } else {
                Err(format!(
                    "`set({t})` is not a type: the element type of a set must be name-free (§1.2), and channels, futures and unrestricted type parameters are not; use `list(…)` for channels or futures, or a name-free parameter `⋄α`"
                ))
            }
        }
        Ty::Meta(_) => Err("an unknown of inference is not a type of the program".into()),
    }
}

/// The types written in a process: in its binders, and in ascriptions as written.
pub fn types_in_proc(p: &Proc, out: &mut Vec<Ty>) {
    match p {
        Proc::Nil => {}
        Proc::Act(act, rest) => {
            types_in_action(act, out);
            types_in_proc(rest, out)
        }
        Proc::If(q, a, b) => {
            q.args.iter().for_each(|t| types_in_term(t, out));
            types_in_proc(a, out);
            types_in_proc(b, out);
        }
        Proc::Par(a, b) => {
            types_in_proc(a, out);
            types_in_proc(b, out);
        }
        Proc::On(k, _, _, a, b) => {
            types_in_term(k, out);
            types_in_proc(a, out);
            types_in_proc(b, out);
        }
        Proc::NewChan(_, msg, _, rest) => {
            out.push(msg.value.clone());
            out.extend(msg.caps.iter().cloned());
            types_in_proc(rest, out);
        }
        Proc::NewFut(_, ty, rest) | Proc::Exists(_, ty, rest) => {
            out.push(ty.clone());
            types_in_proc(rest, out);
        }
    }
}

fn types_in_action(a: &Action, out: &mut Vec<Ty>) {
    let mut terms = |ts: &[&Term]| ts.iter().for_each(|t| types_in_term(t, out));
    match a {
        Action::Send(k, t, _) | Action::Unify(k, t) => terms(&[k, t]),
        Action::Recv(k, _, _) | Action::Wait(k, _) => terms(&[k]),
        Action::Bind(_, t) => terms(&[t]),
        Action::Call(_, es) | Action::Spawn(_, es) | Action::Group(_, _, es) => {
            for e in es {
                if let streamlog_core::Actual::Term(t) = e {
                    types_in_term(t, out);
                }
            }
        }
        Action::Once(q) => q.args.iter().for_each(|t| types_in_term(t, out)),
        Action::All(_, d, t, q) => {
            terms(&[d, t]);
            q.args.iter().for_each(|t| types_in_term(t, out));
        }
    }
}

/// The types written in ascriptions inside a term.
fn types_in_term(t: &Term, out: &mut Vec<Ty>) {
    t.any_subterm(true, |u| {
        if let Term::Asc(b) = u {
            out.push(b.1.clone());
        }
        false
    });
}

/// The types written in a pure goal: in its binders, and in ascriptions as written.
pub fn types_in_goal(g: &Goal, out: &mut Vec<Ty>) {
    match g {
        Goal::True => {}
        Goal::Unify(a, b, rest) => {
            types_in_term(a, out);
            types_in_term(b, out);
            types_in_goal(rest, out)
        }
        Goal::Call(q, rest) => {
            q.args.iter().for_each(|t| types_in_term(t, out));
            types_in_goal(rest, out)
        }
        Goal::Exists(_, ty, rest) => {
            out.push(ty.clone());
            types_in_goal(rest, out);
        }
        Goal::Not(q, rest) => {
            q.args.iter().for_each(|t| types_in_term(t, out));
            types_in_goal(rest, out)
        }
        Goal::Agg(a, rest) => {
            types_in_term(&a.dest, out);
            out.extend(a.tuple.iter().map(|(_, ty)| ty.clone()));
            a.atom.args.iter().for_each(|t| types_in_term(t, out));
            types_in_goal(rest, out)
        }
    }
}

/// The predicates and procedures a body uses (§1.9): calls, spawned calls and the
/// predicates of query forms, of negated calls and of aggregates; built-ins are not
/// declarations.
fn uses_in_goal(g: &Goal, out: &mut BTreeSet<Symbol>) {
    let mut negative = BTreeSet::new();
    uses_in_goal_signed(g, out, &mut negative);
    out.extend(negative);
}

/// [`uses_in_goal`], with the negative uses apart (§1.6, *Stratification*): the
/// predicates of negated calls and of the atoms of aggregates.
pub fn uses_in_goal_signed(g: &Goal, positive: &mut BTreeSet<Symbol>, negative: &mut BTreeSet<Symbol>) {
    let declared = |q: &Symbol| !is_builtin_symbol(q.as_str()) && !q.as_str().starts_with('#');
    let mut g = g;
    loop {
        match g {
            Goal::True => return,
            Goal::Unify(_, _, rest) | Goal::Exists(_, _, rest) => g = rest,
            Goal::Call(q, rest) => {
                if declared(&q.pred) {
                    positive.insert(q.pred.clone());
                }
                g = rest;
            }
            Goal::Not(q, rest) => {
                if declared(&q.pred) {
                    negative.insert(q.pred.clone());
                }
                g = rest;
            }
            Goal::Agg(a, rest) => {
                if declared(&a.atom.pred) {
                    negative.insert(a.atom.pred.clone());
                }
                g = rest;
            }
        }
    }
}

fn uses_in_proc(p: &Proc, out: &mut BTreeSet<Symbol>) {
    let query = |pred: &Symbol, out: &mut BTreeSet<Symbol>| {
        if !is_builtin_symbol(pred.as_str()) && !pred.as_str().starts_with('#') {
            out.insert(pred.clone());
        }
    };
    match p {
        Proc::Nil => {}
        Proc::Act(act, rest) => {
            match act {
                Action::Call(q, _) | Action::Spawn(q, _) | Action::Group(_, q, _) => {
                    out.insert(q.clone());
                }
                Action::Once(q) | Action::All(_, _, _, q) => query(&q.pred, out),
                _ => {}
            }
            uses_in_proc(rest, out)
        }
        Proc::If(q, a, b) => {
            query(&q.pred, out);
            uses_in_proc(a, out);
            uses_in_proc(b, out);
        }
        Proc::Par(a, b) | Proc::On(_, _, _, a, b) => {
            uses_in_proc(a, out);
            uses_in_proc(b, out);
        }
        Proc::NewChan(_, _, _, rest) | Proc::NewFut(_, _, rest) | Proc::Exists(_, _, rest) => {
            uses_in_proc(rest, out)
        }
    }
}

/// The strongly connected components of a graph, as a map from each node to the number of
/// its component (Tarjan's algorithm, iterative).
fn components(nodes: &[Symbol], edges: &BTreeMap<Symbol, BTreeSet<Symbol>>) -> BTreeMap<Symbol, usize> {
    let index_of: BTreeMap<&Symbol, usize> = nodes.iter().enumerate().map(|(i, n)| (n, i)).collect();
    let succ: Vec<Vec<usize>> = nodes
        .iter()
        .map(|n| edges.get(n).into_iter().flatten().filter_map(|m| index_of.get(m).copied()).collect())
        .collect();
    let n = nodes.len();
    let (mut index, mut low, mut on) = (vec![usize::MAX; n], vec![0; n], vec![false; n]);
    let (mut comp, mut stack, mut next, mut ncomp) = (vec![usize::MAX; n], Vec::new(), 0, 0);
    for root in 0..n {
        if index[root] != usize::MAX {
            continue;
        }
        let mut work = vec![(root, 0usize)];
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on[root] = true;
        while let Some(&mut (v, ref mut i)) = work.last_mut() {
            if *i < succ[v].len() {
                let w = succ[v][*i];
                *i += 1;
                if index[w] == usize::MAX {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
                    stack.push(w);
                    on[w] = true;
                    work.push((w, 0));
                } else if on[w] {
                    low[v] = low[v].min(index[w]);
                }
            } else {
                work.pop();
                if let Some(&(u, _)) = work.last() {
                    low[u] = low[u].min(low[v]);
                }
                if low[v] == index[v] {
                    while let Some(w) = stack.pop() {
                        on[w] = false;
                        comp[w] = ncomp;
                        if w == v {
                            break;
                        }
                    }
                    ncomp += 1;
                }
            }
        }
    }
    nodes.iter().cloned().zip(comp).collect()
}

/// Stratification (§1.6): no clause of a `pred` declaration uses a member of its own group
/// (§1.9) negatively, in a negated call or as the atom of an aggregate. `comp` numbers the
/// groups of the dependency graph, in which negative uses are edges like any other. Each
/// error names the predicate and the index of its clause.
fn stratification(prog: &Program, comp: &BTreeMap<Symbol, usize>) -> Vec<(Symbol, usize, String)> {
    let mut errors = Vec::new();
    for (p, clauses) in &prog.clauses {
        for (i, c) in clauses.iter().enumerate() {
            let (mut pos, mut neg) = (BTreeSet::new(), BTreeSet::new());
            uses_in_goal_signed(&c.body, &mut pos, &mut neg);
            let Some(q) = neg.iter().find(|q| comp.get(*q).is_some() && comp.get(*q) == comp.get(p)) else {
                continue;
            };
            let what = if q == p {
                "itself".to_string()
            } else {
                format!("`{q}`, a member of its own recursive group,")
            };
            errors.push((
                p.clone(),
                i,
                format!(
                    "`{p}` uses {what} negatively, in a negated call or as the atom of an aggregate: the program is not stratified (§1.6). A negated call or an aggregate needs the whole relation it asks about before the clause can use it, so it cannot lead back into its own recursion"
                ),
            ));
        }
    }
    errors
}

/// The rule on recursive groups for data (§1.9): where a declaration uses a member of its
/// own group, every type argument of that use is a parameter of the using declaration.
fn data_groups(prog: &Program) -> Vec<(Symbol, String)> {
    let nodes: Vec<Symbol> = prog.datas.iter().map(|d| d.name.clone()).collect();
    let mut edges: BTreeMap<Symbol, BTreeSet<Symbol>> = BTreeMap::new();
    let uses = |d: &DataDecl| {
        let mut found: Vec<(Symbol, Vec<Ty>)> = Vec::new();
        for (_, tys) in &d.alts {
            for t in tys {
                t.any(&mut |u| {
                    if let Ty::Data(e, args) = u {
                        found.push((e.clone(), args.clone()));
                    }
                    false
                });
            }
        }
        found
    };
    for d in &prog.datas {
        edges.insert(d.name.clone(), uses(d).into_iter().map(|(e, _)| e).collect());
    }
    let comp = components(&nodes, &edges);
    let mut errors = Vec::new();
    for d in &prog.datas {
        for (e, args) in uses(d) {
            if comp.get(&e) != comp.get(&d.name) {
                continue;
            }
            if let Some(bad) =
                args.iter().find(|a| !matches!(a, Ty::Param(p, nf) if d.params.contains(&(p.clone(), *nf))))
            {
                let used = Ty::Data(e.clone(), args.clone());
                errors.push((
                    d.name.clone(),
                    format!(
                        "`{}` uses {used}, a member of its own recursive group, at the type {bad}, which is not a type parameter of `{}`: no polymorphic recursion, so that a program has finitely many instances (§1.9)",
                        d.name, d.name
                    ),
                ));
            }
        }
    }
    errors
}

/// Checks that a program is accepted (§2.5): well-formed, including type parameters and
/// recursive groups (§1.9), well-typed, and determined (§2.7). This makes it satisfy the
/// standing hypotheses of §4. Every error found is reported. Runs on a stack that holds the
/// deepest program the parsers accept (`streamlog_core::deep`).
///
/// A program that still holds operator notation is checked by elaborating a copy of it
/// ([`elaborate`]); to run it, elaborate it.
pub fn check_program(prog: &Program) -> Result<(), Vec<CheckError>> {
    streamlog_core::deep(|| {
        if prog.has_notation() {
            return elaborate_here(&mut prog.clone());
        }
        check(prog.as_written(), false).map(drop)
    })
}

/// Elaborates the operator notation of a program (docs/language/syntax.md, *Operators and lists*) and
/// checks it, as [`check_program`] does. On success `prog` is the program of §1 that runs:
/// expressions are calls of the built-ins of §1.8, comparisons are the tests `ord::…`, and
/// a query of several atoms is a call of a generated predicate. The program as written is
/// kept in [`Program::written`], for the printers. A program without notation is only
/// checked. The diagnostics are in the terms of the source.
pub fn elaborate(prog: &mut Program) -> Result<(), Vec<CheckError>> {
    streamlog_core::deep(|| elaborate_here(prog))
}

fn elaborate_here(prog: &mut Program) -> Result<(), Vec<CheckError>> {
    if !prog.has_notation() {
        return check(prog.as_written(), false).map(drop);
    }
    let notes = check(prog.as_written(), true)?;
    let (expansion, generated) = elaborate::expand(prog.as_written(), &notes)?;
    // Ascriptions are removed before the program runs, as the lowering does (§1.3).
    let mut runnable = match expansion.stripped() {
        Some(mut stripped) => {
            stripped.annotated = Some(Box::new(expansion));
            stripped
        }
        None => expansion,
    };
    // The invariant: the core checker accepts the expansion. What it still rejects (a
    // generated predicate that is not GPU-eligible) is said with the source it stands for.
    // Its nodes are not those of the source, so its messages stand at their places.
    check(runnable.as_written(), false).map_err(|errors| {
        let errors = errors.into_iter().map(|e| CheckError { at: None, ..e }).collect();
        elaborate::explain(errors, &generated)
    })?;
    let mut original = std::mem::replace(prog, Program::empty());
    // Where the program comes from stays with it (docs/language/syntax.md, *Included files*).
    runnable.sources = original.sources.clone();
    if let Some(annotated) = runnable.annotated.as_deref_mut() {
        annotated.sources = original.sources.clone();
    }
    let annotated = original.annotated.take();
    let written = match annotated {
        Some(a) => *a,
        None => original,
    };
    runnable.written = Some(Box::new(written));
    *prog = runnable;
    Ok(())
}

/// The output parameters of a pure clause that the front end generated for patterns of its
/// head, with the patterns: the equations at the front of the body that bind them
/// (docs/language/syntax.md, *Patterns*).
fn output_patterns(params: &[Var], body: &Goal) -> BTreeMap<Var, Term> {
    let mut out = BTreeMap::new();
    let mut g = body;
    loop {
        match g {
            Goal::Exists(_, _, rest) => g = rest,
            Goal::Unify(Term::Var(y), pattern, rest)
                if params.contains(y) && y.base.as_str().starts_with('#') =>
            {
                out.insert(y.clone(), pattern.clone());
                g = rest;
            }
            _ => return out,
        }
    }
}

/// The branches of the translation of a clause set of `k` clauses, each as a clause body of
/// its own: the binders of the branch, then its condition as a `once` and its body. The last
/// branch is as it stands.
fn clause_set_branches(body: &Proc, k: usize) -> Vec<Proc> {
    let mut out = Vec::new();
    let mut binders = Vec::new();
    let mut p = body;
    loop {
        match p {
            Proc::Exists(x, ty, rest) => {
                binders.push((x.clone(), ty.clone()));
                p = rest;
            }
            Proc::If(q, then, rest) if out.len() + 1 < k => {
                let branch = Proc::Act(Action::Once(q.clone()), then.clone());
                out.push(binders.drain(..).rev().fold(branch, |b, (x, ty)| Proc::Exists(x, ty, Box::new(b))));
                p = rest;
            }
            last => {
                out.push(
                    binders.drain(..).rev().fold(last.clone(), |b, (x, ty)| Proc::Exists(x, ty, Box::new(b))),
                );
                return out;
            }
        }
    }
}

/// Where each branch of `clause_set_branches` begins in the body: the number of its first
/// node, in the order of `streamlog_core::Sources::spans`. A branch is its binders, its `if`
/// and the `then` part of it, which follow one another in that order.
fn clause_set_offsets(body: &Proc, k: usize) -> Vec<usize> {
    let mut out = Vec::new();
    let mut node = 0;
    let mut start = None;
    let mut p = body;
    loop {
        match p {
            Proc::Exists(_, _, rest) => {
                start.get_or_insert(node);
                node += 1;
                p = rest;
            }
            Proc::If(_, then, rest) if out.len() + 1 < k => {
                out.push(*start.get_or_insert(node));
                start = None;
                node += 1 + nodes(then);
                p = rest;
            }
            _ => {
                out.push(*start.get_or_insert(node));
                return out;
            }
        }
    }
}

/// The number of nodes of a process, `Proc` by `Proc`.
fn nodes(p: &Proc) -> usize {
    let mut count = 0;
    let mut stack = vec![p];
    while let Some(p) = stack.pop() {
        count += 1;
        match p {
            Proc::Nil => {}
            Proc::Act(_, rest)
            | Proc::NewChan(_, _, _, rest)
            | Proc::NewFut(_, _, rest)
            | Proc::Exists(_, _, rest) => stack.push(rest),
            Proc::If(_, a, b) | Proc::Par(a, b) | Proc::On(_, _, _, a, b) => {
                stack.push(a);
                stack.push(b);
            }
        }
    }
    count
}

/// The types written in the conditions a process refers to (`streamlog_core::notation`).
fn types_in_conds(prog: &Program, p: &Proc, out: &mut Vec<Ty>) {
    struct Refs(Vec<usize>);
    impl Mapper for Refs {
        fn term(&mut self, t: &Term) -> Term {
            t.clone()
        }
        fn query(&mut self, q: &Query) -> Query {
            if let Some(k) = notation::cond_index(q) {
                self.0.push(k);
            }
            q.clone()
        }
    }
    let mut refs = Refs(Vec::new());
    p.map(&mut refs);
    for k in refs.0 {
        if let Some(g) = prog.conds.get(k) {
            types_in_goal(g, out);
        }
    }
}

/// The constants of the data types without type parameters, each with its type: of two
/// declarations with the same constant the first, which is the one a term means.
fn constants(prog: &Program) -> HashMap<&Symbol, &Symbol> {
    let mut first: HashMap<&Symbol, Option<&Symbol>> = HashMap::new();
    for decl in &prog.datas {
        for (alt, tys) in &decl.alts {
            first.entry(alt).or_insert((decl.params.is_empty() && tys.is_empty()).then_some(&decl.name));
        }
    }
    first.into_iter().filter_map(|(alt, ty)| Some((alt, ty?))).collect()
}

/// Whether the rows consist of constants of these types, for the cases that need no inference: a
/// literal at its base type, and a constant at its data type. A table may have millions of
/// rows, and setting up the inference for each cell took most of the time of checking. `false`
/// says nothing: the rules of §2.2 decide, and make the message.
fn plain_rows(rows: &Table, types: &[&Ty], constants: &HashMap<&Symbol, &Symbol>) -> bool {
    let plain = |cell: &Term, ty: &Ty| match (cell, ty) {
        (Term::Int(_), Ty::Int | Ty::Rat) | (Term::Rat(_), Ty::Rat) | (Term::Str(_), Ty::Str) => true,
        (Term::Ctor(c, args), Ty::Data(d, of)) => {
            args.is_empty() && of.is_empty() && constants.get(&c.name) == Some(&d)
        }
        (Term::Asc(b), Ty::Rat) => matches!(&**b, (Term::Int(_), Ty::Rat)),
        _ => false,
    };
    let row =
        |row: &Vec<Term>| row.len() == types.len() && row.iter().zip(types).all(|(cell, ty)| plain(cell, ty));
    // By columns every constant is looked at once, and of the integers one.
    let column = |(column, ty): (&Column, &&Ty)| match column {
        Column::Ints(_) => plain(&Term::int(0), ty),
        Column::Coded { constants, .. } => constants.iter().all(|c| plain(c, ty)),
    };
    match (rows.as_rows(), rows.as_columns()) {
        (Some(rows), _) => !in_parts(rows, |_, rows| rows.iter().all(row)).contains(&false),
        (_, Some(columns)) => columns.len() == types.len() && columns.iter().zip(types).all(column),
        (None, None) => false,
    }
}

/// Checks a program; with `notation`, a program as written with operator notation, and
/// returns what its elaboration needs.
fn check(prog: &Program, notation: bool) -> Result<Notes, Vec<CheckError>> {
    let errors = RefCell::new(Vec::new());
    let fail = |place: String, msg: String| errors.borrow_mut().push(CheckError { place, msg, at: None });
    // The last message belongs to node `node` of `body` (`Sources::spans`).
    let at = |body: &str, node: Option<usize>| {
        if let (Some(e), Some(n)) = (errors.borrow_mut().last_mut(), node) {
            e.at = Some((body.to_string(), n));
        }
    };
    let mut checker = Checker::new(prog);
    checker.notation = notation;
    let inf = Infer::new(&prog.datas);
    let delta0 = prog.delta0();

    // Declarations.
    let mut ctors = BTreeSet::new();
    for decl in &prog.datas {
        let place = format!("data {}", decl.name);
        let distinct: BTreeSet<&Symbol> = decl.params.iter().map(|(a, _)| a).collect();
        if distinct.len() != decl.params.len() {
            fail(
                place.clone(),
                "the type parameters of a data declaration are pairwise distinct (§1.9)".into(),
            );
        }
        for (alt, tys) in &decl.alts {
            if !ctors.insert(alt.clone()) {
                fail(place.clone(), format!("the constructor `{alt}` is declared more than once"));
            }
            for ty in tys {
                if let Err(msg) = type_ok(prog, &inf, ty, Scope::Only(&decl.params)) {
                    fail(place.clone(), msg);
                }
            }
        }
    }
    for (d, msg) in data_groups(prog) {
        fail(format!("data {d}"), msg);
    }
    for (c, payload) in &prog.ext {
        if let Err(msg) = type_ok(prog, &inf, payload, Scope::Closed) {
            fail(format!("ext {c}"), msg);
        } else if !external(prog, payload) {
            fail(
                format!("ext {c}"),
                format!(
                    "the payload type {payload} of an environment channel must be external: name-free and inhabited (§1.2, §1.6)"
                ),
            );
        }
    }
    for (p, sig) in &prog.preds {
        let scope =
            if sig.kind == streamlog_core::PredKind::Table { Scope::Closed } else { Scope::Signature };
        for (_, ty) in &sig.params {
            if let Err(msg) = type_ok(prog, &inf, ty, scope) {
                fail(format!("signature of {p}"), msg);
            }
        }
        if sig.params.is_empty() {
            fail(format!("signature of {p}"), "a predicate has at least one parameter".into());
        }
    }
    for (q, sig) in &prog.procs {
        for param in &sig.params {
            let (ParamTy::Val(_, ty) | ParamTy::Prom(ty)) = param;
            if let Err(msg) = type_ok(prog, &inf, ty, Scope::Signature) {
                fail(format!("signature of {q}"), msg);
            }
        }
        if sig.params.is_empty() {
            fail(format!("signature of {q}"), "a procedure has at least one parameter".into());
        }
    }

    // Tables: rows of constants of the declared column types (§1.6).
    let constants = constants(prog);
    for (p, rows) in &prog.tables {
        let Some(sig) = prog.preds.get(p) else { continue };
        let types: Vec<&Ty> = sig.params.iter().map(|(_, ty)| ty).collect();
        if plain_rows(rows, &types, &constants) {
            continue;
        }
        for row in rows.iter() {
            let place = format!("table {p}");
            if row.len() != sig.params.len() {
                fail(place, format!("a row has {} column(s), expected {}", row.len(), sig.params.len()));
                continue;
            }
            for (cell, (_, ty)) in row.iter().zip(&sig.params) {
                let bare = match cell {
                    Term::Asc(b) => &b.0,
                    other => other,
                };
                let constant = matches!(bare, Term::Int(_) | Term::Rat(_) | Term::Str(_))
                    || matches!(bare, Term::Ctor(_, args) if args.is_empty());
                if !constant {
                    fail(
                        place.clone(),
                        format!(
                            "`{cell}` is not a constant: rows consist of literals and nullary constructors (§1.6)"
                        ),
                    );
                } else if let Err(msg) = checker.check(&Gamma::new(), &Delta::new(), cell, ty) {
                    fail(place.clone(), msg);
                }
            }
        }
    }

    // The dependency graph of predicates and procedures, for the rule on recursive groups.
    let mut nodes: Vec<Symbol> = prog.preds.keys().cloned().collect();
    nodes.extend(prog.procs.keys().cloned());
    let mut edges: BTreeMap<Symbol, BTreeSet<Symbol>> = BTreeMap::new();
    for (p, clauses) in &prog.clauses {
        let set = edges.entry(p.clone()).or_default();
        clauses.iter().for_each(|c| uses_in_goal(&c.body, set));
    }
    for (q, clauses) in &prog.proc_clauses {
        let set = edges.entry(q.clone()).or_default();
        clauses.iter().for_each(|c| uses_in_proc(&c.body, set));
    }
    let comp = components(&nodes, &edges);
    for (p, i, msg) in stratification(prog, &comp) {
        fail(format!("clause {} of {p}", i + 1), msg);
    }
    let group_rule = |caller: &Symbol,
                      params: &[(Symbol, bool)],
                      calls: Vec<CallInstance>|
     -> Result<(), String> {
        for call in calls {
            if comp.get(&call.callee) != comp.get(caller) {
                continue;
            }
            for ((p, nf), ty) in &call.sigma {
                if !matches!(ty, Ty::Param(a, m) if params.contains(&(a.clone(), *m))) {
                    return Err(format!(
                        "`{caller}` uses `{}`, a member of its own recursive group, at the instance {} ↦ {ty}, and {ty} is not a type parameter of `{caller}`: no polymorphic recursion, so that a program has finitely many instances (§1.9)",
                        call.callee,
                        streamlog_core::param_to_string(p, *nf)
                    ));
                }
            }
        }
        Ok(())
    };

    // Pure clauses: well-typed, well-moded and determined (§2.4, §2.7), under the empty `Δ`.
    for (p, clauses) in &prog.clauses {
        let Some(sig) = prog.preds.get(p) else {
            fail(format!("clause of {p}"), "the head symbol is not declared by `pred` (§1.6)".into());
            continue;
        };
        let params = sig_params(sig.params.iter().map(|(_, t)| t));
        for (i, clause) in clauses.iter().enumerate() {
            let place = format!("clause {} of {p}", i + 1);
            if clause.params.len() != sig.params.len()
                || clause.params.iter().collect::<BTreeSet<_>>().len() != clause.params.len()
            {
                fail(
                    place,
                    "the head is not a linear list of the declared number of parameters (§1.6)".into(),
                );
                continue;
            }
            let mut body_types = Vec::new();
            types_in_goal(&clause.body, &mut body_types);
            if let Some(msg) =
                body_types.iter().find_map(|t| type_ok(prog, &inf, t, Scope::Only(&params)).err())
            {
                fail(place, msg);
                continue;
            }
            let mut gamma = Gamma::new();
            let mut obligations = Obligations::new();
            for (y, (mode, ty)) in clause.params.iter().zip(&sig.params) {
                gamma.insert(y.clone(), (ty.clone(), *mode == Mode::In));
                if *mode == Mode::Out {
                    obligations.insert(y.clone());
                }
            }
            *checker.patterns.borrow_mut() = output_patterns(&clause.params, &clause.body);
            let checked = checker.unit_goal(&obligations, &gamma, &Delta::new(), &clause.body);
            checker.patterns.borrow_mut().clear();
            match checked {
                Err(msg) => {
                    fail(place.clone(), msg);
                    at(&place, checker.failed_at());
                }
                Ok(calls) => {
                    if let Err(msg) = group_rule(p, &params, calls) {
                        fail(place, msg);
                    }
                }
            }
        }
    }

    // Procedures: exactly one clause, sequential, well-typed under `Δ₀` and determined
    // (§1.6, §2.5, §2.7).
    for (q, sig) in &prog.procs {
        let clauses = prog.proc_clauses.get(q).map(Vec::as_slice).unwrap_or(&[]);
        let [clause] = clauses else {
            fail(
                format!("procedure {q}"),
                format!("a procedure has exactly one clause; `{q}` has {} (§1.6)", clauses.len()),
            );
            continue;
        };
        let place = format!("clause of {q}");
        if clause.params.len() != sig.params.len()
            || clause.params.iter().collect::<BTreeSet<_>>().len() != clause.params.len()
        {
            fail(place, "the head is not a linear list of the declared number of parameters (§1.6)".into());
            continue;
        }
        if !clause.body.is_sequential() {
            fail(place, "a procedure body is a sequential process: it contains no `|` (§1.6)".into());
            continue;
        }
        let params = sig_params(sig.params.iter().map(|p| match p {
            ParamTy::Val(_, t) | ParamTy::Prom(t) => t,
        }));
        let mut body_types = Vec::new();
        types_in_proc(&clause.body, &mut body_types);
        if notation {
            types_in_conds(prog, &clause.body, &mut body_types);
        }
        if let Some(msg) = body_types.iter().find_map(|t| type_ok(prog, &inf, t, Scope::Only(&params)).err())
        {
            fail(place, msg);
            continue;
        }
        let mut gamma = Gamma::new();
        let mut obligations = Obligations::new();
        let mut pv = BTreeMap::new();
        for (y, param) in clause.params.iter().zip(&sig.params) {
            match param {
                ParamTy::Val(mode, ty) => {
                    gamma.insert(y.clone(), (ty.clone(), *mode == Mode::In));
                    if *mode == Mode::Out {
                        obligations.insert(y.clone());
                    }
                }
                ParamTy::Prom(ty) => {
                    pv.insert(y.clone(), ty.clone());
                }
            }
        }
        let check_body = |body: &Proc| {
            let (used, calls) = checker.unit_proc(&obligations, &gamma, &delta0, &pv, body)?;
            // Π₀ is exactly the promise parameters: none may be left over.
            match pv.keys().find(|y| !used.contains_key(&Cap::Var((*y).clone()))) {
                Some(y) => Err(format!(
                    "the promise parameter `{y}` is never bound or passed on: `Π` must be empty at `0` (end)"
                )),
                None => Ok(calls),
            }
        };
        match check_body(&clause.body) {
            // A clause set as written is a chain of `if`s here: say which clause the error
            // is in, by checking each branch as a clause of its own (docs/language/syntax.md, *Clause
            // sets*).
            Err(msg) if prog.written_clauses.contains_key(q) => {
                let k = prog.written_clauses[q].len();
                let branches = clause_set_branches(&clause.body, k);
                match branches.iter().enumerate().find_map(|(j, b)| check_body(b).err().map(|m| (j, m))) {
                    Some((j, m)) => {
                        fail(format!("clause {} of {q}", j + 1), m);
                        // The branch stands in the body from its first node on.
                        let offset = clause_set_offsets(&clause.body, k)[j];
                        at(&place, checker.failed_at().map(|n| offset + n));
                    }
                    None => {
                        fail(place.clone(), msg);
                        at(&place, checker.failed_at());
                    }
                }
            }
            Err(msg) => {
                fail(place.clone(), msg);
                at(&place, checker.failed_at());
            }
            Ok(calls) => {
                if let Err(msg) = group_rule(q, &params, calls) {
                    fail(place.clone(), msg);
                }
            }
        }
    }

    // The initial process: ∅;·;Δ₀;∅ ⊢ P₀, with closed types (§1.6, §1.9), determined.
    let mut main_types = Vec::new();
    types_in_proc(&prog.main, &mut main_types);
    if notation {
        types_in_conds(prog, &prog.main, &mut main_types);
    }
    if let Some(msg) = main_types.iter().find_map(|t| type_ok(prog, &inf, t, Scope::Closed).err()) {
        fail("main".into(), msg);
    } else {
        match checker.unit_proc(&Obligations::new(), &Gamma::new(), &delta0, &BTreeMap::new(), &prog.main) {
            Err(msg) => {
                fail("main".into(), msg);
                at("main", checker.failed_at());
            }
            Ok((used, _)) if !used.is_empty() => {
                let names: Vec<String> = used.keys().map(cap_name).collect();
                fail(
                    "main".into(),
                    format!(
                        "the initial process uses write capabilities it does not own: {}",
                        names.join(", ")
                    ),
                );
            }
            Ok(_) => {}
        }
    }

    let errors = errors.into_inner();
    if errors.is_empty() { Ok(checker.notes.into_inner()) } else { Err(errors) }
}
