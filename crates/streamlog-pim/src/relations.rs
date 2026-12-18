//! `ext(p)(V̄)` of specification v0.12 (§3.6) for the predicates that only v0.12 makes
//! GPU-eligible: relation positions, computed values, negated calls and aggregates.
//!
//! A query names a relation instance `p[V̄]`: the predicate with the set values at its
//! relation positions. The instances it uses are found from it, each clause with its
//! relation parameters bound; they fall into strongly connected components (Tarjan's
//! algorithm), which are computed in an order in which each comes after those it uses.
//! A component is computed semi-naively: in the first round every clause is evaluated once,
//! then once for each of its positive calls into the component, that call reading only the
//! rows the previous round added, until a round adds none. A negated call and an aggregate
//! read completed components only; one that reads its own component is an error (the
//! checker's stratification excludes it). The extensions of every instance computed are
//! kept while the sets of their relation arguments are alive: while some task holds such a
//! set, a second query of the instance reads them, and an instance that another query used
//! is not computed again; once none does, they are released (`streamlog_delta::Kept`).
//!
//! The reference machine computes the same sets by naive iteration
//! (`streamlog_psi::ext::ext_at`); this evaluator is written apart from it, sharing only
//! the built-ins and the aggregate functions of `streamlog-core`, so the tests can compare
//! the two.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex};
use streamlog_core::{
    Goal, MEMBER, Mode, PredKind, Program, PureClause, Query, Symbol, Term, Ty, Var, builtin,
};
use streamlog_delta::Kept;
use streamlog_delta::datalog::Rules;

/// A relation instance `q[W̄]`: a predicate and the set values at its relation positions,
/// in order (none for a table or a predicate without them).
pub type Instance = (Symbol, Vec<Term>);

/// `Rel(q[W̄])`: the tuples at the output positions.
pub type Rows = BTreeSet<Vec<Term>>;

/// The predicates whose extensions a run may ask for, and the extensions computed so far.
pub struct Relations {
    preds: BTreeMap<Symbol, Rel>,
    kept: Mutex<Kept<Arc<Rows>>>,
}

struct Rel {
    /// The relation positions: the `+` positions of a GPU-eligible predicate (§3.6).
    inputs: Vec<usize>,
    /// The other positions, whose values the rows hold.
    outputs: Vec<usize>,
    /// The type of every position, from the signature.
    types: Vec<Ty>,
    body: Body,
}

enum Body {
    Rows(Arc<Rows>),
    Clauses(Vec<PureClause>),
}

/// The bulk engine reads the instances that requests name from here: their rows are
/// computed, or read where they are kept, on the CPU; or their rules, which an engine that
/// computes instances evaluates on its device.
impl streamlog_delta::Instances for Relations {
    fn inputs(&self, p: &Symbol) -> Option<Vec<usize>> {
        Relations::inputs(self, p).map(<[usize]>::to_vec)
    }

    fn rows(&self, p: &Symbol, vs: &[Term]) -> Result<streamlog_delta::Rows, String> {
        let mut rows: Vec<Vec<Term>> = self.ext_at(p, vs)?.iter().cloned().collect();
        rows.sort_by(|a, b| streamlog_delta::tuple_cmp(a, b));
        Ok(Arc::new(rows))
    }

    fn rules(&self, p: &Symbol, vs: &[Term]) -> Result<Option<(Rules, Symbol)>, String> {
        Ok(self.instance_rules(p, vs))
    }
}

impl std::fmt::Debug for Relations {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Relations").field("preds", &self.preds.keys().collect::<Vec<_>>()).finish()
    }
}

impl Relations {
    /// The predicates `roots` and every predicate they reach, with their clauses and rows.
    pub fn new<'a>(prog: &Program, roots: impl IntoIterator<Item = &'a Symbol>) -> Relations {
        let mut preds = BTreeMap::new();
        for p in roots {
            for q in streamlog_check::reach(prog, p) {
                if preds.contains_key(&q) {
                    continue;
                }
                let Some(sig) = prog.preds.get(&q) else { continue };
                let (inputs, outputs): (Vec<usize>, Vec<usize>) =
                    (0..sig.params.len()).partition(|&i| sig.params[i].0 == Mode::In);
                let body = match sig.kind {
                    PredKind::Table => {
                        Body::Rows(Arc::new(prog.tables.get(&q).into_iter().flatten().cloned().collect()))
                    }
                    PredKind::Pred => Body::Clauses(prog.clauses.get(&q).cloned().unwrap_or_default()),
                };
                let types = sig.params.iter().map(|(_, t)| t.clone()).collect();
                preds.insert(q, Rel { inputs, outputs, types, body });
            }
        }
        Relations { preds, kept: Mutex::new(Kept::default()) }
    }

    /// The relation positions of `p`.
    pub fn inputs(&self, p: &Symbol) -> Option<&[usize]> {
        self.preds.get(p).map(|rel| rel.inputs.as_slice())
    }

    /// `ext(p)(V̄) = Rel(p[V̄])`: the tuples at the output positions of `p`. `vs` are the
    /// values at its relation positions.
    pub fn ext_at(&self, p: &Symbol, vs: &[Term]) -> Result<Arc<Rows>, String> {
        let root: Instance = (p.clone(), vs.to_vec());
        let mut kept = self.kept.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
        if let Some(rows) = kept.ask(p, vs) {
            return Ok(rows.clone());
        }
        // What belongs to sets that no task holds any more goes first.
        kept.release();
        let graph = self.instances(&root, &kept)?;
        for component in components(&graph) {
            self.compute(&component, &graph, &mut kept)?;
        }
        kept.get(p, vs).cloned().ok_or_else(|| format!("no extension was computed for `{p}`"))
    }

    /// The number of relation instances whose extensions are kept.
    pub fn kept(&self) -> usize {
        self.kept.lock().unwrap_or_else(|poisoned| poisoned.into_inner()).len()
    }

    /// `p[V̄]` as rules that the bulk engine evaluates on a device, and the predicate of the
    /// rules that stands for it. Every instance it uses, transitively, is a predicate of
    /// its own: `q#k` for an instance with relation positions, numbered in the order of the
    /// instances, while a table and a predicate without relation positions keep their
    /// names. Each clause of an instance is a rule, its relation parameters bound to the
    /// instance's sets and left out with the positions they stand at, and its equations
    /// solved as at load (`tabled`). Every call of `member` of a set, negated or not, reads
    /// a table of its own: the elements that match its pattern, by the pattern's variables.
    ///
    /// `None` where the rules cannot say what the clauses do: a value that the device does
    /// not compute (the load leaves such predicates to the CPU too), a `member` of what is
    /// no set value or by a pattern without variables, a column whose type is not closed,
    /// or a clause that is not as the bulk engine takes it. [`Relations::ext_at`] computes
    /// the instance then, and reports what is wrong with it.
    pub fn instance_rules(&self, p: &Symbol, vs: &[Term]) -> Option<(Rules, Symbol)> {
        let root: Instance = (p.clone(), vs.to_vec());
        let graph = self.instances(&root, &Kept::default()).ok()?;
        self.translate(&root, &graph).ok()
    }

    fn translate(&self, root: &Instance, graph: &Graph) -> Result<(Rules, Symbol), String> {
        let names: BTreeMap<&Instance, Symbol> = graph
            .keys()
            .enumerate()
            .map(|(k, inst)| {
                let name =
                    if inst.1.is_empty() { inst.0.clone() } else { Symbol::new(&format!("{}#{k}", inst.0)) };
                (inst, name)
            })
            .collect();
        let mut rules = Rules::default();
        // The tables of the calls of `member`, made while the clauses are translated.
        let mut sets: Vec<(Symbol, Elements)> = Vec::new();
        for (inst, atoms_of_clauses) in graph {
            let rel = self.rel(&inst.0)?;
            let name = &names[inst];
            let types: Vec<Ty> = rel.outputs.iter().map(|&i| rel.types[i].clone()).collect();
            if !types.iter().all(closed) {
                return Err(format!("a column of `{}` has a type that is not closed", inst.0));
            }
            rules.arity.insert(name.clone(), types.len());
            rules.types.insert(name.clone(), types);
            let clauses = match &rel.body {
                Body::Rows(rows) => {
                    rules.tables.insert(name.clone(), rows.iter().cloned().collect());
                    continue;
                }
                Body::Clauses(clauses) => clauses,
            };
            if crate::tabled::beyond_the_device(clauses, true) {
                return Err(format!(
                    "a clause of `{}` makes values that the device does not compute",
                    inst.0
                ));
            }
            for (clause, atoms) in clauses.iter().zip(atoms_of_clauses) {
                let env = self.clause_env(clause, inst)?;
                if env.is_failed() {
                    continue;
                }
                let typed = variable_types(clause, &rel.types);
                let params: Vec<Term> =
                    rel.outputs.iter().map(|&i| Term::Var(clause.params[i].clone())).collect();
                // The instances of the clause's atoms, in the order the translation asks for
                // them: the order of the body, which is the order of `atoms_of`.
                let mut used = atoms.iter();
                let mut rename = |q: &Query| -> Result<Option<(Symbol, Vec<Term>)>, String> {
                    if q.pred.as_str() == MEMBER {
                        let table = Symbol::new(&format!("{name}.{}", sets.len()));
                        let mut table_of = elements(q, &env, &typed)?;
                        let vars = std::mem::take(&mut table_of.vars);
                        sets.push((table.clone(), table_of));
                        return Ok(Some((table, vars)));
                    }
                    if builtin(q.pred.as_str()).is_some() {
                        return Ok(None);
                    }
                    let (inst, _) =
                        used.next().ok_or_else(|| format!("a call of `{}` without its instance", q.pred))?;
                    let args = self.rel(&q.pred)?.outputs.iter().map(|&i| env.value(&q.args[i])).collect();
                    Ok(Some((names[inst].clone(), args)))
                };
                if let Some(rule) =
                    crate::tabled::clause_rule(&inst.0, name, &params, &clause.body, &mut rename)?
                {
                    rules.rules.push(rule);
                }
            }
        }
        for (table, Elements { types, rows, .. }) in sets {
            rules.arity.insert(table.clone(), types.len());
            rules.types.insert(table.clone(), types);
            rules.tables.insert(table, rows);
        }
        rules.check()?;
        Ok((rules, names[root].clone()))
    }

    fn rel(&self, q: &Symbol) -> Result<&Rel, String> {
        self.preds.get(q).ok_or_else(|| format!("`{q}` is not a predicate of a bulk query"))
    }

    /// The instance that the atom `q(ū)` names under `env`: its relation arguments must be
    /// values there.
    fn instance_of(&self, q: &Query, env: &Env) -> Result<Instance, String> {
        let rel = self.rel(&q.pred)?;
        let mut ws = Vec::with_capacity(rel.inputs.len());
        for &i in &rel.inputs {
            let w = env.value(&q.args[i]);
            if !w.is_ground() {
                return Err(format!("the relation argument `{w}` of a call of `{}` is not a value", q.pred));
            }
            ws.push(w);
        }
        Ok((q.pred.clone(), ws))
    }

    /// The environment of a clause of `inst`: its relation parameters bound to `W̄`.
    fn clause_env(&self, clause: &PureClause, inst: &Instance) -> Result<Env, String> {
        let rel = self.rel(&inst.0)?;
        let mut env = Env::default();
        for (&i, w) in rel.inputs.iter().zip(&inst.1) {
            let y = clause
                .params
                .get(i)
                .ok_or_else(|| format!("a clause of `{}` has too few parameters", inst.0))?;
            if !env.unify(&Term::Var(y.clone()), w) {
                return Ok(Env::failed());
            }
        }
        Ok(env)
    }

    /// The instances `root` uses, transitively, that are not kept yet: for each, the
    /// instances of the atoms of each clause in the order of the body, with the sign of
    /// the atom (a positive call, or a negated call or an aggregate).
    fn instances(&self, root: &Instance, kept: &Kept<Arc<Rows>>) -> Result<Graph, String> {
        let mut graph = Graph::new();
        let mut todo = vec![root.clone()];
        while let Some(inst) = todo.pop() {
            if graph.contains_key(&inst) || kept.contains(&inst.0, &inst.1) {
                continue;
            }
            let mut clauses = Vec::new();
            if let Body::Clauses(cs) = &self.rel(&inst.0)?.body {
                for clause in cs {
                    let env = self.clause_env(clause, &inst)?;
                    let mut atoms = Vec::new();
                    if !env.is_failed() {
                        for (q, positive) in atoms_of(&clause.body) {
                            let used = self.instance_of(q, &env)?;
                            todo.push(used.clone());
                            atoms.push((used, positive));
                        }
                    }
                    clauses.push(atoms);
                }
            }
            graph.insert(inst, clauses);
        }
        Ok(graph)
    }

    /// Computes the instances of one component, whose uses outside it are kept, and keeps
    /// them.
    fn compute(
        &self,
        component: &[Instance],
        graph: &Graph,
        kept: &mut Kept<Arc<Rows>>,
    ) -> Result<(), String> {
        let members: BTreeSet<&Instance> = component.iter().collect();
        // The clauses of the component, each with its atoms and the number of its positive
        // calls into the component.
        let mut plans: Vec<Plan<'_>> = Vec::new();
        for inst in component {
            match &self.rel(&inst.0)?.body {
                Body::Rows(rows) => {
                    kept.insert(inst.0.clone(), inst.1.clone(), rows.clone());
                }
                Body::Clauses(cs) => {
                    for (clause, atoms) in cs.iter().zip(&graph[inst]) {
                        let mut inner = Vec::with_capacity(atoms.len());
                        for (used, positive) in atoms {
                            let within = members.contains(used);
                            if within && !positive {
                                return Err(format!(
                                    "`{}` is used negatively or aggregated over within its own component: the program is not stratified",
                                    used.0
                                ));
                            }
                            inner.push(within);
                        }
                        let calls = inner.iter().filter(|within| **within).count();
                        plans.push(Plan { inst, clause, atoms: atoms.as_slice(), inner, calls });
                    }
                }
            }
        }
        let derived: Vec<&Instance> =
            component.iter().filter(|inst| !kept.contains(&inst.0, &inst.1)).collect();
        let mut full: BTreeMap<Instance, Rows> =
            derived.iter().map(|inst| ((*inst).clone(), Rows::new())).collect();
        let mut delta = full.clone();
        let mut first = true;
        loop {
            let mut added: BTreeMap<Instance, Rows> =
                derived.iter().map(|inst| ((*inst).clone(), Rows::new())).collect();
            for plan in &plans {
                // In the first round every clause is evaluated once; later, a clause is
                // evaluated once for each of its calls into the component, which reads the
                // rows the last round added. A clause without such calls is done.
                let variants: Vec<Option<usize>> =
                    if first { vec![None] } else { (0..plan.calls).map(Some).collect() };
                for restricted in variants {
                    let reading = Reading {
                        relations: self,
                        plan,
                        kept: &*kept,
                        full: &full,
                        delta: &delta,
                        restricted,
                    };
                    let mut env = self.clause_env(plan.clause, plan.inst)?;
                    if env.is_failed() {
                        continue;
                    }
                    let outputs = &self.rel(&plan.inst.0)?.outputs;
                    let mut found = |env: &Env| -> Result<(), String> {
                        let mut row = Vec::with_capacity(outputs.len());
                        for &i in outputs {
                            let v = env.value(&Term::Var(plan.clause.params[i].clone()));
                            if !v.is_ground() {
                                return Err(format!(
                                    "a clause of `{}` derives a non-ground atom: it is not well-moded",
                                    plan.inst.0
                                ));
                            }
                            row.push(v);
                        }
                        if !full[plan.inst].contains(&row) {
                            added.get_mut(plan.inst).expect("an instance of the component").insert(row);
                        }
                        Ok(())
                    };
                    reading.solve(&plan.clause.body, &mut env, 0, 0, &mut found)?;
                }
            }
            if added.values().all(Rows::is_empty) {
                break;
            }
            for (inst, rows) in &added {
                full.get_mut(inst).expect("an instance of the component").extend(rows.iter().cloned());
            }
            delta = added;
            first = false;
        }
        for ((p, vs), rows) in full {
            kept.insert(p, vs, Arc::new(rows));
        }
        Ok(())
    }
}

/// For each instance not yet kept: for each clause, the instances of its atoms and whether
/// each atom is a positive call.
type Graph = BTreeMap<Instance, Vec<Vec<(Instance, bool)>>>;

/// One clause of an instance of the component being computed.
struct Plan<'a> {
    inst: &'a Instance,
    clause: &'a PureClause,
    /// The instances of its atoms, in the order of the body.
    atoms: &'a [(Instance, bool)],
    /// Whether each atom reads the component itself.
    inner: Vec<bool>,
    /// The number of atoms that do.
    calls: usize,
}

/// The atoms of a body that name relation instances, in order, with their sign: calls
/// (positive), negated calls and the atoms of aggregates. Built-ins have no instances.
fn atoms_of(g: &Goal) -> Vec<(&Query, bool)> {
    let mut out = Vec::new();
    let mut g = g;
    loop {
        let (q, positive, rest) = match g {
            Goal::True => return out,
            Goal::Unify(_, _, rest) | Goal::Exists(_, _, rest) => {
                g = rest;
                continue;
            }
            Goal::Call(q, rest) => (q, true, rest),
            Goal::Not(q, rest) => (q, false, rest),
            Goal::Agg(a, rest) => (&a.atom, false, rest),
        };
        if builtin(q.pred.as_str()).is_none() {
            out.push((q, positive));
        }
        g = rest;
    }
}

/// Whether a type has no parameter and no unknown in it: the device codes a column by its
/// type (numbers for `int`, ranks otherwise), so the type must be known.
fn closed(t: &Ty) -> bool {
    match t {
        Ty::Param(..) | Ty::Meta(_) => false,
        Ty::Data(_, args) | Ty::Ch(_, args) => args.iter().all(closed),
        Ty::Fut(t) | Ty::Set(t) => closed(t),
        Ty::Int | Ty::Rat | Ty::Str => true,
    }
}

/// The type of every variable of a clause that has one: the parameters, by the signature,
/// the variables the body declares, and the tuple variables of its aggregates.
fn variable_types(clause: &PureClause, params: &[Ty]) -> BTreeMap<Var, Ty> {
    let mut types: BTreeMap<Var, Ty> = clause.params.iter().cloned().zip(params.iter().cloned()).collect();
    let mut g = &clause.body;
    loop {
        g = match g {
            Goal::True => return types,
            Goal::Exists(x, ty, rest) => {
                types.insert(x.clone(), ty.clone());
                rest
            }
            Goal::Agg(a, rest) => {
                types.extend(a.tuple.iter().cloned());
                rest
            }
            Goal::Unify(_, _, rest) | Goal::Call(_, rest) | Goal::Not(_, rest) => rest,
        };
    }
}

/// The call `member(t, S)` as a table.
struct Elements {
    /// The variables of the pattern `t`, in the order they first occur.
    vars: Vec<Term>,
    /// Their types.
    types: Vec<Ty>,
    /// The values they take in the elements of `S` that match `t`.
    rows: Vec<Vec<Term>>,
}

/// The call `member(t, S)` as a table ([`Elements`]). `S` must be a set value under `env`,
/// and `t` must have a variable.
fn elements(q: &Query, env: &Env, typed: &BTreeMap<Var, Ty>) -> Result<Elements, String> {
    let (pattern, set) = match q.args.as_slice() {
        [pattern, set] => (env.value(pattern), env.value(set)),
        _ => return Err("`member` takes two arguments".into()),
    };
    let Term::Set(members) = &set else {
        return Err(format!("`member` of `{set}`, which is no set value"));
    };
    let mut vars: Vec<Var> = Vec::new();
    fn collect(t: &Term, vars: &mut Vec<Var>) {
        match t {
            Term::Var(x) if !vars.contains(x) => vars.push(x.clone()),
            Term::Ctor(_, args) | Term::Tup(args) => args.iter().for_each(|a| collect(a, vars)),
            _ => {}
        }
    }
    collect(&pattern, &mut vars);
    if vars.is_empty() {
        return Err(format!("`member` by the pattern `{pattern}`, which has no variable"));
    }
    let types: Vec<Ty> = vars
        .iter()
        .map(|x| {
            typed
                .get(x)
                .cloned()
                .filter(closed)
                .ok_or_else(|| format!("the variable `{x}` has no closed type"))
        })
        .collect::<Result<_, _>>()?;
    let mut rows: BTreeSet<Vec<Term>> = BTreeSet::new();
    for element in members.iter() {
        let mut matched = Env::default();
        if matched.unify(&pattern, element) {
            rows.insert(vars.iter().map(|x| matched.value(&Term::Var(x.clone()))).collect());
        }
    }
    Ok(Elements { vars: vars.into_iter().map(Term::Var).collect(), types, rows: rows.into_iter().collect() })
}

/// The strongly connected components of the graph, each after the components it uses
/// (Tarjan's algorithm, which completes a component only after every component reachable
/// from it). Iterative, so a long chain of instances needs no deep stack.
fn components(graph: &Graph) -> Vec<Vec<Instance>> {
    let keys: Vec<&Instance> = graph.keys().collect();
    let index_of: BTreeMap<&Instance, usize> = keys.iter().enumerate().map(|(i, k)| (*k, i)).collect();
    let succ: Vec<Vec<usize>> = keys
        .iter()
        .map(|k| {
            let mut s: Vec<usize> =
                graph[*k].iter().flatten().filter_map(|(used, _)| index_of.get(used).copied()).collect();
            s.sort_unstable();
            s.dedup();
            s
        })
        .collect();
    const UNSEEN: usize = usize::MAX;
    let n = keys.len();
    let (mut index, mut low, mut on_stack) = (vec![UNSEEN; n], vec![0; n], vec![false; n]);
    let (mut stack, mut next, mut out) = (Vec::new(), 0, Vec::new());
    for root in 0..n {
        if index[root] != UNSEEN {
            continue;
        }
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on_stack[root] = true;
        let mut work: Vec<(usize, usize)> = vec![(root, 0)];
        while let Some(top) = work.len().checked_sub(1) {
            let (v, i) = work[top];
            if let Some(&w) = succ[v].get(i) {
                work[top].1 += 1;
                if index[w] == UNSEEN {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    work.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
            } else {
                work.pop();
                if let Some(&(u, _)) = work.last() {
                    low[u] = low[u].min(low[v]);
                }
                if low[v] == index[v] {
                    let mut component = Vec::new();
                    loop {
                        let w = stack.pop().expect("Tarjan's stack holds the component");
                        on_stack[w] = false;
                        component.push(keys[w].clone());
                        if w == v {
                            break;
                        }
                    }
                    out.push(component);
                }
            }
        }
    }
    out
}

/// The bindings of a clause's variables, as a stack: the most recent is last. A variable
/// bound to `None` is unbound from there on: the tuple variables of an aggregate, which
/// its atom binds afresh for each answer.
#[derive(Default)]
struct Env {
    bindings: Vec<(Var, Option<Term>)>,
    failed: bool,
}

impl Env {
    fn failed() -> Env {
        Env { bindings: Vec::new(), failed: true }
    }

    fn is_failed(&self) -> bool {
        self.failed
    }

    fn mark(&self) -> usize {
        self.bindings.len()
    }

    fn undo(&mut self, mark: usize) {
        self.bindings.truncate(mark);
    }

    fn lookup(&self, x: &Var) -> Option<&Term> {
        self.bindings.iter().rev().find(|(y, _)| y == x).and_then(|(_, t)| t.as_ref())
    }

    /// The term with the bindings applied everywhere in it.
    fn value(&self, t: &Term) -> Term {
        match t {
            Term::Var(x) => match self.lookup(x) {
                Some(bound) => self.value(bound),
                None => t.clone(),
            },
            Term::Ctor(c, args) if !t.is_ground() => {
                Term::Ctor(c.clone(), args.iter().map(|a| self.value(a)).collect())
            }
            Term::Tup(args) if !t.is_ground() => Term::Tup(args.iter().map(|a| self.value(a)).collect()),
            _ => t.clone(),
        }
    }

    fn unify(&mut self, a: &Term, b: &Term) -> bool {
        let (a, b) = (self.value(a), self.value(b));
        self.unify_values(&a, &b)
    }

    /// Unifies two terms with the bindings already applied.
    fn unify_values(&mut self, a: &Term, b: &Term) -> bool {
        match (a, b) {
            (Term::Var(x), Term::Var(y)) if x == y => true,
            (Term::Var(x), t) | (t, Term::Var(x)) => {
                if occurs(x, t) {
                    return false;
                }
                self.bindings.push((x.clone(), Some(t.clone())));
                true
            }
            (Term::Ctor(c, xs), Term::Ctor(d, ys)) if !(a.is_ground() && b.is_ground()) => {
                c == d && xs.len() == ys.len() && self.unify_all(xs, ys)
            }
            (Term::Tup(xs), Term::Tup(ys)) if !(a.is_ground() && b.is_ground()) => {
                xs.len() == ys.len() && self.unify_all(xs, ys)
            }
            _ => a == b,
        }
    }

    fn unify_all(&mut self, xs: &[Term], ys: &[Term]) -> bool {
        xs.iter().zip(ys).all(|(x, y)| {
            let (x, y) = (self.value(x), self.value(y));
            self.unify_values(&x, &y)
        })
    }
}

fn occurs(x: &Var, t: &Term) -> bool {
    match t {
        Term::Var(y) => x == y,
        Term::Ctor(_, args) | Term::Tup(args) => args.iter().any(|a| occurs(x, a)),
        _ => false,
    }
}

/// Where the atoms of one clause read their rows.
struct Reading<'a> {
    relations: &'a Relations,
    plan: &'a Plan<'a>,
    kept: &'a Kept<Arc<Rows>>,
    full: &'a BTreeMap<Instance, Rows>,
    delta: &'a BTreeMap<Instance, Rows>,
    /// Which of the clause's calls into the component reads `delta`; the others read
    /// `full`. `None`: all of them read `full`.
    restricted: Option<usize>,
}

impl Reading<'_> {
    /// The rows of the instance of the atom with the index `atom`; `inner` counts the
    /// calls into the component before it.
    fn rows(&self, atom: usize, inner: usize) -> Result<&Rows, String> {
        let (inst, _) = &self.plan.atoms[atom];
        let rows = if self.plan.inner[atom] {
            let source = if self.restricted == Some(inner) { self.delta } else { self.full };
            source.get(inst)
        } else {
            self.kept.get(&inst.0, &inst.1).map(Arc::as_ref)
        };
        rows.ok_or_else(|| format!("`{}` is used before its extension is computed", inst.0))
    }

    /// Every answer of the atom `q(ū)` under `env`, given to `each` with its bindings.
    /// `atom` is the index of the atom among the clause's atoms (it has one unless it is a
    /// built-in); `inner` counts the calls into the component before it.
    fn answers(
        &self,
        q: &Query,
        env: &mut Env,
        atom: usize,
        inner: usize,
        each: &mut dyn FnMut(&mut Env) -> Result<(), String>,
    ) -> Result<(), String> {
        if let Some(b) = builtin(q.pred.as_str()) {
            // A test, a computing built-in, or `member` of a relation parameter: its inputs
            // are values here, since the clause is well-moded.
            let mut ins = Vec::new();
            let mut outs = Vec::new();
            for ((m, _), a) in b.params.iter().zip(&q.args) {
                match m {
                    Mode::In => ins.push(env.value(a)),
                    Mode::Out => outs.push(a),
                }
            }
            if let Some(a) = ins.iter().find(|a| !a.is_ground()) {
                return Err(format!("`{}` is reached with the input `{a}` unbound: not well-moded", q.pred));
            }
            for w in b.completions(&ins)? {
                let mark = env.mark();
                if outs.len() == w.len() && outs.iter().zip(&w).all(|(a, v)| env.unify(a, v)) {
                    each(env)?;
                }
                env.undo(mark);
            }
            return Ok(());
        }
        let outputs = &self.relations.rel(&q.pred)?.outputs;
        for row in self.rows(atom, inner)? {
            let mark = env.mark();
            if outputs.len() == row.len() && outputs.iter().zip(row).all(|(&i, v)| env.unify(&q.args[i], v)) {
                each(env)?;
            }
            env.undo(mark);
        }
        Ok(())
    }

    /// Whether the atom `q(ū)`, whose arguments are values under `env`, holds.
    fn holds(&self, q: &Query, env: &Env, atom: usize) -> Result<bool, String> {
        let args: Vec<Term> = q.args.iter().map(|a| env.value(a)).collect();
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
        let outputs = &self.relations.rel(&q.pred)?.outputs;
        let row: Vec<Term> = outputs.iter().map(|&i| args[i].clone()).collect();
        Ok(self.rows(atom, 0)?.contains(&row))
    }

    /// The solutions of a clause body from `goal` on, each given to `found`. `atom`
    /// counts the clause's atoms passed so far, `inner` its calls into the component.
    fn solve(
        &self,
        goal: &Goal,
        env: &mut Env,
        atom: usize,
        inner: usize,
        found: &mut dyn FnMut(&Env) -> Result<(), String>,
    ) -> Result<(), String> {
        match goal {
            Goal::True => found(env),
            Goal::Exists(_, _, rest) => self.solve(rest, env, atom, inner, found),
            Goal::Unify(a, b, rest) => {
                let mark = env.mark();
                let result = if env.unify(a, b) { self.solve(rest, env, atom, inner, found) } else { Ok(()) };
                env.undo(mark);
                result
            }
            Goal::Call(q, rest) => {
                let own = builtin(q.pred.as_str()).is_none();
                let next_inner = inner + usize::from(own && self.plan.inner[atom]);
                let next_atom = atom + usize::from(own);
                self.answers(q, env, atom, inner, &mut |env| {
                    self.solve(rest, env, next_atom, next_inner, found)
                })
            }
            Goal::Not(q, rest) => {
                let own = builtin(q.pred.as_str()).is_none();
                if self.holds(q, env, atom)? {
                    Ok(())
                } else {
                    self.solve(rest, env, atom + usize::from(own), inner, found)
                }
            }
            Goal::Agg(a, rest) => {
                // S = { z̄γ' | γ' agrees with γ outside z̄ and the atom holds under it }: the
                // tuple variables are unbound inside the atom.
                let own = builtin(a.atom.pred.as_str()).is_none();
                let mark = env.mark();
                for (z, _) in &a.tuple {
                    env.bindings.push((z.clone(), None));
                }
                let mut tuples: BTreeSet<Vec<Term>> = BTreeSet::new();
                let collected = self.answers(&a.atom, env, atom, inner, &mut |env| {
                    let tuple: Vec<Term> =
                        a.tuple.iter().map(|(z, _)| env.value(&Term::Var(z.clone()))).collect();
                    if !tuple.iter().all(Term::is_ground) {
                        return Err(format!(
                            "an answer of `{}` leaves a tuple variable without a value (spec/ERRATA.md, E2)",
                            a.atom.pred
                        ));
                    }
                    tuples.insert(tuple);
                    Ok(())
                });
                env.undo(mark);
                collected?;
                let tuples: Vec<Vec<Term>> = tuples.into_iter().collect();
                let Some(v) = a.kind.apply(a.tuple.first().map(|(_, ty)| ty), &tuples)? else {
                    // `min` and `max` of no tuple have no value: the branch fails.
                    return Ok(());
                };
                let mark = env.mark();
                let result = if env.unify(&a.dest, &v) {
                    self.solve(rest, env, atom + usize::from(own), inner, found)
                } else {
                    Ok(())
                };
                env.undo(mark);
                result
            }
        }
    }
}
