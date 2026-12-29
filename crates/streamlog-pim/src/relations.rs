//! `ext(p)(V̄)` of specification v0.12 (§3.6) for the predicates that only v0.12 makes
//! GPU-eligible: relation positions, computed values, negated calls and aggregates.
//!
//! A query names a relation instance `p[V̄]`: the predicate with the set values at its
//! relation positions. The instances it uses are found from it, each clause with its
//! relation parameters bound; they fall into strongly connected components (Tarjan's
//! algorithm), which are computed in an order in which each comes after those it uses.
//! A component is computed semi-naively: in the first round every clause is evaluated once,
//! then once for each of its positive calls into the component, that call reading only the
//! rows the previous round added, until a round adds none. A call that knows the values of
//! some columns reads only the rows that have them ([`Indexes`]). A negated call and an aggregate
//! read completed components only; one that reads its own component is an error (the
//! checker's stratification excludes it). The extensions of every instance computed are
//! kept while the sets of their relation arguments are alive: while some task holds such a
//! set, a second query of the instance reads them, and an instance that another query used
//! is not computed again; once none does, they are released (`streamlog_delta::Kept`). An
//! instance is computed by the first task that asks, outside the lock of what is kept; a query
//! that needs it meanwhile waits for it, and every other one goes on.
//!
//! For an engine that computes instances on a device, the same instances are written as rules
//! ([`Relations::instance_rules`]); the engine keeps what it computed, in the same way.
//!
//! The reference machine computes the same sets by naive iteration
//! (`streamlog_psi::ext::ext_at`); this evaluator is written apart from it, sharing only
//! the built-ins and the aggregate functions of `streamlog-core`, so the tests can compare
//! the two.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Bound;
use std::rc::Rc;
use std::sync::Arc;
use streamlog_core::threads::in_parts;
use streamlog_core::{
    Action, AllKind, Ctor, Goal, MEMBER, Mode, PredKind, Proc, Program, PureClause, Query, Symbol, Term, Ty,
    Var, builtin,
};
use streamlog_delta::datalog::Rules;
use streamlog_delta::{Cache, InstanceRules};

/// A relation instance `q[W̄]`: a predicate and the set values at its relation positions,
/// in order (none for a table or a predicate without them).
pub use streamlog_delta::Instance;

/// `Rel(q[W̄])`: the tuples at the output positions, as a set. (The rows of a table, which the
/// program shares, are [`streamlog_core::Rows`].)
pub type Rows = BTreeSet<Vec<Term>>;

/// The predicates whose extensions a run may ask for, and the extensions computed so far.
pub struct Relations {
    preds: BTreeMap<Symbol, Rel>,
    /// The predicates whose instances several instances may use, or a query and an instance:
    /// what an engine keeps of them on its device can save it work ([`shared`]).
    shared: BTreeSet<Symbol>,
    kept: Cache<Arc<Rows>>,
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

    fn rules(
        &self,
        inst: &Instance,
        known: &mut dyn FnMut(&Instance) -> bool,
    ) -> Result<Option<InstanceRules>, String> {
        Ok(self.instance_rules(inst, known))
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
                        let rows = prog.tables.get(&q).into_iter().flat_map(|rows| rows.iter());
                        Body::Rows(Arc::new(rows.cloned().collect()))
                    }
                    PredKind::Pred => Body::Clauses(prog.clauses.get(&q).cloned().unwrap_or_default()),
                };
                let types = sig.params.iter().map(|(_, t)| t.clone()).collect();
                preds.insert(q, Rel { inputs, outputs, types, body });
            }
        }
        let shared = shared(&preds, &queried(prog));
        // What is computed on the CPU has no bound but the sets that are alive.
        Relations { preds, shared, kept: Cache::new(usize::MAX) }
    }

    /// The relation positions of `p`.
    pub fn inputs(&self, p: &Symbol) -> Option<&[usize]> {
        self.preds.get(p).map(|rel| rel.inputs.as_slice())
    }

    /// `ext(p)(V̄) = Rel(p[V̄])`: the tuples at the output positions of `p`. `vs` are the
    /// values at its relation positions.
    pub fn ext_at(&self, p: &Symbol, vs: &[Term]) -> Result<Arc<Rows>, String> {
        let root: Instance = (p.clone(), vs.to_vec());
        // The instances to be computed, and the rows of those they use that are there.
        let plan = || {
            let mut done: BTreeMap<Instance, Arc<Rows>> = BTreeMap::new();
            let graph = self.instances(&root, &mut |inst| {
                let rows = match self.preds.get(&inst.0) {
                    // A table is there from the start, and nobody has to wait for it.
                    Some(Rel { body: Body::Rows(rows), .. }) => Some(rows.clone()),
                    _ => self.kept.read(inst),
                };
                let there = rows.is_some();
                done.extend(rows.map(|rows| (inst.clone(), rows)));
                there
            })?;
            let makes = graph.keys().cloned().collect();
            Ok(((graph, done), makes))
        };
        self.kept.ask(&root, plan, |(graph, mut done), claim| {
            for component in components(&graph) {
                for (inst, rows) in self.compute(&component, &graph, &done)? {
                    claim.keep(&inst, rows.clone(), None);
                    done.insert(inst, rows);
                }
            }
            done.remove(&root).ok_or_else(|| format!("no extension was computed for `{p}`"))
        })
    }

    /// The number of relation instances whose extensions are kept.
    pub fn kept(&self) -> usize {
        self.kept.len()
    }

    /// An instance as rules that the bulk engine evaluates on a device, and which of the
    /// predicates of the rules are worth keeping. Every instance it uses, transitively, is a predicate of
    /// its own: `q#k` for an instance with relation positions, numbered in the order of the
    /// instances, while a table and a predicate without relation positions keep their
    /// names. Each clause of an instance is a rule, its relation parameters bound to the
    /// instance's sets and left out with the positions they stand at, and its equations
    /// solved as at load (`tabled`). A call of `member` of a set, negated or not, reads a
    /// table: the elements that match its pattern, by the pattern's variables. Calls that ask
    /// one set by the same pattern, whatever its variables are called, read one table.
    ///
    /// An instance that is `known`, because the engine keeps it, is given: the rules read it and
    /// say nothing of what it uses.
    ///
    /// `None` where the rules cannot say what the clauses do: a value that the device does
    /// not compute (the load leaves such predicates to the CPU too), a `member` of what is
    /// no set value or by a pattern without variables, a column whose type is not closed,
    /// or a clause that is not as the bulk engine takes it. [`Relations::ext_at`] computes
    /// the instance then, and reports what is wrong with it.
    pub fn instance_rules(
        &self,
        root: &Instance,
        known: &mut dyn FnMut(&Instance) -> bool,
    ) -> Option<InstanceRules> {
        let mut given: Vec<Instance> = Vec::new();
        let graph = self
            .instances(root, &mut |inst| {
                let there = self.shared.contains(&inst.0) && known(inst);
                given.extend(there.then(|| inst.clone()));
                there
            })
            .ok()?;
        self.translate(root, &graph, &given).ok()
    }

    fn translate(&self, root: &Instance, graph: &Graph, given: &[Instance]) -> Result<InstanceRules, String> {
        let names: BTreeMap<&Instance, Symbol> = graph
            .keys()
            .chain(given)
            .enumerate()
            .map(|(k, inst)| {
                let name =
                    if inst.1.is_empty() { inst.0.clone() } else { Symbol::new(&format!("{}#{k}", inst.0)) };
                (inst, name)
            })
            .collect();
        let mut rules = Rules::default();
        for inst in given {
            let rel = self.rel(&inst.0)?;
            let types: Vec<Ty> = rel.outputs.iter().map(|&i| rel.types[i].clone()).collect();
            rules.arity.insert(names[inst].clone(), types.len());
            rules.types.insert(names[inst].clone(), types);
            rules.given.insert(names[inst].clone());
        }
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
                    rules.tables.insert(name.clone(), rows.iter().cloned().collect::<Vec<_>>().into());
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
                        let (elements, vars) = Elements::of(q, &env, &typed)?;
                        let vars = vars.into_iter().map(Term::Var).collect();
                        if let Some((table, _)) = sets.iter().find(|(_, made)| made.same(&elements)) {
                            return Ok(Some((table.clone(), vars)));
                        }
                        let table = Symbol::new(&format!("{name}.{}", sets.len()));
                        sets.push((table.clone(), elements));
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
        for (table, elements) in sets {
            let rows = elements.rows();
            rules.arity.insert(table.clone(), elements.types.len());
            rules.types.insert(table.clone(), elements.types);
            rules.tables.insert(table, rows.into());
        }
        rules.check()?;
        let named = |inst: &Instance| (names[inst].clone(), inst.clone());
        let others = graph.keys().filter(|inst| *inst != root && self.shared.contains(&inst.0));
        let made = [root].into_iter().chain(others).map(named).collect();
        let at_load = names.iter().filter(|(inst, _)| inst.1.is_empty()).map(|(_, name)| name.clone());
        let at_load = at_load.collect();
        Ok(InstanceRules { rules, made, given: given.iter().map(named).collect(), at_load })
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

    /// The instances `root` uses, transitively, that are not `known`, itself among them: for
    /// each, the instances of the atoms of each clause in the order of the body, with the sign
    /// of the atom (a positive call, or a negated call or an aggregate). `known` is asked once
    /// about each other instance.
    fn instances(&self, root: &Instance, known: &mut dyn FnMut(&Instance) -> bool) -> Result<Graph, String> {
        let mut graph = Graph::new();
        let mut there: BTreeSet<Instance> = BTreeSet::new();
        let mut todo = vec![root.clone()];
        while let Some(inst) = todo.pop() {
            if graph.contains_key(&inst) || there.contains(&inst) {
                continue;
            }
            if inst != *root && known(&inst) {
                there.insert(inst);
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

    /// The rows of the instances of one component, whose uses outside it are `done`.
    fn compute(
        &self,
        component: &[Instance],
        graph: &Graph,
        done: &BTreeMap<Instance, Arc<Rows>>,
    ) -> Result<Vec<(Instance, Arc<Rows>)>, String> {
        let members: BTreeSet<&Instance> = component.iter().collect();
        // The clauses of the component, each with its atoms.
        let mut clauses = Vec::new();
        for inst in component {
            match &self.rel(&inst.0)?.body {
                // A table is a component of its own.
                Body::Rows(rows) => return Ok(vec![(inst.clone(), rows.clone())]),
                Body::Clauses(cs) => {
                    clauses.extend(cs.iter().zip(&graph[inst]).map(|(c, atoms)| (inst, c, atoms)))
                }
            }
        }
        let uses = || clauses.iter().flat_map(|(_, _, atoms)| atoms.iter());
        if let Some((used, _)) = uses().find(|(used, positive)| !positive && members.contains(used)) {
            return Err(format!(
                "`{}` is used negatively or aggregated over within its own component: the program is not stratified",
                used.0
            ));
        }
        // The relations the clauses read, by number: the component's own first, then the other
        // ones. An instance is found by comparing sets, so it is looked up here, once.
        let mut number: BTreeMap<&Instance, usize> =
            component.iter().enumerate().map(|(i, inst)| (inst, i)).collect();
        let mut others: Vec<Arc<Rows>> = Vec::new();
        for (used, _) in uses() {
            if !number.contains_key(used) {
                let rows = done
                    .get(used)
                    .ok_or_else(|| format!("`{}` is used before its extension is computed", used.0))?;
                number.insert(used, component.len() + others.len());
                others.push(rows.clone());
            }
        }
        let plans: Vec<Plan<'_>> = clauses
            .iter()
            .map(|&(inst, clause, atoms)| {
                let inner: Vec<bool> = atoms.iter().map(|(used, _)| members.contains(used)).collect();
                let calls = inner.iter().filter(|within| **within).count();
                let tables = atoms.iter().map(|(used, _)| number[used]).collect();
                Plan { inst, clause, target: number[inst], tables, inner, calls }
            })
            .collect();
        let empty = || vec![Rows::new(); component.len()];
        let (mut full, mut delta) = (empty(), empty());
        let indexes = RefCell::new(Indexes::default());
        let mut first = true;
        loop {
            let mut added = empty();
            for plan in &plans {
                // In the first round every clause is evaluated once; later, a clause is
                // evaluated once for each of its calls into the component, which reads the
                // rows the last round added. A clause without such calls is done.
                let variants: Vec<Option<usize>> =
                    if first { vec![None] } else { (0..plan.calls).map(Some).collect() };
                let outputs = &self.rel(&plan.inst.0)?.outputs;
                for restricted in variants {
                    let reading = Reading {
                        relations: self,
                        plan,
                        full: &full,
                        others: &others,
                        delta: &delta,
                        indexes: &indexes,
                        restricted,
                    };
                    let mut env = self.clause_env(plan.clause, plan.inst)?;
                    if env.is_failed() {
                        continue;
                    }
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
                        if !full[plan.target].contains(&row) {
                            added[plan.target].insert(row);
                        }
                        Ok(())
                    };
                    reading.solve(&plan.clause.body, &mut env, 0, 0, &mut found)?;
                }
            }
            if added.iter().all(Rows::is_empty) {
                break;
            }
            indexes.borrow_mut().grow(&added);
            for (rows, new) in full.iter_mut().zip(&added) {
                rows.extend(new.iter().cloned());
            }
            delta = added;
            first = false;
        }
        Ok(component.iter().cloned().zip(full.into_iter().map(Arc::new)).collect())
    }
}

/// The predicates that a `tabled all` or an `@gpu all` of the program queries.
fn queried(prog: &Program) -> BTreeSet<Symbol> {
    let mut found = BTreeSet::new();
    let mut todo: Vec<&Proc> = vec![&prog.main];
    todo.extend(prog.proc_clauses.values().flatten().map(|c| &c.body));
    while let Some(p) = todo.pop() {
        match p {
            Proc::Nil => {}
            Proc::Act(act, rest) => {
                if let Action::All(AllKind::Tabled | AllKind::Gpu, _, _, q) = act {
                    found.insert(q.pred.clone());
                }
                todo.push(rest);
            }
            Proc::If(_, a, b) | Proc::Par(a, b) | Proc::On(_, _, _, a, b) => todo.extend([&**a, &**b]),
            Proc::NewChan(_, _, _, rest) | Proc::NewFut(_, _, rest) | Proc::Exists(_, _, rest) => {
                todo.push(rest)
            }
        }
    }
    found
}

/// The predicates `q` of which an instance `q[W̄]`, once computed, may be needed again although
/// everything that used it is kept: those that a query asks, and those that several instances
/// use. Of the others, whose atoms outside their own clauses all stand in the clauses of one
/// predicate `r` and pass on all of its relation parameters, in one order, an instance serves
/// the one instance of `r` that has the same sets. Who asks for that one reads it and does not
/// come to `q`; so to keep `q[W̄]` beside it would only take room.
fn shared(preds: &BTreeMap<Symbol, Rel>, queried: &BTreeSet<Symbol>) -> BTreeSet<Symbol> {
    // Where each predicate is used: in which predicate's clauses, and of the relation parameters
    // there, by number, the one each of its relation arguments is (`None`: a value).
    type Use<'r> = (&'r Symbol, Vec<Option<usize>>);
    let mut uses: BTreeMap<&Symbol, BTreeSet<Use<'_>>> = BTreeMap::new();
    for (r, user) in preds {
        let Body::Clauses(clauses) = &user.body else { continue };
        for clause in clauses {
            for (q, _) in atoms_of(&clause.body) {
                let Some(used) = preds.get(&q.pred) else { continue };
                let parameter = |t: &Term| match t {
                    Term::Var(x) => user.inputs.iter().position(|i| clause.params.get(*i) == Some(x)),
                    _ => None,
                };
                let passed = used.inputs.iter().map(|i| q.args.get(*i).and_then(parameter)).collect();
                uses.entry(&q.pred).or_default().insert((r, passed));
            }
        }
    }
    let serves_one = |q: &Symbol| {
        // A recursive call on the same sets is a use by the instance itself.
        let own: Vec<Option<usize>> = (0..preds[q].inputs.len()).map(Some).collect();
        let mut others = uses.get(q).into_iter().flatten().filter(|(r, passed)| *r != q || *passed != own);
        match (others.next(), others.next()) {
            (Some((r, passed)), None) => {
                *r != q && (0..preds[*r].inputs.len()).all(|k| passed.contains(&Some(k)))
            }
            (None, _) => true,
            _ => false,
        }
    };
    preds.keys().filter(|q| queried.contains(*q) || !serves_one(q)).cloned().collect()
}

/// For each instance not yet kept: for each clause, the instances of its atoms and whether
/// each atom is a positive call.
type Graph = BTreeMap<Instance, Vec<Vec<(Instance, bool)>>>;

/// One clause of an instance of the component being computed.
struct Plan<'a> {
    inst: &'a Instance,
    clause: &'a PureClause,
    /// The number of the instance's own relation.
    target: usize,
    /// The numbers of the relations its atoms read, in the order of the body.
    tables: Vec<usize>,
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

/// The pattern of a call of `member`, its variables numbered as they first occur, from left to
/// right.
#[derive(PartialEq)]
enum Pattern {
    Var(usize),
    /// A part without variables.
    Value(Term),
    Ctor(Ctor, Vec<Pattern>),
    Tup(Vec<Pattern>),
}

impl Pattern {
    /// The pattern of a term; `vars` gets the variables that it does not have yet.
    fn of(t: &Term, vars: &mut Vec<Var>) -> Pattern {
        let mut all = |args: &[Term]| args.iter().map(|a| Pattern::of(a, vars)).collect();
        match t {
            _ if t.is_ground() => Pattern::Value(t.clone()),
            Term::Ctor(c, args) => Pattern::Ctor(c.clone(), all(args)),
            Term::Tup(args) => Pattern::Tup(all(args)),
            Term::Var(x) => Pattern::Var(vars.iter().position(|y| y == x).unwrap_or_else(|| {
                vars.push(x.clone());
                vars.len() - 1
            })),
            _ => Pattern::Value(t.clone()),
        }
    }

    /// Whether the value matches; `row` gets what the variables take in it. They come in the order
    /// of their numbers, so one that has no value yet is the next one.
    fn matches(&self, v: &Term, row: &mut Vec<Term>) -> bool {
        let mut all = |patterns: &[Pattern], args: &[Term]| {
            patterns.len() == args.len() && patterns.iter().zip(args).all(|(p, a)| p.matches(a, row))
        };
        match (self, v) {
            (Pattern::Ctor(c, patterns), Term::Ctor(d, args)) => c == d && all(patterns, args),
            (Pattern::Tup(patterns), Term::Tup(args)) => all(patterns, args),
            (Pattern::Var(k), _) => match row.get(*k) {
                Some(known) => known == v,
                None => {
                    row.push(v.clone());
                    true
                }
            },
            (Pattern::Value(t), _) => t == v,
            _ => false,
        }
    }
}

/// The call `member(t, S)` as a table: the values that the variables of `t` take in the elements
/// of `S` that match it.
struct Elements {
    set: Arc<[Term]>,
    pattern: Pattern,
    /// The types of the variables.
    types: Vec<Ty>,
}

impl Elements {
    /// The table of the call, and the variables whose values its columns are. `S` must be a set
    /// value under `env`, and `t` must have a variable.
    fn of(q: &Query, env: &Env, typed: &BTreeMap<Var, Ty>) -> Result<(Elements, Vec<Var>), String> {
        let (t, set) = match q.args.as_slice() {
            [t, set] => (env.value(t), env.value(set)),
            _ => return Err("`member` takes two arguments".into()),
        };
        let Term::Set(set) = &set else {
            return Err(format!("`member` of `{set}`, which is no set value"));
        };
        let mut vars: Vec<Var> = Vec::new();
        let pattern = Pattern::of(&t, &mut vars);
        if vars.is_empty() {
            return Err(format!("`member` by the pattern `{t}`, which has no variable"));
        }
        let type_of = |x: &Var| {
            let ty = typed.get(x).cloned().filter(closed);
            ty.ok_or_else(|| format!("the variable `{x}` has no closed type"))
        };
        let types: Vec<Ty> = vars.iter().map(type_of).collect::<Result<_, _>>()?;
        Ok((Elements { set: set.clone(), pattern, types }, vars))
    }

    /// Whether the two are the same table. Two sets that are equal and not one in memory count as
    /// different: to compare them would take as long as to go through one.
    fn same(&self, other: &Elements) -> bool {
        Arc::ptr_eq(&self.set, &other.set) && self.types == other.types && self.pattern == other.pattern
    }

    /// The rows. No two are equal: elements that differ and match the pattern differ at a variable.
    /// They ascend as the elements do, whose parts are compared from left to right too.
    fn rows(&self) -> Vec<Vec<Term>> {
        let found = in_parts(&self.set, |_, elements| {
            let mut rows = Vec::with_capacity(elements.len());
            for element in elements {
                let mut row = Vec::with_capacity(self.types.len());
                if self.pattern.matches(element, &mut row) {
                    rows.push(row);
                }
            }
            rows
        });
        let mut found = found.into_iter();
        let first = found.next().unwrap_or_default();
        found.fold(first, |mut all, rows| {
            all.extend(rows);
            all
        })
    }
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

    /// The value of a term whose variables all have one.
    fn known(&self, t: &Term) -> Option<Term> {
        match t {
            Term::Var(x) => self.known(self.lookup(x)?),
            _ if t.is_ground() => Some(t.clone()),
            Term::Ctor(c, args) => {
                Some(Term::Ctor(c.clone(), args.iter().map(|a| self.known(a)).collect::<Option<_>>()?))
            }
            Term::Tup(args) => Some(Term::Tup(args.iter().map(|a| self.known(a)).collect::<Option<_>>()?)),
            _ => Some(t.clone()),
        }
    }

    /// Unifies a term with a ground value, without writing the term out.
    fn matches(&mut self, a: &Term, v: &Term) -> bool {
        match (a, v) {
            (Term::Var(x), _) => match self.lookup(x).cloned() {
                Some(bound) => self.matches(&bound, v),
                None => {
                    self.bindings.push((x.clone(), Some(v.clone())));
                    true
                }
            },
            _ if a.is_ground() => a == v,
            (Term::Ctor(c, xs), Term::Ctor(d, ys)) => {
                c == d && xs.len() == ys.len() && xs.iter().zip(ys.iter()).all(|(x, y)| self.matches(x, y))
            }
            (Term::Tup(xs), Term::Tup(ys)) => {
                xs.len() == ys.len() && xs.iter().zip(ys.iter()).all(|(x, y)| self.matches(x, y))
            }
            _ => false,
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

/// The rows of a relation by the values in some of their columns.
type Index = BTreeMap<Vec<Term>, Vec<Vec<Term>>>;

/// The indexes made so far, by the number of the relation and the columns, ascending. Each is
/// made when a call first reads its relation with values in these columns and none in the
/// first; the rows with given values in the first columns are next to each other in the
/// relation itself.
#[derive(Default)]
struct Indexes {
    whole: BTreeMap<(usize, Vec<usize>), Rc<Index>>,
    /// Those of the rows the last round added.
    delta: BTreeMap<(usize, Vec<usize>), Rc<Index>>,
}

fn enter<'a>(index: &mut Index, columns: &[usize], rows: impl IntoIterator<Item = &'a Vec<Term>>) {
    for row in rows {
        let key = columns.iter().map(|c| row[*c].clone()).collect();
        index.entry(key).or_default().push(row.clone());
    }
}

impl Indexes {
    /// The round is over, and has added these rows to the component's own relations.
    fn grow(&mut self, added: &[Rows]) {
        self.delta.clear();
        for ((table, columns), index) in &mut self.whole {
            if let Some(rows) = added.get(*table) {
                enter(Rc::make_mut(index), columns, rows);
            }
        }
    }
}

/// Where the atoms of one clause read their rows.
struct Reading<'a> {
    relations: &'a Relations,
    plan: &'a Plan<'a>,
    /// The component's own relations, which have the first numbers, as the round found them.
    full: &'a [Rows],
    /// The complete relations, which have the numbers after them.
    others: &'a [Arc<Rows>],
    /// The rows that the last round added to the component's own.
    delta: &'a [Rows],
    indexes: &'a RefCell<Indexes>,
    /// Which of the clause's calls into the component reads `delta`; the others read
    /// `full`. `None`: all of them read `full`.
    restricted: Option<usize>,
}

impl Reading<'_> {
    /// The rows that the atom with the index `atom` reads, the number of their relation, and
    /// whether they are those of the last round; `inner` counts the calls into the
    /// component before it.
    fn rows(&self, atom: usize, inner: usize) -> (&Rows, usize, bool) {
        let table = self.plan.tables[atom];
        if self.plan.inner[atom] && self.restricted == Some(inner) {
            return (&self.delta[table], table, true);
        }
        match table.checked_sub(self.full.len()) {
            None => (&self.full[table], table, false),
            Some(other) => (&self.others[other], table, false),
        }
    }

    /// The index of the relation `table` on the columns, made if it is not there.
    fn index(&self, rows: &Rows, table: usize, new: bool, columns: &[usize]) -> Rc<Index> {
        let mut indexes = self.indexes.borrow_mut();
        let of = if new { &mut indexes.delta } else { &mut indexes.whole };
        let index = of.entry((table, columns.to_vec())).or_insert_with(|| {
            let mut index = Index::new();
            enter(&mut index, columns, rows);
            Rc::new(index)
        });
        index.clone()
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
                if outs.len() == w.len() && outs.iter().zip(&w).all(|(a, v)| env.matches(a, v)) {
                    each(env)?;
                }
                env.undo(mark);
            }
            return Ok(());
        }
        // The columns whose values are known, and the values; the others are unified row by row.
        let outputs = &self.relations.rel(&q.pred)?.outputs;
        let (mut columns, mut key, mut open) = (Vec::new(), Vec::new(), Vec::new());
        for (k, &i) in outputs.iter().enumerate() {
            match env.known(&q.args[i]) {
                Some(v) => {
                    columns.push(k);
                    key.push(v);
                }
                None => open.push((k, &q.args[i])),
            }
        }
        let (rows, table, new) = self.rows(atom, inner);
        let mut matched = |row: &Vec<Term>| -> Result<(), String> {
            let mark = env.mark();
            if open.iter().all(|(k, a)| env.matches(a, &row[*k])) {
                each(env)?;
            }
            env.undo(mark);
            Ok(())
        };
        if columns.iter().enumerate().all(|(k, c)| k == *c) {
            // Values in the first columns, or in none: the rows that begin with them.
            let from = (Bound::Included(&key[..]), Bound::Unbounded);
            rows.range::<[Term], _>(from).take_while(|row| row.starts_with(&key)).try_for_each(&mut matched)
        } else {
            let index = self.index(rows, table, new, &columns);
            index.get(&key).into_iter().flatten().try_for_each(&mut matched)
        }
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
        Ok(self.rows(atom, 0).0.contains(&row))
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

#[cfg(test)]
mod tests {
    use super::*;
    use streamlog_delta::conformance::Rng;
    use streamlog_delta::tuple_cmp;

    fn x(k: u32) -> Var {
        Var::new("X", k)
    }

    /// A value, or a pattern if it may have variables, of numbers, strings, pairs and lists of them. Its
    /// shape depends on `rng` alone, so that some values match some patterns.
    fn term(rng: &mut Rng, depth: usize, variables: bool) -> Term {
        match rng.below(if depth == 0 { 3 } else { 6 }) {
            0 if variables => Term::Var(x(rng.below(3) as u32)),
            0 | 1 => Term::int(rng.below(3) as i64),
            2 => Term::Str(["a", "b"][rng.below(2)].into()),
            k => {
                let args = (0..2).map(|_| term(rng, depth - 1, variables)).collect();
                let ctor = |name, idx| Ctor { name: Symbol::new(name), idx };
                match k {
                    3 => Term::Tup(args),
                    4 => Term::Ctor(ctor("pair", 0), args),
                    _ => Term::Ctor(ctor("other", 1), args),
                }
            }
        }
    }

    /// The rows of a call of `member` are the values that unification gives the variables of its
    /// pattern, element by element; each comes once, and they ascend.
    #[test]
    fn a_set_becomes_the_rows_that_unification_gives() {
        let rng = &mut Rng::new(13);
        let mut matched = 0;
        for case in 0..4000 {
            let pattern = term(rng, 2, true);
            // More elements of the shape of the pattern than there would be by chance.
            let like = |rng: &mut Rng| {
                let mut env = Env::default();
                (0..3).for_each(|k| {
                    env.bindings.push((x(k), Some(term(rng, 1, false))));
                });
                env.value(&pattern)
            };
            let elements =
                (0..rng.below(12)).map(|_| if rng.chance(50) { like(rng) } else { term(rng, 2, false) });
            let set = Term::set(elements.collect());
            let Term::Set(elements) = &set else { unreachable!() };
            let env = Env::default();
            let typed = (0..3).map(|k| (x(k), Ty::Int)).collect();
            let q = Query::new(MEMBER, vec![pattern.clone(), set.clone()]);
            let Ok((of, vars)) = Elements::of(&q, &env, &typed) else {
                assert!(pattern.is_ground(), "case {case}: {pattern}");
                continue;
            };
            let mut expected: Vec<Vec<Term>> = Vec::new();
            for element in elements.iter() {
                let mut env = Env::default();
                if env.unify(&pattern, element) {
                    expected.push(vars.iter().map(|x| env.value(&Term::Var(x.clone()))).collect());
                }
            }
            expected.sort_by(|a, b| tuple_cmp(a, b));
            expected.dedup();
            matched += usize::from(expected.len() > 1);
            assert_eq!(of.rows(), expected, "case {case}: `{pattern}` in {set}");
        }
        assert!(matched > 400, "{matched}");
    }
}
