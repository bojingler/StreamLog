//! The compiled form of a program.
//!
//! Terms, goals and process nodes live in arenas and refer to one another by index. Every
//! variable and every bound name of a clause is a *slot* of the clause's frame; a frame is
//! a run of cells in the store of the task that executes the clause (`store.rs`). Code is
//! immutable and shared by all workers. A term of the code means nothing by itself: it is
//! read together with the base of a frame.

use std::collections::{BTreeMap, HashMap};
use std::sync::{Arc, OnceLock};
use streamlog_core::{
    Action, Actual, AggKind, AllKind, Builtin, Cap, Ctor, DataDecl, Goal, Mode, Name, ParamTy, PredKind,
    Proc, Program, Query, Rows, Symbol, TaskId, Term, Ty, Var, builtin, is_builtin_symbol,
};

use crate::relations::Relations;
use streamlog_delta::{
    Answer, ColumnEngine, Computed, Cores, Cpu, Engine, Extensions, Request, RowEngine, Tuples,
};

pub type TermId = u32;
pub type GoalId = u32;
pub type NodeId = u32;
pub type PredIx = u32;
pub type ProcIx = u32;

/// The goal `0`.
pub const TRUE: GoalId = 0;
/// The process `0`.
pub const NIL: NodeId = 0;

/// A term of the code.
#[derive(Debug)]
pub enum CTerm {
    /// The variable or bound name in this slot of the frame.
    Slot(u32),
    /// A term in which no variable and no bound name occurs, and which is not a constructor
    /// with arguments (a constant, number, string, set, free name or tuple). It is the same
    /// in every frame.
    Ground(Term),
    /// A constructor with at least one argument that is not ground.
    Ctor(Ctor, Vec<TermId>),
    /// A constructor with arguments in which no variable and no bound name occurs. Its
    /// arguments are `Ground` or `Closed` terms of their own, so that a variable can be bound
    /// to any part of it as a cell of the code, without copying the part. It is the same in
    /// every frame.
    Closed(Ctor, Vec<TermId>),
}

/// The slots that a term of the code reads, or a goal with what follows it in its body: the least
/// and the greatest. The collection of a search (`frames`) keeps the cells between them together.
#[derive(Clone, Copy, Debug)]
pub struct Slots {
    pub first: u32,
    pub last: u32,
}

impl Slots {
    const NONE: Slots = Slots { first: u32::MAX, last: 0 };

    pub fn is_empty(self) -> bool {
        self.first > self.last
    }

    /// The cells of these slots in the frame at `base`, those from `from` on.
    pub fn cells(self, base: u32, from: u32) -> std::ops::Range<u32> {
        if self.is_empty() {
            return from..from;
        }
        let first = base.wrapping_add(self.first);
        first.max(from)..first + (self.last - self.first) + 1
    }

    fn and(self, other: Slots) -> Slots {
        Slots { first: self.first.min(other.first), last: self.last.max(other.last) }
    }
}

/// A pure goal. `∃` binders have no node: their variables are slots, unbound at first.
#[derive(Debug)]
pub enum CGoal {
    True,
    /// `t = u . G`, and how to take a term apart by it, if it is an equation for that.
    Unify(TermId, TermId, GoalId, Option<Box<Pattern>>),
    Call(PredIx, Vec<TermId>, GoalId),
    /// `b(ū) . G` for a built-in `b` (§1.8), its arguments in the order of its schema.
    Builtin(&'static Builtin, Vec<TermId>, GoalId),
    /// `¬p(ū) . G` (v0.12): the call `p(ū)` as a goal that ends in [`ANSWERED`], and `G`.
    Not(GoalId, GoalId),
    /// `(t = agg{z̄:τ̄ | p(ū)}) . G` (v0.12): the aggregate in [`Code::aggs`], and `G`.
    Agg(u32, GoalId),
    /// The end of the search of a negated call or of an aggregate's atom: an answer of it.
    Answered,
}

/// An equation between a variable and a constructor, as a pattern in the head of a clause makes one.
/// When the variable is bound to a term with this constructor, its parts are taken one by one.
#[derive(Debug)]
pub struct Pattern {
    /// The slot of the variable, and the other side.
    pub slot: u32,
    pub term: TermId,
    pub ctor: Ctor,
    pub parts: Vec<Part>,
}

/// An argument of the constructor of a [`Pattern`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Part {
    /// A variable that occurs nowhere before in the body, nor a second time in the equation: its
    /// slot is unbound, and nothing refers to it. So it takes what stands there, without a check
    /// whether it occurs in it.
    First(u32),
    /// Any other term, to be unified with what stands there.
    Term(TermId),
}

/// The goal [`CGoal::Answered`].
pub const ANSWERED: GoalId = 1;

/// An aggregate `(t = agg{z̄:τ̄ | p(ū)})` (v0.12, §1.4).
#[derive(Debug)]
pub struct AggCode {
    pub kind: AggKind,
    /// The type of the first component of the tuple, which decides the addition of `sum`.
    pub ty: Option<Ty>,
    /// The destination `t`.
    pub dest: TermId,
    /// The slots of the tuple `z̄`, in the frame of the clause.
    pub tuple: Vec<u32>,
    /// The atom `p(ū)` as a goal that ends in [`ANSWERED`].
    pub atom: GoalId,
}

/// A write-capability position.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum CCap {
    /// `φ!` for the future whose name is in this slot.
    OfFuture(u32),
    /// A promise variable: the slot holds the capability.
    Slot(u32),
}

#[derive(Clone, Copy, Debug)]
pub enum CActual {
    Term(TermId),
    Cap(CCap),
}

/// A node of a process.
#[derive(Debug)]
pub enum CProc {
    Nil,
    /// `(∃x:τ) P`. The variable is a slot, unbound at first, so the step does nothing; it
    /// is kept as a step because the controlled harness can tell where a task stands.
    Exists(NodeId),
    /// `k⟨t ; w̄⟩ . P`: the channel or its send end, the message, the capabilities it carries
    /// (none before v0.13).
    Send(TermId, TermId, Vec<CCap>, NodeId),
    /// `k(x ; ȳ) . P`: the channel or its receive end, the slot of `x`, the slots of the
    /// promise variables `ȳ` (none before v0.13).
    Recv(TermId, u32, Vec<u32>, NodeId),
    Unify(TermId, TermId, NodeId),
    Bind(CCap, TermId, NodeId),
    /// `wait k(x) . P`: the future, the slot of `x`.
    Wait(TermId, u32, NodeId),
    Call(ProcIx, Vec<CActual>, NodeId),
    Spawn(ProcIx, Vec<CActual>, NodeId),
    /// `group w q(ē) . P` (v0.13): the capability the new group resolves, the call, `P`.
    Group(CCap, ProcIx, Vec<CActual>, NodeId),
    /// `on k(x ; ȳ) then P else Q` (v0.13): the channel or its receive end, the slot of `x`,
    /// the slots of `ȳ`, `P` and `Q`.
    On {
        chan: TermId,
        slot: u32,
        caps: Vec<u32>,
        then: NodeId,
        otherwise: NodeId,
    },
    /// `once q . P`: the query as the goal `q . 0`.
    Once(GoalId, NodeId),
    /// `d = OP(t : q) . P`
    All {
        kind: AllKind,
        dest: TermId,
        template: TermId,
        query: GoalId,
        next: NodeId,
    },
    /// `if q then P else Q`
    If(GoalId, NodeId, NodeId),
    /// `P | Q`, with the free write capabilities of `P` (§3.3, `fwc`).
    Par {
        left: NodeId,
        right: NodeId,
        left_caps: Vec<CCap>,
    },
    /// `(νc:μ, κ) P`: the slot of `c`; its ends `c⁺` and `c⁻` (v0.13) are the next two slots.
    NewChan {
        slot: u32,
        capacity: u32,
        base: Symbol,
        next: NodeId,
    },
    NewFut {
        slot: u32,
        base: Symbol,
        next: NodeId,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ParamKind {
    In,
    Out,
    Prom,
}

/// A procedure: its parameters are the slots `0..params.len()` of its frame.
#[derive(Debug)]
pub struct ProcCode {
    pub name: Symbol,
    pub params: Vec<ParamKind>,
    pub slots: u32,
    pub body: NodeId,
    /// The nodes of the body: from the first index up to, not including, the second.
    pub nodes: (NodeId, NodeId),
}

/// A pure clause: its parameters are the first slots of its frame.
#[derive(Debug)]
pub struct ClauseCode {
    pub slots: u32,
    pub body: GoalId,
    /// When the body begins with an equation between a parameter and a term with a
    /// constructor: the position of the parameter and the constructor. A call whose
    /// argument there has another constructor would fail at that equation, so the engine
    /// does not try the clause (`engine`, `may_match`).
    pub guard: Option<(u32, Ctor)>,
}

#[derive(Debug)]
pub enum PredBody {
    /// Handwritten clauses in textual order.
    Clauses(Vec<ClauseCode>),
    /// The rows of a table, ascending in `≺`.
    Rows(Rows),
}

#[derive(Debug)]
pub struct PredCode {
    pub name: Symbol,
    pub arity: u32,
    pub body: PredBody,
    /// `ext(p)`, ascending in `≺`, if the predicate is GPU-eligible (§3.6).
    pub ext: Option<Tuples>,
}

#[derive(Debug)]
pub struct Code {
    pub terms: Vec<CTerm>,
    pub goals: Vec<CGoal>,
    /// The aggregates, which [`CGoal::Agg`] refers to by index.
    pub aggs: Vec<AggCode>,
    pub nodes: Vec<CProc>,
    pub preds: Vec<PredCode>,
    pub procs: Vec<ProcCode>,
    /// The initial process and the size of its frame.
    pub main: NodeId,
    pub main_slots: u32,
    /// The environment channels with their payload types, in declaration order.
    pub ext: Vec<(Symbol, Ty)>,
    pub ext_index: BTreeMap<Symbol, u32>,
    /// The data types, for checking the values the environment supplies.
    pub datas: Vec<DataDecl>,
    /// The task identity that every runtime name carries (names are numbered globally).
    pub root: TaskId,
    /// The engine for `@gpu all` on the `cpu` device, built when it is first needed.
    engine: OnceLock<Arc<dyn Engine>>,
    /// The predicates that only specification v0.12 makes GPU-eligible, if a `tabled all`
    /// or an `@gpu all` queries one: their extensions are computed when a query asks, at
    /// the values of its relation positions, and kept (`relations`). The bulk engine reads
    /// the instances of those that have no extension at load from here.
    pub relations: Option<Arc<Relations>>,
    /// For every node, the slots of its frame that the node or a node after it in its body
    /// reads: the live slots (v0.13). The process of a task holds a name exactly if a live
    /// slot of one of its frames holds it, so the runtime knows which ends a task holds
    /// (`Task::holdings`). Ascending, without repetitions.
    pub live: Vec<Vec<u32>>,
    /// The slots that each term and each goal reads.
    pub term_slots: Vec<Slots>,
    pub goal_slots: Vec<Slots>,
    /// Whether runs keep the books of who holds which names (`crate::holders`): the program
    /// uses ends or capabilities in messages (`Program::v013_channel_feature`).
    pub tracking: bool,
}

/// See [`Code::stand_in`].
struct StandIn(Arc<Code>);

impl Engine for StandIn {
    fn device(&self) -> &str {
        self.0.on_cpu().device()
    }

    fn evaluate(&self, batch: &[Request]) -> Result<Vec<Answer>, String> {
        self.0.on_cpu().evaluate(batch)
    }

    fn instances_computed(&self) -> Computed {
        self.0.engine.get().map(|engine| engine.instances_computed()).unwrap_or_default()
    }
}

/// See [`Code::default_engine`].
struct OnCores {
    code: Arc<Code>,
    /// `None`: the relations cannot be laid out as columns of 32-bit codes.
    engine: OnceLock<Option<ColumnEngine<Cores>>>,
}

impl Engine for OnCores {
    fn device(&self) -> &str {
        "cores"
    }

    fn evaluate(&self, batch: &[Request]) -> Result<Vec<Answer>, String> {
        self.evaluate_on(batch).1
    }

    fn evaluate_on(&self, batch: &[Request]) -> (String, Result<Vec<Answer>, String>) {
        let engine = self.engine.get_or_init(|| {
            let engine = ColumnEngine::new(Cores::new(), &self.code.extensions()).ok()?;
            Some(engine.with_instances(self.code.instances()).computing_instances())
        });
        if let Some(engine) = engine {
            match engine.evaluate(batch) {
                Err(why) if streamlog_delta::engine::is_a_limit(&why) => {}
                answers => return (engine.device().to_string(), answers),
            }
        }
        self.code.on_cpu().evaluate_on(batch)
    }

    fn instances_computed(&self) -> Computed {
        self.engine.get().and_then(Option::as_ref).map(|e| e.instances_computed()).unwrap_or_default()
    }
}

impl Code {
    pub fn term(&self, id: TermId) -> &CTerm {
        &self.terms[id as usize]
    }
    pub fn goal(&self, id: GoalId) -> &CGoal {
        &self.goals[id as usize]
    }
    pub fn node(&self, id: NodeId) -> &CProc {
        &self.nodes[id as usize]
    }
    pub fn pred(&self, ix: PredIx) -> &PredCode {
        &self.preds[ix as usize]
    }
    pub fn proc(&self, ix: ProcIx) -> &ProcCode {
        &self.procs[ix as usize]
    }

    /// `ext(p)` for every GPU-eligible predicate, by name.
    pub fn extensions(&self) -> Extensions {
        self.preds.iter().filter_map(|p| Some((p.name.clone(), p.ext.clone()?))).collect()
    }

    /// The engine that evaluates the batches of a run whose [`Config`](crate::Config) names none: on
    /// every core of the CPU, the device `cores`, relation instances included. It is made when it gets
    /// its first batch. What is beyond the 32 bits of a device's columns goes to
    /// [`Code::bulk_engine`] without a diagnostic, since nobody asked for a device.
    pub fn default_engine(self: &Arc<Code>) -> Arc<dyn Engine> {
        Arc::new(OnCores { code: self.clone(), engine: OnceLock::new() })
    }

    /// The engine that evaluates the batches of this program on the `cpu` device: the one that
    /// takes over a batch on which another device fails. If the
    /// relations cannot be laid out as columns of 32-bit codes, the engine over rows of
    /// terms stands in; the batch record names it `rows`.
    pub fn bulk_engine(&self) -> Arc<dyn Engine> {
        self.on_cpu().clone()
    }

    /// [`Code::bulk_engine`], to stand in for the engine of a device: it is made when it gets its
    /// first batch. It has a copy of all relations, which a run without a failure can do without.
    pub fn stand_in(self: &Arc<Code>) -> Arc<dyn Engine> {
        Arc::new(StandIn(self.clone()))
    }

    #[cfg(all(test, not(loom)))]
    pub(crate) fn stand_in_made(&self) -> bool {
        self.engine.get().is_some()
    }

    fn on_cpu(&self) -> &Arc<dyn Engine> {
        self.engine.get_or_init(|| {
            let ext = self.extensions();
            match ColumnEngine::new(Cpu, &ext) {
                Ok(engine) => Arc::new(engine.with_instances(self.instances())),
                Err(_) => Arc::new(RowEngine::new(ext).with_instances(self.instances())),
            }
        })
    }

    /// The relation instances that `@gpu all` requests may name (specification v0.12,
    /// §3.6), for an engine: none if no bulk query of the program needs them.
    pub fn instances(&self) -> Option<Arc<dyn streamlog_delta::Instances>> {
        self.relations.clone().map(|r| r as Arc<dyn streamlog_delta::Instances>)
    }

    /// The procedure in whose body the node lies; `None` for the initial process and for
    /// the process `0`, which every body shares.
    pub fn procedure_of(&self, node: NodeId) -> Option<&Symbol> {
        self.procs.iter().find(|q| q.nodes.0 <= node && node < q.nodes.1).map(|q| &q.name)
    }

    /// What the head of the process at the node is, in words, for diagnostics.
    pub fn describe(&self, node: NodeId) -> String {
        let what = match self.node(node) {
            CProc::Nil => "the end of its process",
            CProc::Exists(_) => "an `∃` binder",
            CProc::Send(..) => "a send",
            CProc::Recv(..) => "a receive",
            CProc::Unify(..) => "an equation",
            CProc::Bind(..) => "a bind",
            CProc::Wait(..) => "a `wait`",
            CProc::Call(..) => "a call",
            CProc::Spawn(..) => "a `spawn`",
            CProc::Group(..) => "a `group`",
            CProc::On { .. } => "an `on`",
            CProc::Once(..) => "a `once`",
            CProc::All { kind: AllKind::Dfs, .. } => "an `all`",
            CProc::All { kind: AllKind::Tabled, .. } => "a `tabled all`",
            CProc::All { kind: AllKind::Gpu, .. } => "a `@gpu all`",
            CProc::If(..) => "an `if`",
            CProc::Par { .. } => "a composition `|`",
            CProc::NewChan { .. } | CProc::NewFut { .. } => "a `ν` binder",
        };
        match self.procedure_of(node) {
            Some(q) => format!("{what} in `{q}`"),
            None => format!("{what} in the initial process"),
        }
    }

    /// `·;· ⊢ v : τ` for a value the environment supplies (§3.2): a name-free value of the
    /// type. Channel and future types have no such values.
    /// A value may be deeper than the thread's stack, so this does not recurse.
    pub fn has_type(&self, v: &Term, ty: &Ty) -> bool {
        let mut stack = vec![(v, ty.clone())];
        while let Some((v, ty)) = stack.pop() {
            match (v, &ty) {
                // The integers are among the rationals (§1.2).
                (Term::Int(_), Ty::Int | Ty::Rat) | (Term::Rat(_), Ty::Rat) | (Term::Str(_), Ty::Str) => {}
                (Term::Set(elems), Ty::Set(elem)) => {
                    stack.extend(elems.iter().map(|e| (e, (**elem).clone())))
                }
                (Term::Ctor(c, args), Ty::Data(d, targs)) => {
                    let decl = self.datas.iter().find(|decl| &decl.name == d);
                    let alt = decl.and_then(|decl| decl.alts.get(c.idx as usize).map(|alt| (decl, alt)));
                    match alt {
                        Some((decl, (name, tys))) if name == &c.name && tys.len() == args.len() => {
                            // The constructor argument types at this instance (§1.9).
                            let sigma = decl.sigma(targs);
                            stack.extend(args.iter().zip(tys.iter().map(|t| t.instantiate(&sigma))));
                        }
                        _ => return false,
                    }
                }
                _ => return false,
            }
        }
        true
    }
}

/// The slots of one clause, or of the initial process.
#[derive(Default)]
struct Scope {
    vars: HashMap<Var, u32>,
    names: HashMap<(Symbol, u32), u32>,
    slots: u32,
    /// How often each variable that a pure body binds has occurred in it so far, by its slot.
    read: HashMap<u32, u32>,
    /// The terms with arguments of its equations so far. An output pattern stands in two of them
    /// (`docs/syntax.md`, *Patterns and clause sets*): as one term of the code, it is found to be the
    /// same at one look.
    built: HashMap<Term, TermId>,
}

struct Compiler<'p> {
    prog: &'p Program,
    code: Code,
    pred_ix: BTreeMap<Symbol, PredIx>,
    proc_ix: BTreeMap<Symbol, ProcIx>,
    scope: Scope,
}

/// No variable and no bound name occurs in the term.
fn closed(t: &Term) -> bool {
    match t {
        Term::Var(_) | Term::Name(Name::Bound(..)) => false,
        Term::Int(_) | Term::Rat(_) | Term::Str(_) | Term::Set(_) | Term::Name(_) => true,
        // An end of a channel bound by `ν` (v0.13): refused at load until PIM runs it.
        Term::End(..) => false,
        Term::Ctor(_, args) | Term::Tup(args) => args.iter().all(closed),
        // Ascriptions are removed before a program runs (§1.3).
        Term::Asc(b) => closed(&b.0),
    }
}

impl Compiler<'_> {
    /// See [`ClauseCode::guard`]. The parameters are the first `params` slots.
    fn guard(&self, body: GoalId, params: u32) -> Option<(u32, Ctor)> {
        let CGoal::Unify(a, b, ..) = self.code.goal(body) else { return None };
        let ctor = |t: TermId| match self.code.term(t) {
            CTerm::Ground(Term::Ctor(c, _)) | CTerm::Ctor(c, _) | CTerm::Closed(c, _) => Some(c.clone()),
            _ => None,
        };
        let param = |t: TermId| match self.code.term(t) {
            CTerm::Slot(s) if *s < params => Some(*s),
            _ => None,
        };
        param(*a).zip(ctor(*b)).or_else(|| param(*b).zip(ctor(*a)))
    }

    /// Counts how often the variables of the body occur in these terms, the next ones to be read when
    /// the body runs. (The code is not built in that order.)
    fn reads<'t>(&mut self, terms: impl IntoIterator<Item = &'t Term>) {
        let mut todo: Vec<&Term> = terms.into_iter().collect();
        while let Some(t) = todo.pop() {
            match t {
                Term::Var(x) => {
                    let slot = self.scope.vars.get(x);
                    if let Some(n) = slot.and_then(|slot| self.scope.read.get_mut(slot)) {
                        *n += 1;
                    }
                }
                Term::Ctor(_, args) | Term::Tup(args) => todo.extend(args),
                _ => {}
            }
        }
    }

    /// A side of an equation of a pure body.
    fn side(&mut self, t: &Term) -> Result<TermId, String> {
        if !matches!(t, Term::Ctor(_, args) if !args.is_empty()) {
            return self.term(t);
        }
        if let Some(id) = self.scope.built.get(t) {
            return Ok(*id);
        }
        let id = self.term(t)?;
        self.scope.built.insert(t.clone(), id);
        Ok(id)
    }

    /// See [`Pattern`]: for the equation `x = t` of a pure body that was just counted.
    fn pattern(&self, x: TermId, t: TermId) -> Option<Pattern> {
        let CTerm::Slot(slot) = self.code.term(x) else { return None };
        let (ctor, args) = match self.code.term(t) {
            CTerm::Ctor(c, args) | CTerm::Closed(c, args) => (c, args.as_slice()),
            CTerm::Ground(Term::Ctor(c, args)) if args.is_empty() => (c, [].as_slice()),
            _ => return None,
        };
        let part = |a: &TermId| match self.code.term(*a) {
            CTerm::Slot(s) if self.scope.read.get(s) == Some(&1) => Part::First(*s),
            _ => Part::Term(*a),
        };
        Some(Pattern { slot: *slot, term: t, ctor: ctor.clone(), parts: args.iter().map(part).collect() })
    }

    fn bind_var(&mut self, x: &Var) -> u32 {
        let slot = self.scope.slots;
        self.scope.slots += 1;
        if self.scope.vars.insert(x.clone(), slot).is_some() {
            // The name stands for another variable from here on.
            self.scope.built.clear();
        }
        slot
    }

    fn bind_name(&mut self, n: &Name) -> Result<u32, String> {
        let Name::Bound(base, id) = n else {
            return Err(format!("the binder `{n:?}` is not a placeholder"));
        };
        let slot = self.scope.slots;
        self.scope.slots += 1;
        self.scope.names.insert((base.clone(), *id), slot);
        Ok(slot)
    }

    fn var(&self, x: &Var) -> Result<u32, String> {
        self.scope.vars.get(x).copied().ok_or_else(|| format!("the variable `{x:?}` is not bound"))
    }

    fn name(&self, n: &Name) -> Result<u32, String> {
        match n {
            Name::Bound(base, id) => self
                .scope
                .names
                .get(&(base.clone(), *id))
                .copied()
                .ok_or_else(|| format!("the name `{n:?}` is not bound")),
            other => Err(format!("`{other:?}` is not a bound name")),
        }
    }

    fn push_term(&mut self, t: CTerm) -> TermId {
        self.code.terms.push(t);
        (self.code.terms.len() - 1) as TermId
    }

    fn push_goal(&mut self, g: CGoal) -> GoalId {
        self.code.goals.push(g);
        (self.code.goals.len() - 1) as GoalId
    }

    fn push_node(&mut self, n: CProc) -> NodeId {
        self.code.nodes.push(n);
        (self.code.nodes.len() - 1) as NodeId
    }

    /// A closed term as terms of the code: each constructor with arguments a `Closed` term
    /// over its arguments, everything else a `Ground` one. It does not recurse: a list
    /// written out in a program may be deeper than the stack.
    fn closed_term(&mut self, t: &Term) -> TermId {
        enum Step<'a> {
            Visit(&'a Term),
            Build(&'a Ctor, usize),
        }
        let mut steps = vec![Step::Visit(t)];
        let mut built: Vec<TermId> = Vec::new();
        while let Some(step) = steps.pop() {
            match step {
                Step::Visit(Term::Ctor(c, args)) if !args.is_empty() => {
                    steps.push(Step::Build(c, args.len()));
                    steps.extend(args.iter().rev().map(Step::Visit));
                }
                Step::Visit(t) => built.push(self.push_term(CTerm::Ground(t.clone()))),
                Step::Build(c, n) => {
                    let args = built.split_off(built.len() - n);
                    built.push(self.push_term(CTerm::Closed(c.clone(), args)));
                }
            }
        }
        built.pop().expect("a term")
    }

    fn term(&mut self, t: &Term) -> Result<TermId, String> {
        if closed(t) {
            return Ok(self.closed_term(t));
        }
        let node = match t {
            Term::Var(x) => CTerm::Slot(self.var(x)?),
            Term::Name(n) => CTerm::Slot(self.name(n)?),
            // The ends of a channel are the two slots after its own (`CProc::NewChan`).
            Term::End(n, p) => {
                CTerm::Slot(self.name(n)? + if *p == streamlog_core::Pole::Send { 1 } else { 2 })
            }
            Term::Ctor(c, args) => {
                let args = args.iter().map(|a| self.term(a)).collect::<Result<Vec<_>, _>>()?;
                CTerm::Ctor(c.clone(), args)
            }
            other => return Err(format!("the term `{other:?}` cannot occur in a program")),
        };
        Ok(self.push_term(node))
    }

    fn cap(&self, w: &Cap) -> Result<CCap, String> {
        match w {
            Cap::Fut(n) => Ok(CCap::OfFuture(self.name(n)?)),
            Cap::Var(y) => Ok(CCap::Slot(self.var(y)?)),
        }
    }

    /// The call `q . G` as a goal, given `G`.
    fn call(&mut self, q: &Query, next: GoalId) -> Result<GoalId, String> {
        if is_builtin_symbol(q.pred.as_str()) {
            let Some(b) = builtin(q.pred.as_str()) else {
                return Err(format!("`{}` is not in the table of built-ins (§1.8)", q.pred));
            };
            if b.arity() != q.args.len() {
                return Err(format!("`{}` is called with the wrong number of arguments", q.pred));
            }
            let args = q.args.iter().map(|t| self.term(t)).collect::<Result<Vec<_>, _>>()?;
            return Ok(self.push_goal(CGoal::Builtin(b, args, next)));
        }
        let Some(&p) = self.pred_ix.get(&q.pred) else {
            return Err(format!("`{}` is not a predicate", q.pred));
        };
        if self.prog.preds[&q.pred].params.len() != q.args.len() {
            return Err(format!("`{}` is called with the wrong number of arguments", q.pred));
        }
        let args = q.args.iter().map(|t| self.term(t)).collect::<Result<Vec<_>, _>>()?;
        Ok(self.push_goal(CGoal::Call(p, args, next)))
    }

    fn goal(&mut self, g: &Goal) -> Result<GoalId, String> {
        match g {
            Goal::True => Ok(TRUE),
            Goal::Exists(x, _, rest) => {
                let slot = self.bind_var(x);
                self.scope.read.insert(slot, 0);
                self.goal(rest)
            }
            Goal::Unify(a, b, rest) => {
                self.reads([a, b]);
                let (a, b) = (self.side(a)?, self.side(b)?);
                let pattern = self.pattern(a, b).or_else(|| self.pattern(b, a)).map(Box::new);
                let next = self.goal(rest)?;
                Ok(self.push_goal(CGoal::Unify(a, b, next, pattern)))
            }
            Goal::Call(q, rest) => {
                self.reads(&q.args);
                let next = self.goal(rest)?;
                self.call(q, next)
            }
            Goal::Not(q, rest) => {
                self.reads(&q.args);
                let atom = self.call(q, ANSWERED)?;
                let next = self.goal(rest)?;
                Ok(self.push_goal(CGoal::Not(atom, next)))
            }
            Goal::Agg(a, rest) => {
                self.reads([&a.dest]);
                self.reads(&a.atom.args);
                let dest = self.term(&a.dest)?;
                // The tuple is bound in the atom only; its variables are slots of the frame.
                let tuple: Vec<u32> = a.tuple.iter().map(|(z, _)| self.bind_var(z)).collect();
                let atom = self.call(&a.atom, ANSWERED)?;
                let ix = self.code.aggs.len() as u32;
                let ty = a.tuple.first().map(|(_, ty)| ty.clone());
                self.code.aggs.push(AggCode { kind: a.kind, ty, dest, tuple, atom });
                let next = self.goal(rest)?;
                Ok(self.push_goal(CGoal::Agg(ix, next)))
            }
        }
    }

    fn actuals(&mut self, q: &Symbol, es: &[Actual]) -> Result<(ProcIx, Vec<CActual>), String> {
        let Some(&ix) = self.proc_ix.get(q) else {
            return Err(format!("`{q}` is not a procedure"));
        };
        let prog = self.prog;
        let params = &prog.procs[q].params;
        if params.len() != es.len() {
            return Err(format!("`{q}` is called with the wrong number of arguments"));
        }
        let mut out = Vec::with_capacity(es.len());
        for (e, param) in es.iter().zip(params) {
            out.push(match (e, param) {
                (Actual::Cap(w), _) => CActual::Cap(self.cap(w)?),
                // A promise variable passed on, should a front-end have left it as a term.
                (Actual::Term(Term::Var(y)), ParamTy::Prom(_)) => CActual::Cap(CCap::Slot(self.var(y)?)),
                (Actual::Term(t), _) => CActual::Term(self.term(t)?),
            });
        }
        Ok((ix, out))
    }

    /// The write capabilities that occur free in the process at `root`.
    fn free_caps(&self, root: NodeId) -> Vec<CCap> {
        let (mut caps, mut bound) = (Vec::new(), Vec::new());
        let mut todo = vec![root];
        while let Some(n) = todo.pop() {
            match self.code.node(n) {
                CProc::Nil => {}
                CProc::Exists(next)
                | CProc::Recv(_, _, _, next)
                | CProc::Unify(_, _, next)
                | CProc::Wait(_, _, next)
                | CProc::Once(_, next)
                | CProc::All { next, .. }
                | CProc::NewChan { next, .. } => todo.push(*next),
                CProc::Bind(w, _, next) => {
                    caps.push(*w);
                    todo.push(*next);
                }
                CProc::Send(_, _, ws, next) => {
                    caps.extend(ws.iter().copied());
                    todo.push(*next);
                }
                CProc::Call(_, es, next) | CProc::Spawn(_, es, next) => {
                    caps.extend(es.iter().filter_map(|e| match e {
                        CActual::Cap(w) => Some(*w),
                        CActual::Term(_) => None,
                    }));
                    todo.push(*next);
                }
                CProc::Group(w, _, es, next) => {
                    caps.push(*w);
                    caps.extend(es.iter().filter_map(|e| match e {
                        CActual::Cap(w) => Some(*w),
                        CActual::Term(_) => None,
                    }));
                    todo.push(*next);
                }
                CProc::If(_, a, b) | CProc::On { then: a, otherwise: b, .. } => todo.extend([*a, *b]),
                CProc::Par { left, right, .. } => todo.extend([*left, *right]),
                CProc::NewFut { slot, next, .. } => {
                    bound.push(*slot);
                    todo.push(*next);
                }
            }
        }
        caps.retain(|w| !matches!(w, CCap::OfFuture(slot) if bound.contains(slot)));
        caps.sort();
        caps.dedup();
        caps
    }

    fn node(&mut self, p: &Proc) -> Result<NodeId, String> {
        let node = match p {
            Proc::Nil => return Ok(NIL),
            Proc::Exists(x, _, rest) => {
                self.bind_var(x);
                CProc::Exists(self.node(rest)?)
            }
            Proc::NewChan(c, _, capacity, rest) => {
                let slot = self.bind_name(c)?;
                // `c⁺` and `c⁻`.
                self.scope.slots += 2;
                let next = self.node(rest)?;
                CProc::NewChan { slot, capacity: *capacity, base: c.base().clone(), next }
            }
            Proc::NewFut(f, _, rest) => {
                let slot = self.bind_name(f)?;
                let next = self.node(rest)?;
                CProc::NewFut { slot, base: f.base().clone(), next }
            }
            Proc::Par(l, r) => {
                let left = self.node(l)?;
                let right = self.node(r)?;
                let left_caps = self.free_caps(left);
                CProc::Par { left, right, left_caps }
            }
            Proc::If(q, p1, p2) => {
                let query = self.call(q, TRUE)?;
                let then = self.node(p1)?;
                let otherwise = self.node(p2)?;
                CProc::If(query, then, otherwise)
            }
            Proc::On(k, x, ys, p1, p2) => {
                let chan = self.term(k)?;
                let slot = self.bind_var(x);
                let caps = ys.iter().map(|y| self.bind_var(y)).collect();
                let then = self.node(p1)?;
                let otherwise = self.node(p2)?;
                CProc::On { chan, slot, caps, then, otherwise }
            }
            Proc::Act(act, rest) => match act {
                Action::Group(w, q, es) => {
                    let w = self.cap(w)?;
                    let (ix, es) = self.actuals(q, es)?;
                    CProc::Group(w, ix, es, self.node(rest)?)
                }
                Action::Send(k, t, ws) => {
                    let (k, t) = (self.term(k)?, self.term(t)?);
                    let ws = ws.iter().map(|w| self.cap(w)).collect::<Result<Vec<_>, _>>()?;
                    CProc::Send(k, t, ws, self.node(rest)?)
                }
                Action::Recv(k, x, ys) => {
                    let k = self.term(k)?;
                    let slot = self.bind_var(x);
                    let caps = ys.iter().map(|y| self.bind_var(y)).collect();
                    CProc::Recv(k, slot, caps, self.node(rest)?)
                }
                Action::Unify(a, b) => {
                    let (a, b) = (self.term(a)?, self.term(b)?);
                    CProc::Unify(a, b, self.node(rest)?)
                }
                Action::Bind(w, t) => {
                    let (w, t) = (self.cap(w)?, self.term(t)?);
                    CProc::Bind(w, t, self.node(rest)?)
                }
                Action::Wait(k, x) => {
                    let k = self.term(k)?;
                    let slot = self.bind_var(x);
                    CProc::Wait(k, slot, self.node(rest)?)
                }
                Action::Call(q, es) => {
                    let (ix, es) = self.actuals(q, es)?;
                    CProc::Call(ix, es, self.node(rest)?)
                }
                Action::Spawn(q, es) => {
                    let (ix, es) = self.actuals(q, es)?;
                    CProc::Spawn(ix, es, self.node(rest)?)
                }
                Action::Once(q) => {
                    let query = self.call(q, TRUE)?;
                    CProc::Once(query, self.node(rest)?)
                }
                Action::All(kind, d, t, q) => {
                    let (dest, template) = (self.term(d)?, self.term(t)?);
                    let query = self.call(q, TRUE)?;
                    CProc::All { kind: *kind, dest, template, query, next: self.node(rest)? }
                }
            },
        };
        Ok(self.push_node(node))
    }
}

/// Compiles a program. `extensions` gives `ext(p)` for the GPU-eligible predicates
/// (`tabled.rs`). The program must be well-typed; an ill-formed one may be refused here.
pub fn compile(prog: &Program, mut extensions: Extensions) -> Result<Code, String> {
    let code = Code {
        terms: Vec::new(),
        goals: vec![CGoal::True, CGoal::Answered],
        aggs: Vec::new(),
        nodes: vec![CProc::Nil],
        preds: Vec::new(),
        procs: Vec::new(),
        main: NIL,
        main_slots: 0,
        ext: prog.ext.clone(),
        ext_index: prog.ext.iter().enumerate().map(|(i, (c, _))| (c.clone(), i as u32)).collect(),
        datas: prog.datas.clone(),
        root: TaskId::root(),
        engine: OnceLock::new(),
        live: Vec::new(),
        term_slots: Vec::new(),
        goal_slots: Vec::new(),
        tracking: prog.v013_channel_feature().is_some(),
        relations: streamlog_check::bulk_query_needs_v012(prog).map(|_| {
            let roots = prog.preds.keys().filter(|p| {
                streamlog_check::gpu_eligible(prog, p).is_ok() && streamlog_check::needs_v012(prog, p)
            });
            Arc::new(Relations::new(prog, roots))
        }),
    };
    let pred_ix = prog.preds.keys().enumerate().map(|(i, p)| (p.clone(), i as PredIx)).collect();
    let proc_ix = prog.procs.keys().enumerate().map(|(i, q)| (q.clone(), i as ProcIx)).collect();
    let mut c = Compiler { prog, code, pred_ix, proc_ix, scope: Scope::default() };

    for (p, sig) in &prog.preds {
        let body = match sig.kind {
            PredKind::Table => PredBody::Rows(prog.tables.get(p).cloned().unwrap_or_default()),
            PredKind::Pred => {
                let mut clauses = Vec::new();
                for clause in prog.clauses.get(p).into_iter().flatten() {
                    if clause.params.len() != sig.params.len() {
                        return Err(format!("a clause of `{p}` has the wrong number of parameters"));
                    }
                    c.scope = Scope::default();
                    for y in &clause.params {
                        c.bind_var(y);
                    }
                    let body = c.goal(&clause.body)?;
                    let guard = c.guard(body, clause.params.len() as u32);
                    clauses.push(ClauseCode { slots: c.scope.slots, body, guard });
                }
                PredBody::Clauses(clauses)
            }
        };
        c.code.preds.push(PredCode {
            name: p.clone(),
            arity: sig.params.len() as u32,
            body,
            ext: extensions.remove(p),
        });
    }

    for (q, sig) in &prog.procs {
        let Some(clause) = prog.proc_clause(q) else {
            return Err(format!("the procedure `{q}` does not have exactly one clause"));
        };
        if clause.params.len() != sig.params.len() {
            return Err(format!("the clause of `{q}` has the wrong number of parameters"));
        }
        c.scope = Scope::default();
        for y in &clause.params {
            c.bind_var(y);
        }
        let first = c.code.nodes.len() as NodeId;
        let body = c.node(&clause.body)?;
        let nodes = (first, c.code.nodes.len() as NodeId);
        let params = sig
            .params
            .iter()
            .map(|param| match param {
                ParamTy::Val(Mode::In, _) => ParamKind::In,
                ParamTy::Val(Mode::Out, _) => ParamKind::Out,
                ParamTy::Prom(_) => ParamKind::Prom,
            })
            .collect();
        c.code.procs.push(ProcCode { name: q.clone(), params, slots: c.scope.slots, body, nodes });
    }

    c.scope = Scope::default();
    c.code.main = c.node(&prog.main)?;
    c.code.main_slots = c.scope.slots;
    c.code.live = liveness(&c.code);
    (c.code.term_slots, c.code.goal_slots) = slots_read(&c.code);
    Ok(c.code)
}

/// The slots of every term and every goal ([`Code::term_slots`], [`Code::goal_slots`]). A term
/// comes after its arguments, and a goal after those it continues with, since the compiler builds
/// them so: one pass in order suffices.
fn slots_read(code: &Code) -> (Vec<Slots>, Vec<Slots>) {
    let mut terms: Vec<Slots> = Vec::with_capacity(code.terms.len());
    for t in &code.terms {
        terms.push(match t {
            CTerm::Slot(s) => Slots { first: *s, last: *s },
            CTerm::Ctor(_, args) => args.iter().fold(Slots::NONE, |all, a| all.and(terms[*a as usize])),
            CTerm::Ground(_) | CTerm::Closed(..) => Slots::NONE,
        });
    }
    let term = |t: &TermId| terms[*t as usize];
    let mut goals: Vec<Slots> = Vec::with_capacity(code.goals.len());
    for g in &code.goals {
        let goal = |g: &GoalId| goals[*g as usize];
        goals.push(match g {
            CGoal::True | CGoal::Answered => Slots::NONE,
            CGoal::Unify(a, b, next, _) => term(a).and(term(b)).and(goal(next)),
            CGoal::Call(_, args, next) | CGoal::Builtin(_, args, next) => {
                args.iter().fold(goal(next), |all, a| all.and(term(a)))
            }
            CGoal::Not(atom, next) => goal(atom).and(goal(next)),
            CGoal::Agg(ix, next) => {
                let agg = &code.aggs[*ix as usize];
                let tuple = agg.tuple.iter().map(|s| Slots { first: *s, last: *s });
                tuple.fold(term(&agg.dest).and(goal(&agg.atom)).and(goal(next)), Slots::and)
            }
        });
    }
    (terms, goals)
}

/// The live slots of every node ([`Code::live`]). A node comes after the nodes it continues
/// with, since the compiler builds a node from them, so one pass in order suffices.
fn liveness(code: &Code) -> Vec<Vec<u32>> {
    let mut live: Vec<Vec<u32>> = Vec::with_capacity(code.nodes.len());
    for (id, node) in code.nodes.iter().enumerate() {
        let mut slots = Vec::new();
        let uses = |t: TermId, out: &mut Vec<u32>| term_slots(code, t, out);
        let cap = |w: &CCap, out: &mut Vec<u32>| match w {
            CCap::OfFuture(s) | CCap::Slot(s) => out.push(*s),
        };
        let actuals = |es: &[CActual], out: &mut Vec<u32>| {
            for e in es {
                match e {
                    CActual::Term(t) => term_slots(code, *t, out),
                    CActual::Cap(w) => cap(w, out),
                }
            }
        };
        let next: Vec<NodeId> = match node {
            CProc::Nil => vec![],
            CProc::Exists(next) | CProc::NewChan { next, .. } | CProc::NewFut { next, .. } => vec![*next],
            CProc::Send(k, t, ws, next) => {
                uses(*k, &mut slots);
                uses(*t, &mut slots);
                ws.iter().for_each(|w| cap(w, &mut slots));
                vec![*next]
            }
            CProc::Recv(k, _, _, next) | CProc::Wait(k, _, next) => {
                uses(*k, &mut slots);
                vec![*next]
            }
            CProc::Unify(a, b, next) => {
                uses(*a, &mut slots);
                uses(*b, &mut slots);
                vec![*next]
            }
            CProc::Bind(w, t, next) => {
                cap(w, &mut slots);
                uses(*t, &mut slots);
                vec![*next]
            }
            CProc::Call(_, es, next) | CProc::Spawn(_, es, next) => {
                actuals(es, &mut slots);
                vec![*next]
            }
            CProc::Group(w, _, es, next) => {
                cap(w, &mut slots);
                actuals(es, &mut slots);
                vec![*next]
            }
            CProc::On { chan, then, otherwise, .. } => {
                uses(*chan, &mut slots);
                vec![*then, *otherwise]
            }
            CProc::Once(goal, next) => {
                goal_slots(code, *goal, &mut slots);
                vec![*next]
            }
            CProc::All { dest, template, query, next, .. } => {
                uses(*dest, &mut slots);
                uses(*template, &mut slots);
                goal_slots(code, *query, &mut slots);
                vec![*next]
            }
            CProc::If(goal, a, b) => {
                goal_slots(code, *goal, &mut slots);
                vec![*a, *b]
            }
            CProc::Par { left, right, .. } => vec![*left, *right],
        };
        for n in next {
            debug_assert!((n as usize) < id || n == NIL, "a node comes after the nodes it continues with");
            if let Some(after) = live.get(n as usize) {
                slots.extend(after.iter().copied());
            }
        }
        slots.sort_unstable();
        slots.dedup();
        live.push(slots);
    }
    live
}

/// The slots a term of the code reads.
fn term_slots(code: &Code, t: TermId, out: &mut Vec<u32>) {
    let mut todo = vec![t];
    while let Some(t) = todo.pop() {
        match code.term(t) {
            CTerm::Slot(s) => out.push(*s),
            CTerm::Ctor(_, args) => todo.extend(args.iter().copied()),
            CTerm::Ground(_) | CTerm::Closed(..) => {}
        }
    }
}

/// The slots a goal of the code reads, its continuation included.
fn goal_slots(code: &Code, g: GoalId, out: &mut Vec<u32>) {
    let mut todo = vec![g];
    while let Some(g) = todo.pop() {
        match code.goal(g) {
            CGoal::True | CGoal::Answered => {}
            CGoal::Unify(a, b, next, _) => {
                term_slots(code, *a, out);
                term_slots(code, *b, out);
                todo.push(*next);
            }
            CGoal::Call(_, args, next) | CGoal::Builtin(_, args, next) => {
                args.iter().for_each(|a| term_slots(code, *a, out));
                todo.push(*next);
            }
            CGoal::Not(call, next) => todo.extend([*call, *next]),
            CGoal::Agg(ix, next) => {
                let agg = &code.aggs[*ix as usize];
                term_slots(code, agg.dest, out);
                out.extend(agg.tuple.iter().copied());
                todo.extend([agg.atom, *next]);
            }
        }
    }
}
