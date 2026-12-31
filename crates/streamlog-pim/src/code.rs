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
    Action, Actual, AllKind, Cap, Ctor, DataDecl, Kind, MEMBER, Mode, Name, ParamTy, PredKind, Proc, Program,
    PureClause, Query, Rows, Symbol, TaskId, Term, Ty, Var, builtin,
};

use crate::ops::{self, Arg, At, Callee, ClauseCode, Entry, Head, Named, Op};
use crate::relations::Relations;
use crate::sole::{Clause, Sole};
use crate::store::Cell;
use streamlog_delta::{
    Answer, ColumnEngine, Computed, Cores, Cpu, Engine, Extensions, Request, RowEngine, Tuples,
};

pub type TermId = u32;
pub type GoalId = u32;
pub type NodeId = u32;
pub type PredIx = u32;
pub type ProcIx = u32;

/// The number of terms that a program may have: a cell holds the number of its term in 29 bits.
pub const MOST_TERMS: usize = 1 << 29;

/// The operation that ends the search of a negated call or of an aggregate's atom.
pub const ANSWERED: At = 0;
/// The operation that goes on with what follows a call that has succeeded.
pub const RETURN: At = 1;
/// The number of no constructor.
pub const NO_CTOR: u32 = u32::MAX;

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
    pub const NONE: Slots = Slots { first: u32::MAX, last: 0 };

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

    pub fn and(self, other: Slots) -> Slots {
        Slots { first: self.first.min(other.first), last: self.last.max(other.last) }
    }
}

/// A query of a process: a call of a predicate or a built-in, its arguments in the frame of the
/// process, and the operations that the search for it begins with.
#[derive(Debug)]
pub struct QueryCode {
    pub callee: Callee,
    pub args: Vec<TermId>,
    pub at: At,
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

#[derive(Debug)]
pub enum PredBody {
    /// Handwritten clauses ([`Code::entries`]).
    Clauses,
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
    /// The queries of the processes.
    pub goals: Vec<QueryCode>,
    /// What the search runs: the bodies of the clauses, one after the other, and how each query and
    /// each predicate is entered (`ops`).
    pub ops: Vec<Op>,
    /// How each predicate is entered, and `member` after them; the clauses of the predicates, lists of
    /// them, and which list is for which constructor.
    pub entries: Vec<Entry>,
    pub clauses: Vec<ClauseCode>,
    pub lists: Vec<u32>,
    pub by: Vec<u32>,
    /// The cells of the terms without a variable that operations name.
    pub consts: Vec<Cell>,
    /// For each term its constructor and arguments, and the arguments of all of them as operands.
    pub heads: Vec<Head>,
    pub parts: Vec<Arg>,
    /// How many registers a search needs.
    pub registers: u32,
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
    /// The slots that each term reads, and each operation with those after it in its body.
    pub term_slots: Vec<Slots>,
    pub op_slots: Vec<Slots>,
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

    fn spare(&self) {
        self.0.engine.get().into_iter().for_each(|engine| engine.spare());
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

    fn spare(&self) {
        self.engine.get().into_iter().flatten().for_each(Engine::spare);
        self.code.engine.get().into_iter().for_each(|engine| engine.spare());
    }

    fn instances_computed(&self) -> Computed {
        self.engine.get().and_then(Option::as_ref).map(|e| e.instances_computed()).unwrap_or_default()
    }
}

impl Code {
    pub fn term(&self, id: TermId) -> &CTerm {
        &self.terms[id as usize]
    }
    pub fn goal(&self, id: GoalId) -> &QueryCode {
        &self.goals[id as usize]
    }
    #[inline]
    pub fn op(&self, at: At) -> &Op {
        &self.ops[at as usize]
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

    /// `ext(p)` for every GPU-eligible predicate whose rows a bulk query of the program can read, by name.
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
}

pub struct Compiler<'p> {
    prog: &'p Program,
    code: Code,
    pred_ix: BTreeMap<Symbol, PredIx>,
    proc_ix: BTreeMap<Symbol, ProcIx>,
    scope: Scope,
}

/// No variable and no bound name occurs in the term.
pub fn closed(t: &Term) -> bool {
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
    fn bind_var(&mut self, x: &Var) -> u32 {
        let slot = self.scope.slots;
        self.scope.slots += 1;
        self.scope.vars.insert(x.clone(), slot);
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

    pub fn slot_term(&mut self, slot: u32) -> TermId {
        self.push_term(CTerm::Slot(slot))
    }

    pub fn ctor_term(&mut self, c: Ctor, args: Vec<TermId>) -> TermId {
        self.push_term(CTerm::Ctor(c, args))
    }

    /// Whether the operation names the slot, itself or in a term.
    pub fn reads(&self, op: &Op, slot: u32) -> bool {
        let mut found = false;
        ops::each_name(op, &mut |name| match name {
            Named::Slot(s) => found |= s == slot,
            Named::Term(t) => {
                let mut slots = Vec::new();
                term_slots(&self.code, t, &mut slots);
                found |= slots.contains(&slot);
            }
        });
        found
    }

    /// The arguments of a term of the code.
    pub fn args_of(&self, id: TermId) -> Vec<TermId> {
        match self.code.term(id) {
            CTerm::Ctor(_, args) | CTerm::Closed(_, args) => args.clone(),
            CTerm::Slot(_) | CTerm::Ground(_) => Vec::new(),
        }
    }

    /// See [`Code::heads`].
    fn heads(&mut self) {
        for id in 0..self.code.terms.len() {
            let from = self.code.parts.len();
            let (ctor, args) = match &self.code.terms[id] {
                CTerm::Ctor(c, args) | CTerm::Closed(c, args) => (c.idx, args.clone()),
                CTerm::Ground(Term::Ctor(c, _)) => (c.idx, Vec::new()),
                CTerm::Slot(_) | CTerm::Ground(_) => (NO_CTOR, Vec::new()),
            };
            for a in args {
                let part = match self.code.term(a) {
                    CTerm::Slot(s) => Arg::Slot(*s),
                    CTerm::Ctor(..) => Arg::Term(a),
                    CTerm::Ground(_) | CTerm::Closed(..) => self.constant(a),
                };
                self.code.parts.push(part);
            }
            self.code.heads.push(Head::new(ctor, &self.code.parts, from));
        }
    }

    /// A term of the code without a variable as an operand.
    pub fn constant(&mut self, id: TermId) -> Arg {
        let value = match self.code.term(id) {
            CTerm::Ground(t) => Some(t),
            _ => None,
        };
        let cell = ops::constant_cell(id, value);
        self.code.consts.push(cell);
        Arg::Const(self.code.consts.len() as u32 - 1)
    }

    /// The entry of the next predicate, or of `member`.
    fn enter(&mut self, callee: Callee, modes: &[Mode], entry: Entry) {
        let place = self.code.entries.len() as u32;
        debug_assert_eq!(place, self.entry_of(callee));
        let enter = self.push_ops(vec![ops::enter(callee, place, modes)]);
        let arity = modes.len() as u32;
        self.code.entries.push(Entry { enter, arity, ..entry });
        self.code.registers = self.code.registers.max(arity);
    }

    /// The operations of a body.
    pub fn push_ops(&mut self, ops: Vec<Op>) -> At {
        let at = self.code.ops.len() as At;
        self.code.ops.extend(ops);
        at
    }

    pub fn clauses(&self, from: u32, to: u32) -> &[ClauseCode] {
        &self.code.clauses[from as usize..to as usize]
    }

    /// A list of clauses, with its end.
    pub fn push_list(&mut self, clauses: impl Iterator<Item = u32>) -> u32 {
        let at = self.code.lists.len() as u32;
        self.code.lists.extend(clauses.chain([ops::NONE]));
        at
    }

    /// Which list is for which constructor.
    pub fn push_by(&mut self, lists: Vec<u32>) -> u32 {
        let at = self.code.by.len() as u32;
        self.code.by.extend(lists);
        at
    }

    /// The place of the entry of what is called.
    pub fn entry_of(&self, callee: Callee) -> u32 {
        match callee {
            Callee::Pred(p) => p,
            Callee::Builtin(_) => self.prog.preds.len() as u32,
        }
    }

    /// A predicate and its parameters.
    pub fn pred(&self, p: &Symbol) -> Option<(PredIx, &[(Mode, Ty)])> {
        Some((*self.pred_ix.get(p)?, &self.prog.preds.get(p)?.params))
    }

    fn push_node(&mut self, n: CProc) -> NodeId {
        self.code.nodes.push(n);
        (self.code.nodes.len() - 1) as NodeId
    }

    /// A closed term as terms of the code: each constructor with arguments a `Closed` term
    /// over its arguments, everything else a `Ground` one. It does not recurse: a list
    /// written out in a program may be deeper than the stack.
    pub fn closed_term(&mut self, t: &Term) -> TermId {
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

    /// The query of a process.
    fn query(&mut self, q: &Query) -> Result<GoalId, String> {
        let (callee, modes) = self.callee(q)?;
        let args = q.args.iter().map(|t| self.term(t)).collect::<Result<Vec<_>, _>>()?;
        let operands: Box<[Arg]> = args
            .iter()
            .map(|a| match self.code.term(*a) {
                CTerm::Slot(s) => Arg::Slot(*s),
                CTerm::Ctor(..) => Arg::Term(*a),
                CTerm::Ground(_) | CTerm::Closed(..) => self.constant(*a),
            })
            .collect();
        let ops = match callee {
            Callee::Builtin(b) if b.kind != Kind::Several => {
                let op = match (b.int_op(), &*operands) {
                    (Some(op), [x, y]) => Op::Compare(op, [*x, *y], b),
                    _ => Op::Builtin(b, operands, None),
                };
                vec![op, Op::Done]
            }
            _ => {
                let entry = self.entry_of(callee);
                vec![Op::Last(ops::query(callee, entry, operands, &modes))]
            }
        };
        let at = self.push_ops(ops);
        self.code.goals.push(QueryCode { callee, args, at });
        Ok((self.code.goals.len() - 1) as GoalId)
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
                let query = self.query(q)?;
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
                    let query = self.query(q)?;
                    CProc::Once(query, self.node(rest)?)
                }
                Action::All(kind, d, t, q) => {
                    let (dest, template) = (self.term(d)?, self.term(t)?);
                    let query = self.query(q)?;
                    CProc::All { kind: *kind, dest, template, query, next: self.node(rest)? }
                }
            },
        };
        Ok(self.push_node(node))
    }
}

/// Compiles a program. `extensions` gives `ext(p)` for the GPU-eligible predicates
/// (`tabled.rs`); those that no query of the program can read are let go: they may be most of what the load has computed, and
/// every engine would copy them. The program must be well-typed; an ill-formed one may be refused here.
pub fn compile(prog: &Program, mut extensions: Extensions) -> Result<Code, String> {
    let read = crate::relations::read_by_queries(prog);
    extensions.retain(|p, _| read.contains(p));
    let member = builtin(MEMBER).ok_or("`member` is not in the table of built-ins")?;
    let code = Code {
        terms: Vec::new(),
        goals: Vec::new(),
        ops: vec![Op::Answered, Op::Done],
        entries: Vec::new(),
        clauses: Vec::new(),
        lists: Vec::new(),
        by: Vec::new(),
        consts: Vec::new(),
        heads: Vec::new(),
        parts: Vec::new(),
        registers: 2,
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
        op_slots: Vec::new(),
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

    // All clauses are read before the first is compiled: what one may do depends on the others.
    let ins: Vec<Vec<bool>> =
        prog.preds.values().map(|sig| sig.params.iter().map(|(m, _)| *m == Mode::In).collect()).collect();
    let mut read: Vec<Vec<ops::Read>> = Vec::with_capacity(ins.len());
    for (p, sig) in &prog.preds {
        let modes: Vec<Mode> = sig.params.iter().map(|(m, _)| *m).collect();
        let clauses = match sig.kind {
            PredKind::Table => None,
            PredKind::Pred => prog.clauses.get(p),
        };
        let clause = |clause: &PureClause| {
            if clause.params.len() != sig.params.len() {
                return Err(format!("a clause of `{p}` has the wrong number of parameters"));
            }
            ops::read(&c, clause, &modes)
        };
        read.push(clauses.into_iter().flatten().map(clause).collect::<Result<_, _>>()?);
    }
    let seen = |p: usize| {
        let (pred, ins) = (p as PredIx, &ins[p]);
        read[p].iter().map(move |clause| Clause { pred, ins, steps: &clause.steps, vars: clause.vars })
    };
    let all: Vec<Clause> = (0..read.len()).flat_map(seen).collect();
    let sole = Sole::new(&all, &ins);

    for (ix, (p, sig)) in prog.preds.iter().enumerate() {
        let modes: Vec<Mode> = sig.params.iter().map(|(m, _)| *m).collect();
        let (body, entry) = match sig.kind {
            PredKind::Table => (PredBody::Rows(prog.tables.get(p).cloned().unwrap_or_default()), ops::rows()),
            PredKind::Pred => {
                let from = c.code.clauses.len() as u32;
                for (clause, uses) in read[ix].iter().zip(seen(ix)) {
                    let (clause, registers) = ops::clause(&mut c, clause, &ins[ix], &sole.spent(uses));
                    c.code.registers = c.code.registers.max(registers);
                    c.code.clauses.push(clause);
                }
                let to = c.code.clauses.len() as u32;
                (PredBody::Clauses, ops::entry(&mut c, from, to))
            }
        };
        c.enter(Callee::Pred(c.pred_ix[p]), &modes, entry);
        c.code.preds.push(PredCode {
            name: p.clone(),
            arity: sig.params.len() as u32,
            body,
            ext: extensions.remove(p),
        });
    }
    c.enter(Callee::Builtin(member), &[Mode::Out, Mode::In], ops::rows());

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
    if c.code.terms.len() > MOST_TERMS {
        return Err(format!("the program has more than {MOST_TERMS} terms"));
    }
    c.code.live = liveness(&c.code);
    c.code.term_slots = term_slots_read(&c.code);
    spend(&mut c.code);
    c.code.op_slots = ops::slots_from(&c.code.ops, &c.code.term_slots);
    c.heads();
    Ok(c.code)
}

/// The slots of every term ([`Code::term_slots`]). A term comes after its arguments, since the
/// compiler builds it so: one pass in order suffices.
fn term_slots_read(code: &Code) -> Vec<Slots> {
    let mut terms: Vec<Slots> = Vec::with_capacity(code.terms.len());
    for t in &code.terms {
        terms.push(match t {
            CTerm::Slot(s) => Slots { first: *s, last: *s },
            CTerm::Ctor(_, args) => args.iter().fold(Slots::NONE, |all, a| all.and(terms[*a as usize])),
            CTerm::Ground(_) | CTerm::Closed(..) => Slots::NONE,
        });
    }
    terms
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

/// Notes which sets a `once` changes that no later node of its body reads ([`Op::Change`]). Whether anything else names
/// their places, the task sees when it is there (`Task::first`).
fn spend(code: &mut Code) {
    let Code { nodes, goals, ops, live, .. } = code;
    for node in nodes.iter() {
        let CProc::Once(goal, next) = node else { continue };
        let op = &mut ops[goals[*goal as usize].at as usize];
        let Op::Builtin(b, args, None) = op else { continue };
        let mut spent = 0;
        for (i, arg) in args.iter().enumerate().filter(|(i, _)| b.changes() >> i & 1 == 1) {
            if let Arg::Slot(slot) = arg {
                spent |= u8::from(live[*next as usize].binary_search(slot).is_err()) << i;
            }
        }
        if spent != 0 {
            *op = Op::Change(b, std::mem::take(args), None, spent);
        }
    }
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

/// The slots that a query reads.
fn goal_slots(code: &Code, g: GoalId, out: &mut Vec<u32>) {
    code.goal(g).args.iter().for_each(|a| term_slots(code, *a, out));
}
