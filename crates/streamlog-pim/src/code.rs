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
    Proc, Program, Query, Symbol, TaskId, Term, Ty, Var, builtin, is_builtin_symbol,
};

use crate::relations::Relations;
use streamlog_delta::{ColumnEngine, Cpu, Engine, RowEngine};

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

/// A pure goal. `∃` binders have no node: their variables are slots, unbound at first.
#[derive(Debug)]
pub enum CGoal {
    True,
    Unify(TermId, TermId, GoalId),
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
    Send(TermId, TermId, NodeId),
    /// `k(x) . P`: the channel, the slot of `x`.
    Recv(TermId, u32, NodeId),
    Unify(TermId, TermId, NodeId),
    Bind(CCap, TermId, NodeId),
    /// `wait k(x) . P`: the future, the slot of `x`.
    Wait(TermId, u32, NodeId),
    Call(ProcIx, Vec<CActual>, NodeId),
    Spawn(ProcIx, Vec<CActual>, NodeId),
    /// `group w q(ē) . P` (v0.13): the capability the new group resolves, the call, `P`.
    Group(CCap, ProcIx, Vec<CActual>, NodeId),
    /// `on k(x) then P else Q` (v0.13): the channel, the slot of `x`, `P` and `Q`.
    On {
        chan: TermId,
        slot: u32,
        then: NodeId,
        otherwise: NodeId,
    },
    /// A construct the runtime does not run yet, in a procedure the initial process cannot
    /// reach (a program that can reach one is refused at load, `Program::v013_channel_feature`):
    /// reaching it stops the run with a fault.
    Refused(&'static str),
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
    Rows(Vec<Vec<Term>>),
}

#[derive(Debug)]
pub struct PredCode {
    pub name: Symbol,
    pub arity: u32,
    pub body: PredBody,
    /// `ext(p)`, ascending in `≺`, if the predicate is GPU-eligible (§3.6).
    pub ext: Option<Arc<Vec<Vec<Term>>>>,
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
    pub fn extensions(&self) -> BTreeMap<Symbol, Arc<Vec<Vec<Term>>>> {
        self.preds.iter().filter_map(|p| Some((p.name.clone(), p.ext.clone()?))).collect()
    }

    /// The engine that evaluates the batches of this program on the `cpu` device: the
    /// default, and the one that takes over a batch on which another device fails. If the
    /// relations cannot be laid out as columns of 32-bit codes, the engine over rows of
    /// terms stands in; the batch record names it `rows`.
    pub fn bulk_engine(&self) -> Arc<dyn Engine> {
        self.engine
            .get_or_init(|| {
                let ext = self.extensions();
                match ColumnEngine::new(Cpu, &ext) {
                    Ok(engine) => Arc::new(engine.with_instances(self.instances())),
                    Err(_) => Arc::new(RowEngine::new(ext).with_instances(self.instances())),
                }
            })
            .clone()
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
            CProc::Refused(what) => what,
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
        let CGoal::Unify(a, b, _) = self.code.goal(body) else { return None };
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
                self.bind_var(x);
                self.goal(rest)
            }
            Goal::Unify(a, b, rest) => {
                let (a, b) = (self.term(a)?, self.term(b)?);
                let next = self.goal(rest)?;
                Ok(self.push_goal(CGoal::Unify(a, b, next)))
            }
            Goal::Call(q, rest) => {
                let next = self.goal(rest)?;
                self.call(q, next)
            }
            Goal::Not(q, rest) => {
                let atom = self.call(q, ANSWERED)?;
                let next = self.goal(rest)?;
                Ok(self.push_goal(CGoal::Not(atom, next)))
            }
            Goal::Agg(a, rest) => {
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
                CProc::Nil | CProc::Refused(_) => {}
                CProc::Exists(next)
                | CProc::Send(_, _, next)
                | CProc::Recv(_, _, next)
                | CProc::Unify(_, _, next)
                | CProc::Wait(_, _, next)
                | CProc::Once(_, next)
                | CProc::All { next, .. }
                | CProc::NewChan { next, .. } => todo.push(*next),
                CProc::Bind(w, _, next) => {
                    caps.push(*w);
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
            Proc::On(_, _, ys, _, _) if !ys.is_empty() => CProc::Refused("a capability in a message"),
            Proc::On(k, x, _, p1, p2) => {
                let chan = self.term(k)?;
                let slot = self.bind_var(x);
                let then = self.node(p1)?;
                let otherwise = self.node(p2)?;
                CProc::On { chan, slot, then, otherwise }
            }
            Proc::Act(act, rest) => match act {
                Action::Send(_, _, ws) if !ws.is_empty() => CProc::Refused("a capability in a message"),
                Action::Recv(_, _, ys) if !ys.is_empty() => CProc::Refused("a capability in a message"),
                Action::Group(w, q, es) => {
                    let w = self.cap(w)?;
                    let (ix, es) = self.actuals(q, es)?;
                    CProc::Group(w, ix, es, self.node(rest)?)
                }
                Action::Send(k, t, _) => {
                    let (k, t) = (self.term(k)?, self.term(t)?);
                    CProc::Send(k, t, self.node(rest)?)
                }
                Action::Recv(k, x, _) => {
                    let k = self.term(k)?;
                    let slot = self.bind_var(x);
                    CProc::Recv(k, slot, self.node(rest)?)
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
pub fn compile(prog: &Program, mut extensions: BTreeMap<Symbol, Vec<Vec<Term>>>) -> Result<Code, String> {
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
            ext: extensions.remove(p).map(Arc::new),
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
    Ok(c.code)
}
