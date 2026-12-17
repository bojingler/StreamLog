//! The operational semantics of specification §3, executed literally: one function arm per
//! rule, one task step per transition.

use crate::ext::{ext, ext_at, relation_positions};
use crate::instance::{SearchTypes, instance};
use crate::search::{Branch, Pending, SUB_STEPS, Stack, Traversal, answer_subst, root, s_step};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use streamlog_check::{Checker, Delta, Gamma, gpu_eligible};
use streamlog_core::{
    Action, Actual, AllKind, Cap, ErrorValue, FutState, Instantiate, Label, Name, Outcome, ParamSubst,
    PredKind, Proc, Program, Query, Subst, Supply, Symbol, TaskId, Term, Ty, Var, mgu, variant_proc_clause,
};

/// Task status `s` (§3.1).
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Status {
    Run,
    /// `srch(Ξ, A)`: running a pure search for the head of the process.
    Srch(Stack, BTreeSet<Term>),
    WaitF(Name),
    WaitC(Name),
    Blk(Name),
}

/// A task `⟨P, s⟩`. The last two fields are proof-only bookkeeping in the sense of §4.1:
/// no rule reads them, and erasing them gives an ordinary execution.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Task {
    pub proc: Proc,
    pub status: Status,
    /// Source of this task's fresh variables and binder identities.
    pub supply: Supply,
    /// How many tasks this one has spawned (determines the identity of the next).
    pub spawned: u32,
    /// The types of the task's free variables, recorded when R-EXISTS introduces them.
    pub var_types: BTreeMap<Var, Ty>,
    /// The traversal witness of a search status (§4.1, *Witnessed search statuses*).
    pub witness: Option<Traversal>,
    /// During a search, the types of the variables and names of its goals (§1.7); empty
    /// otherwise.
    pub search_types: SearchTypes,
    /// The undecided sub-traversal of S-NOT or S-AGG at the top of the search, carried from
    /// one R-SEARCH step to the next (`crate::search::Pending`); bookkeeping, as the witness.
    pub pending: Option<Box<Pending>>,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Mailbox {
    pub queue: VecDeque<Term>,
    pub capacity: u32,
}

/// A state `S = ⟨Φ, M, T⟩` (§3.1). `world` is the name context `Δ` under which the state
/// is typed (§4.1); it is bookkeeping and no rule reads it.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct State {
    pub futures: BTreeMap<Name, FutState>,
    pub mailboxes: BTreeMap<Name, Mailbox>,
    pub tasks: BTreeMap<TaskId, Task>,
    pub world: Delta,
}

/// The rules of §3.3, §3.5 and §3.6.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Rule {
    End,
    Par,
    NewC,
    NewF,
    Exists,
    Unify,
    UnifyFail,
    Send,
    SendBlk,
    Out,
    Recv,
    RecvEmpty,
    In,
    Bind,
    WaitReady,
    WaitErr,
    WaitSusp,
    Wake,
    Proc,
    Spawn,
    Query,
    Search,
    OnceYes,
    OnceNo,
    IfYes,
    IfNo,
    AllAns,
    AllDone,
    AllFail,
    GpuAll,
    GpuFail,
    TabAll,
    TabFail,
}

impl std::fmt::Display for Rule {
    /// The name the specification gives the rule.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Rule::End => "R-END",
            Rule::Par => "R-PAR",
            Rule::NewC => "R-NEWC",
            Rule::NewF => "R-NEWF",
            Rule::Exists => "R-EXISTS",
            Rule::Unify => "R-UNIFY",
            Rule::UnifyFail => "R-UNIFY-FAIL",
            Rule::Send => "R-SEND",
            Rule::SendBlk => "R-SEND-BLK",
            Rule::Out => "R-OUT",
            Rule::Recv => "R-RECV",
            Rule::RecvEmpty => "R-RECV-EMPTY",
            Rule::In => "R-IN",
            Rule::Bind => "R-BIND",
            Rule::WaitReady => "R-WAIT-READY",
            Rule::WaitErr => "R-WAIT-ERR",
            Rule::WaitSusp => "R-WAIT-SUSP",
            Rule::Wake => "R-WAKE",
            Rule::Proc => "R-PROC",
            Rule::Spawn => "R-SPAWN",
            Rule::Query => "R-QUERY",
            Rule::Search => "R-SEARCH",
            Rule::OnceYes => "R-ONCE-YES",
            Rule::OnceNo => "R-ONCE-NO",
            Rule::IfYes => "R-IF-YES",
            Rule::IfNo => "R-IF-NO",
            Rule::AllAns => "R-ALL-ANS",
            Rule::AllDone => "R-ALL-DONE",
            Rule::AllFail => "R-ALL-FAIL",
            Rule::GpuAll => "R-GPU-ALL",
            Rule::GpuFail => "R-GPU-FAIL",
            Rule::TabAll => "R-TAB-ALL",
            Rule::TabFail => "R-TAB-FAIL",
        })
    }
}

/// What a task can do in a state.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Enabled {
    /// A transition of the task's own: `τ`, `c!v` or `err(e)`.
    Step(Rule),
    /// Only R-IN: the task is at a receive on this environment channel.
    Input(Symbol),
    /// The task is suspended and no R-WAKE instance is enabled for it.
    Suspended,
    /// No rule applies. Unreachable from a well-typed state (Theorem 2).
    Stuck(String),
}

/// A transition that was taken.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Fired {
    pub actor: TaskId,
    pub rule: Rule,
    pub label: Label,
}

/// The reference machine for one program.
pub struct Machine<'p> {
    pub prog: &'p Program,
    checker: Checker<'p>,
    /// `ext(p)` for every GPU-eligible predicate, computed when the program is loaded (§5).
    ext: BTreeMap<Symbol, Vec<Vec<Term>>>,
    /// The sub-steps one step of S-NOT or S-AGG may take before it is the rule's self-loop
    /// ([`crate::search::SUB_STEPS`] unless set by [`Machine::with_sub_steps`]).
    sub_steps: u64,
}

/// The query form at the head of a process, if any (§3.5).
enum Head<'a> {
    Once(&'a Query),
    If(&'a Query),
    All(&'a Term, &'a Term, &'a Query),
}

fn query_head(p: &Proc) -> Option<Head<'_>> {
    match p {
        Proc::If(q, _, _) => Some(Head::If(q)),
        Proc::Act(Action::Once(q), _) => Some(Head::Once(q)),
        Proc::Act(Action::All(_, d, t, q), _) => Some(Head::All(d, t, q)),
        _ => None,
    }
}

fn set_of(a: &BTreeSet<Term>) -> Term {
    Term::set(a.iter().cloned().collect())
}

impl<'p> Machine<'p> {
    /// Loads a well-typed program, elaborated if it was written with operator notation
    /// (`streamlog_check::elaborate`): computes `ext(p)` for its GPU-eligible predicates.
    pub fn new(prog: &'p Program) -> Result<Machine<'p>, String> {
        if prog.has_notation() {
            return Err(
                "the program holds operator notation: elaborate it first (`streamlog_check::elaborate`)"
                    .into(),
            );
        }
        if let Some(what) = prog.v013_feature() {
            return Err(format!(
                "the program uses {what}, of specification v0.13, which PSI does not run yet"
            ));
        }
        let mut table = BTreeMap::new();
        for (p, sig) in &prog.preds {
            if gpu_eligible(prog, p).is_err() {
                continue;
            }
            let rows = if sig.kind == PredKind::Table {
                prog.tables.get(p).cloned().unwrap_or_default()
            } else if !streamlog_check::needs_v012(prog, p) {
                ext(prog, p)?
            } else if relation_positions(prog, p).is_empty() {
                // Eligible by v0.12 (§3.6): by components, with the perfect model.
                ext_at(prog, p, &[])?
            } else {
                // With relation positions: at the sets of each query (R-TAB-ALL).
                continue;
            };
            table.insert(p.clone(), rows);
        }
        Ok(Machine { prog, checker: Checker::new(prog), ext: table, sub_steps: SUB_STEPS })
    }

    /// The machine with at most `n` sub-steps per step of S-NOT or S-AGG ([`SUB_STEPS`]):
    /// the same labels and outcomes, but a bounded number of steps then bounds the work of
    /// a negated call or an aggregate whose traversal never ends. At least one.
    pub fn with_sub_steps(mut self, n: u64) -> Machine<'p> {
        self.sub_steps = n.max(1);
        self
    }

    /// The instance of a procedure call, found from the types of its actuals in the task and
    /// the world (§1.7, §1.9), or `None` if the procedure has no type parameters. An instance
    /// the actuals leave open is closed with `int`: any closed instance types the step
    /// (Lemma 10(b)).
    fn instance_of_call(
        &self,
        q: &Symbol,
        es: &[Actual],
        var_types: &BTreeMap<Var, Ty>,
        world: &Delta,
    ) -> Option<Vec<((Symbol, bool), Ty)>> {
        let sig = self.prog.procs.get(q)?;
        let tys: Vec<&Ty> = sig
            .params
            .iter()
            .map(|p| match p {
                streamlog_core::ParamTy::Val(_, t) | streamlog_core::ParamTy::Prom(t) => t,
            })
            .collect();
        let params = streamlog_check::sig_params(tys.iter().copied());
        if params.is_empty() {
            return None;
        }
        let mut terms = Vec::new();
        let mut futs = Vec::new();
        for (e, ty) in es.iter().zip(&tys) {
            match e {
                Actual::Term(t) => terms.push((t, *ty)),
                Actual::Cap(Cap::Fut(f)) => {
                    if let Some(Ty::Fut(payload)) = world.get(f) {
                        futs.push(((**payload).clone(), *ty));
                    }
                }
                Actual::Cap(Cap::Var(_)) => {}
            }
        }
        Some(instance(self.prog, &params, &terms, &futs, var_types, &|n| world.get(n).cloned()))
    }

    pub fn ext_of(&self, p: &Symbol) -> Option<&Vec<Vec<Term>>> {
        self.ext.get(p)
    }

    /// The initial state `⟨∅, ∅, {⟨P₀, run⟩}⟩`.
    pub fn initial(&self) -> State {
        let task = Task {
            proc: self.prog.main.clone(),
            status: Status::Run,
            supply: Supply(self.prog.next_id),
            spawned: 0,
            var_types: BTreeMap::new(),
            witness: None,
            search_types: SearchTypes::default(),
            pending: None,
        };
        State {
            futures: BTreeMap::new(),
            mailboxes: BTreeMap::new(),
            tasks: BTreeMap::from([(TaskId::root(), task)]),
            world: self.prog.delta0(),
        }
    }

    /// `A = { tη | ā ∈ ext(p)(in(ū)), η = mgu(out(ū), ā) exists }` of R-TAB-ALL and
    /// R-GPU-ALL (§3.6). The relation arguments `in(ū)` are values, since the query is
    /// realized; for a predicate without relation positions `out(ū)` is `ū`, and its
    /// extension was computed at load.
    fn bulk_answers(&self, template: &Term, q: &Query) -> Result<BTreeSet<Term>, String> {
        let positions = relation_positions(self.prog, &q.pred);
        let computed;
        let rows = if positions.is_empty() {
            self.ext
                .get(&q.pred)
                .ok_or_else(|| format!("`{}` has no extension: it is not GPU-eligible", q.pred))?
        } else {
            let vs: Vec<Term> = positions.iter().map(|&i| q.args[i].clone()).collect();
            computed = ext_at(self.prog, &q.pred, &vs)?;
            &computed
        };
        let out = Term::Tup(
            q.args
                .iter()
                .enumerate()
                .filter(|(i, _)| !positions.contains(i))
                .map(|(_, u)| u.clone())
                .collect(),
        );
        Ok(rows
            .iter()
            .filter_map(|row| mgu(&out, &Term::Tup(row.clone())).map(|eta| eta.apply(template)))
            .collect())
    }

    /// Which transition the task `id` has in `s`. A task has at most one, except that the
    /// value of an input is chosen by the environment.
    pub fn enabled(&self, s: &State, id: &TaskId) -> Enabled {
        let Some(task) = s.tasks.get(id) else { return Enabled::Stuck("no such task".into()) };
        let stuck = |why: &str| Enabled::Stuck(format!("{why}: {}", task.proc));
        match &task.status {
            Status::WaitF(f) => match s.futures.get(f) {
                Some(FutState::None) => Enabled::Suspended,
                Some(_) => Enabled::Step(Rule::Wake),
                None => stuck("waiting on an unallocated future"),
            },
            Status::WaitC(c) => match s.mailboxes.get(c) {
                Some(m) if !m.queue.is_empty() => Enabled::Step(Rule::Wake),
                Some(_) => Enabled::Suspended,
                None => stuck("waiting on a channel without a mailbox"),
            },
            Status::Blk(c) => match s.mailboxes.get(c) {
                Some(m) if (m.queue.len() as u32) < m.capacity => Enabled::Step(Rule::Wake),
                Some(_) => Enabled::Suspended,
                None => stuck("blocked on a channel without a mailbox"),
            },
            Status::Srch(stack, answers) => {
                let Some(head) = query_head(&task.proc) else {
                    return stuck("status srch without a query form");
                };
                match (stack.last(), head) {
                    (Some(top), _) if !top.is_answer() => Enabled::Step(Rule::Search),
                    (Some(_), Head::Once(_)) => Enabled::Step(Rule::OnceYes),
                    (Some(_), Head::If(_)) => Enabled::Step(Rule::IfYes),
                    (Some(_), Head::All(..)) => Enabled::Step(Rule::AllAns),
                    (None, Head::Once(_)) => Enabled::Step(Rule::OnceNo),
                    (None, Head::If(_)) => Enabled::Step(Rule::IfNo),
                    (None, Head::All(d, _, _)) => {
                        if mgu(d, &set_of(answers)).is_some() {
                            Enabled::Step(Rule::AllDone)
                        } else {
                            Enabled::Step(Rule::AllFail)
                        }
                    }
                }
            }
            Status::Run => match &task.proc {
                Proc::Nil => Enabled::Step(Rule::End),
                Proc::Par(..) => Enabled::Step(Rule::Par),
                Proc::NewChan(..) => Enabled::Step(Rule::NewC),
                Proc::NewFut(..) => Enabled::Step(Rule::NewF),
                Proc::Exists(..) => Enabled::Step(Rule::Exists),
                Proc::If(..) => Enabled::Step(Rule::Query),
                // Specification v0.13 is refused at load until PSI runs it (W6, slice 2).
                Proc::On(..) => stuck("`on` (v0.13) is not run by this machine yet"),
                Proc::Act(act, _) => match act {
                    Action::Send(Term::Name(c), t, _) => {
                        if !t.is_ground() {
                            return stuck("no rule for a non-ground send");
                        }
                        match (c, s.mailboxes.get(c)) {
                            (Name::Ext(_), _) => Enabled::Step(Rule::Out),
                            (_, Some(m)) if (m.queue.len() as u32) < m.capacity => Enabled::Step(Rule::Send),
                            (_, Some(_)) => Enabled::Step(Rule::SendBlk),
                            (_, None) => stuck("send on a name without a mailbox"),
                        }
                    }
                    Action::Recv(Term::Name(c), _, _) => match (c, s.mailboxes.get(c)) {
                        (Name::Ext(base), _) => Enabled::Input(base.clone()),
                        (_, Some(m)) if !m.queue.is_empty() => Enabled::Step(Rule::Recv),
                        (_, Some(_)) => Enabled::Step(Rule::RecvEmpty),
                        (_, None) => stuck("receive on a name without a mailbox"),
                    },
                    Action::Wait(Term::Name(f), _) => match s.futures.get(f) {
                        Some(FutState::Some(_)) => Enabled::Step(Rule::WaitReady),
                        Some(FutState::Err(_)) => Enabled::Step(Rule::WaitErr),
                        Some(FutState::None) => Enabled::Step(Rule::WaitSusp),
                        None => stuck("wait on an unallocated future"),
                    },
                    Action::Send(..) | Action::Recv(..) | Action::Wait(..) => {
                        stuck("the channel or future position is not a name")
                    }
                    Action::Unify(t1, t2) => {
                        Enabled::Step(if mgu(t1, t2).is_some() { Rule::Unify } else { Rule::UnifyFail })
                    }
                    Action::Bind(Cap::Fut(f), t) => match s.futures.get(f) {
                        Some(FutState::None) if t.is_ground() => Enabled::Step(Rule::Bind),
                        Some(FutState::None) => stuck("no rule for a non-ground bind"),
                        Some(_) => stuck("no rule for binding a future twice"),
                        None => stuck("bind of an unallocated future"),
                    },
                    Action::Bind(Cap::Var(_), _) => stuck("bind through an unsubstituted promise variable"),
                    Action::Call(q, _) => {
                        if self.prog.proc_clause(q).is_some() {
                            Enabled::Step(Rule::Proc)
                        } else {
                            stuck("call of a procedure without a single clause")
                        }
                    }
                    Action::Spawn(..) => Enabled::Step(Rule::Spawn),
                    Action::Group(..) => stuck("`group` (v0.13) is not run by this machine yet"),
                    Action::Once(_) | Action::All(AllKind::Dfs, ..) => Enabled::Step(Rule::Query),
                    Action::All(kind, d, t, q) => match self.bulk_answers(t, q) {
                        Err(why) => stuck(&why),
                        Ok(a) => {
                            let unifies = mgu(d, &set_of(&a)).is_some();
                            Enabled::Step(match (kind, unifies) {
                                (AllKind::Gpu, true) => Rule::GpuAll,
                                (AllKind::Gpu, false) => Rule::GpuFail,
                                (_, true) => Rule::TabAll,
                                (_, false) => Rule::TabFail,
                            })
                        }
                    },
                },
            },
        }
    }

    /// Every task with what it can do, in identity order.
    pub fn enabled_all(&self, s: &State) -> Vec<(TaskId, Enabled)> {
        s.tasks.keys().map(|id| (id.clone(), self.enabled(s, id))).collect()
    }

    /// Terminal (§4.4): no program transition. Then exactly R-HALT applies.
    pub fn is_terminal(&self, s: &State) -> bool {
        self.enabled_all(s).iter().all(|(_, e)| matches!(e, Enabled::Suspended))
    }

    /// Quiescent (§4.4): at least one transition, and all of them environment inputs.
    pub fn is_quiescent(&self, s: &State) -> bool {
        let all = self.enabled_all(s);
        all.iter().any(|(_, e)| matches!(e, Enabled::Input(_)))
            && all.iter().all(|(_, e)| matches!(e, Enabled::Input(_) | Enabled::Suspended))
    }

    /// R-HALT: the outcome label of a terminal state.
    pub fn halt(&self, s: &State) -> Option<Outcome> {
        if !self.is_terminal(s) {
            None
        } else if s.tasks.is_empty() {
            Some(Outcome::Completed)
        } else {
            Some(Outcome::Deadlocked)
        }
    }

    /// R-ERROR: the task is removed, `err(e)` is emitted, and every future it still owns
    /// is poisoned.
    fn raise(&self, s: &mut State, id: &TaskId, e: ErrorValue) -> Label {
        let task = s.tasks.remove(id).expect("actor exists");
        for f in task.proc.fwc() {
            s.futures.insert(f, FutState::Err(e.clone()));
        }
        Label::Err(e)
    }

    /// Takes the transition of task `id`. `input` supplies the value of an R-IN step and
    /// must be absent otherwise.
    pub fn step(&self, s: &mut State, id: &TaskId, input: Option<&Term>) -> Result<Fired, String> {
        let rule = match (self.enabled(s, id), input) {
            (Enabled::Step(rule), None) => rule,
            (Enabled::Input(_), Some(_)) => Rule::In,
            (Enabled::Input(c), None) => return Err(format!("task {id} needs an input on `{c}`")),
            (Enabled::Step(_), Some(_)) => {
                return Err(format!("task {id} is not at a receive on an environment channel"));
            }
            (Enabled::Suspended, _) => return Err(format!("task {id} is suspended and has no enabled wake")),
            (Enabled::Stuck(why), _) => return Err(format!("task {id} is stuck: {why}")),
        };
        let label = self.apply(s, id, rule, input)?;
        Ok(Fired { actor: id.clone(), rule, label })
    }

    fn apply(&self, s: &mut State, id: &TaskId, rule: Rule, input: Option<&Term>) -> Result<Label, String> {
        // Rules that remove or replace the actor come first; the rest rewrite it in place.
        match rule {
            Rule::End => {
                s.tasks.remove(id);
                return Ok(Label::Tau);
            }
            Rule::Par => {
                let task = s.tasks.remove(id).expect("actor exists");
                let Proc::Par(p, q) = task.proc else { unreachable!() };
                let child = |proc: Proc| Task {
                    proc,
                    status: Status::Run,
                    supply: task.supply.clone(),
                    spawned: 0,
                    var_types: task.var_types.clone(),
                    witness: None,
                    search_types: SearchTypes::default(),
                    pending: None,
                };
                s.tasks.insert(id.left(), child(*p));
                s.tasks.insert(id.right(), child(*q));
                return Ok(Label::Tau);
            }
            Rule::UnifyFail | Rule::OnceNo | Rule::AllFail | Rule::GpuFail | Rule::TabFail => {
                return Ok(self.raise(s, id, ErrorValue::Fail));
            }
            Rule::WaitErr => {
                let task = &s.tasks[id];
                let Proc::Act(Action::Wait(Term::Name(f), _), _) = &task.proc else { unreachable!() };
                let Some(FutState::Err(e)) = s.futures.get(f).cloned() else { unreachable!() };
                return Ok(self.raise(s, id, ErrorValue::Poisoned(Box::new(e))));
            }
            _ => {}
        }

        let State { futures, mailboxes, tasks, world } = s;
        let mut spawned_task = None;
        let task = tasks.get_mut(id).expect("actor exists");
        let mut label = Label::Tau;
        let proc = std::mem::replace(&mut task.proc, Proc::Nil);
        task.proc = match (rule, proc) {
            (Rule::NewC, Proc::NewChan(c, msg, capacity, rest)) => {
                let Name::Bound(base, n) = &c else {
                    return Err("R-NEWC: the binder is not a placeholder".into());
                };
                let fresh = Name::Alloc(base.clone(), id.clone(), *n);
                mailboxes.insert(fresh.clone(), Mailbox { queue: VecDeque::new(), capacity });
                world.insert(fresh.clone(), msg.chan(streamlog_core::Ends::Both));
                rest.rename_name(&c, &fresh)
            }
            (Rule::NewF, Proc::NewFut(f, ty, rest)) => {
                let Name::Bound(base, n) = &f else {
                    return Err("R-NEWF: the binder is not a placeholder".into());
                };
                let fresh = Name::Alloc(base.clone(), id.clone(), *n);
                futures.insert(fresh.clone(), FutState::None);
                world.insert(fresh.clone(), Ty::fut(ty));
                rest.rename_name(&f, &fresh)
            }
            (Rule::Exists, Proc::Exists(x, ty, rest)) => {
                // Binder identities are unique within the task, so `x` itself is fresh.
                task.var_types.insert(x, ty);
                *rest
            }
            (Rule::Unify, Proc::Act(Action::Unify(t1, t2), rest)) => {
                let theta = mgu(&t1, &t2).expect("enabled");
                theta.apply_proc(&rest)
            }
            (Rule::Send, Proc::Act(Action::Send(Term::Name(ref c), t, _), rest)) => {
                mailboxes.get_mut(c).expect("enabled").queue.push_back(t);
                *rest
            }
            (Rule::SendBlk, p @ Proc::Act(Action::Send(..), _)) => {
                let Proc::Act(Action::Send(Term::Name(c), ..), _) = &p else { unreachable!() };
                task.status = Status::Blk(c.clone());
                p
            }
            (Rule::Out, Proc::Act(Action::Send(Term::Name(Name::Ext(ref c)), t, _), rest)) => {
                label = Label::Out(c.clone(), t);
                *rest
            }
            (Rule::Recv, Proc::Act(Action::Recv(Term::Name(ref c), x, _), rest)) => {
                let v = mailboxes.get_mut(c).expect("enabled").queue.pop_front().expect("nonempty");
                Subst::single(x, v).apply_proc(&rest)
            }
            (Rule::RecvEmpty, p @ Proc::Act(Action::Recv(..), _)) => {
                let Proc::Act(Action::Recv(Term::Name(c), ..), _) = &p else { unreachable!() };
                task.status = Status::WaitC(c.clone());
                p
            }
            (Rule::In, Proc::Act(Action::Recv(Term::Name(Name::Ext(ref c)), x, _), rest)) => {
                let c = c.clone();
                let v = input.expect("an input value").clone();
                // ·;· ⊢ v : τ — the typing world of an input is the empty world (§3.2).
                let payload = self.prog.ext_payload(&c).ok_or("R-IN: not an environment channel")?;
                if let Err(why) = self.checker.check(&Gamma::new(), &Delta::new(), &v, payload) {
                    task.proc =
                        Proc::Act(Action::Recv(Term::Name(Name::Ext(c.clone())), x, Vec::new()), rest);
                    return Err(format!(
                        "R-IN: the environment may supply only values of the payload type: {why}"
                    ));
                }
                label = Label::In(c, v.clone());
                Subst::single(x, v).apply_proc(&rest)
            }
            (Rule::Bind, Proc::Act(Action::Bind(Cap::Fut(f), t), rest)) => {
                futures.insert(f, FutState::Some(t));
                *rest
            }
            (Rule::WaitReady, Proc::Act(Action::Wait(Term::Name(ref f), x), rest)) => {
                let Some(FutState::Some(v)) = futures.get(f).cloned() else { unreachable!() };
                Subst::single(x, v).apply_proc(&rest)
            }
            (Rule::WaitSusp, p @ Proc::Act(Action::Wait(..), _)) => {
                let Proc::Act(Action::Wait(Term::Name(f), _), _) = &p else { unreachable!() };
                task.status = Status::WaitF(f.clone());
                p
            }
            (Rule::Wake, p) => {
                task.status = Status::Run;
                p
            }
            (Rule::Proc, Proc::Act(Action::Call(q, es), rest)) => {
                let clause = self.prog.proc_clause(&q).expect("enabled");
                let mut variant = variant_proc_clause(clause, &mut task.supply);
                // The binder types of the body at the instance of this call (§1.9): types do
                // not exist at run time, but the validator types the state, and a state has
                // closed types (Lemma 10(b)).
                if let Some(sigma) = self.instance_of_call(&q, &es, &task.var_types, &*world) {
                    variant.body = variant.body.map(&mut Instantiate(&sigma));
                }
                let mut theta = ParamSubst::default();
                for (y, e) in variant.params.iter().zip(es) {
                    match e {
                        Actual::Term(t) => {
                            theta.vals.0.insert(y.clone(), t);
                        }
                        Actual::Cap(w) => {
                            theta.caps.insert(y.clone(), w);
                        }
                    }
                }
                // (B ▹ P)[ȳ ↦ ē]; the parameters are fresh, so they do not occur in P.
                let body = theta.apply_proc(&variant.body);
                body.thread(&rest).ok_or("R-PROC: the procedure body is not sequential")?
            }
            (Rule::Spawn, Proc::Act(Action::Spawn(q, es), rest)) => {
                let child = Task {
                    proc: Proc::act(Action::Call(q, es), Proc::Nil),
                    status: Status::Run,
                    supply: Supply::default(),
                    spawned: 0,
                    var_types: BTreeMap::new(),
                    witness: None,
                    search_types: SearchTypes::default(),
                    pending: None,
                };
                spawned_task = Some((id.spawned(task.spawned), child));
                task.spawned += 1;
                *rest
            }
            (Rule::Query, p) => {
                let q = match query_head(&p) {
                    Some(Head::Once(q) | Head::If(q) | Head::All(_, _, q)) => q.clone(),
                    None => unreachable!(),
                };
                // The types of the query's variables and names, from the task and the world:
                // the search takes its variants at the closed instances they give (§1.7).
                let mut types = SearchTypes::default();
                for x in q.args.iter().flat_map(|u| u.vars()) {
                    if let Some(ty) = task.var_types.get(&x) {
                        types.vars.insert(x, ty.clone());
                    }
                }
                let mut names = BTreeSet::new();
                for u in &q.args {
                    u.collect_names(&mut names);
                }
                for n in names {
                    if let Some(ty) = world.get(&n) {
                        types.names.insert(n, ty.clone());
                    }
                }
                task.status = Status::Srch(root(&q), BTreeSet::new());
                task.pending = None;
                task.witness = Some(Traversal::start_typed(&q, task.supply.clone(), types.clone()));
                task.search_types = types;
                p
            }
            (Rule::Search, p) => {
                let Status::Srch(stack, _) = &mut task.status else { unreachable!() };
                let (supply, types, pending) = (&mut task.supply, &mut task.search_types, &mut task.pending);
                s_step(self.prog, stack, supply, types, pending, self.sub_steps)?;
                if let Some(w) = &mut task.witness {
                    // The witness takes the same sub-steps, so it stays the search's traversal.
                    w.advance_with(self.prog, self.sub_steps)?;
                }
                p
            }
            (Rule::OnceYes, Proc::Act(Action::Once(q), rest)) => {
                let theta = Self::first_answer(&mut task.status, &q)?;
                task.witness = None;
                task.search_types = SearchTypes::default();
                theta.apply_proc(&rest)
            }
            (Rule::IfYes, Proc::If(q, p1, _)) => {
                let theta = Self::first_answer(&mut task.status, &q)?;
                task.witness = None;
                task.search_types = SearchTypes::default();
                theta.apply_proc(&p1)
            }
            (Rule::IfNo, Proc::If(_, _, p2)) => {
                task.status = Status::Run;
                task.witness = None;
                task.search_types = SearchTypes::default();
                *p2
            }
            (Rule::AllAns, p) => {
                let Some(Head::All(_, template, q)) = query_head(&p) else { unreachable!() };
                let Status::Srch(stack, answers) = &mut task.status else { unreachable!() };
                let Branch { r, .. } = stack.pop().expect("an answer on top");
                let eta = mgu(&q.tuple(), &r)
                    .ok_or("R-ALL-ANS: the answer is not an instance of the query tuple")?;
                answers.insert(eta.apply(template));
                if let Some(w) = &mut task.witness {
                    w.advance(self.prog)?;
                }
                p
            }
            (Rule::AllDone, Proc::Act(Action::All(_, d, _, _), rest)) => {
                let Status::Srch(_, answers) = &task.status else { unreachable!() };
                let theta = mgu(&d, &set_of(answers)).expect("enabled");
                task.status = Status::Run;
                task.witness = None;
                task.search_types = SearchTypes::default();
                theta.apply_proc(&rest)
            }
            (Rule::GpuAll | Rule::TabAll, Proc::Act(Action::All(_, d, t, q), rest)) => {
                let a = self.bulk_answers(&t, &q)?;
                let theta = mgu(&d, &set_of(&a)).expect("enabled");
                theta.apply_proc(&rest)
            }
            (rule, p) => {
                task.proc = p;
                return Err(format!("rule {rule:?} does not apply to task {id}"));
            }
        };
        if let Some((child_id, child)) = spawned_task {
            tasks.insert(child_id, child);
        }
        Ok(label)
    }

    /// `θ = mgu(tup(ū), r)` for the answer on top of the stack; the search is discarded.
    fn first_answer(status: &mut Status, q: &Query) -> Result<Subst, String> {
        let Status::Srch(stack, _) = status else { unreachable!() };
        let top = stack.last().expect("an answer on top");
        let theta = answer_subst(q, &top.r).ok_or("the answer is not an instance of the query tuple")?;
        *status = Status::Run;
        Ok(theta)
    }
}
