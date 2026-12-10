//! The operational semantics of specification §3, executed literally: one function arm per
//! rule, one task step per transition.

use crate::ext::ext;
use crate::search::{Branch, Stack, Traversal, answer_subst, root, s_step};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use streamlog_check::{Checker, Delta, Gamma, gpu_eligible};
use streamlog_core::{
    Action, Actual, AllKind, Cap, ErrorValue, FutState, Infer, Instantiate, Label, Name, Outcome, ParamSubst,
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
    /// Loads a well-typed program: computes `ext(p)` for its GPU-eligible predicates.
    pub fn new(prog: &'p Program) -> Result<Machine<'p>, String> {
        let mut table = BTreeMap::new();
        for (p, sig) in &prog.preds {
            if gpu_eligible(prog, p).is_ok() {
                let rows = if sig.kind == PredKind::Table {
                    prog.tables.get(p).cloned().unwrap_or_default()
                } else {
                    ext(prog, p)?
                };
                table.insert(p.clone(), rows);
            }
        }
        Ok(Machine { prog, checker: Checker::new(prog), ext: table })
    }

    /// The instance of a procedure call, found from the types of its actuals in the task and
    /// the world (§1.9), or `None` if the procedure has no type parameters. An instance the
    /// actuals leave open is closed with `int`: any instance types the step (Lemma 10(b)).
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
        let mut inf = Infer::new(&self.prog.datas);
        let sigma = inf.fresh_instance(&params);
        // Pairs of a term and the type it must have, on a stack: a value may be deeper than
        // the thread's stack. A clash cannot happen in a well-typed state, and the validator
        // would report the state if it did.
        let mut work: Vec<(&Term, Ty)> = Vec::new();
        for (e, ty) in es.iter().zip(&tys) {
            let expected = ty.instantiate(&sigma);
            match e {
                Actual::Term(t) => work.push((t, expected)),
                Actual::Cap(Cap::Fut(f)) => {
                    if let Some(Ty::Fut(payload)) = world.get(f) {
                        let _ = inf.unify(payload, &expected);
                    }
                }
                Actual::Cap(Cap::Var(_)) => {}
            }
        }
        while let Some((t, expected)) = work.pop() {
            match t {
                Term::Var(x) => {
                    if let Some(ty) = var_types.get(x) {
                        let _ = inf.unify(ty, &expected);
                    }
                }
                Term::Int(_) => {
                    let _ = inf.require_numeric(&expected);
                }
                Term::Rat(_) => {
                    let _ = inf.unify(&expected, &Ty::Rat);
                }
                Term::Str(_) => {
                    let _ = inf.unify(&expected, &Ty::Str);
                }
                Term::Name(n) => {
                    let ty = match n {
                        Name::Ext(c) => self.prog.ext_payload(c).map(|p| Ty::ch(p.clone())),
                        _ => world.get(n).cloned(),
                    };
                    if let Some(ty) = ty {
                        let _ = inf.unify(&ty, &expected);
                    }
                }
                Term::Ctor(c, args) => {
                    if let Some((decl, _, arg_tys)) = self.prog.ctor(&c.name) {
                        let inner = inf.fresh_instance(&decl.params);
                        let own = Ty::Data(decl.name.clone(), inner.iter().map(|(_, t)| t.clone()).collect());
                        let _ = inf.unify(&own, &expected);
                        work.extend(args.iter().zip(arg_tys.iter().map(|t| t.instantiate(&inner))));
                    }
                }
                Term::Set(elems) => {
                    let elem = inf.fresh(true, false);
                    let _ = inf.unify(&Ty::set(elem.clone()), &expected);
                    work.extend(elems.iter().map(|e| (e, elem.clone())));
                }
                Term::Asc(b) => {
                    let _ = inf.unify(&b.1, &expected);
                    work.push((&b.0, b.1.clone()));
                }
                Term::Tup(_) => {}
            }
        }
        inf.read_literals();
        inf.close_with_int();
        Some(sigma.into_iter().map(|(p, t)| (p, inf.resolve(&t))).collect())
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
        };
        State {
            futures: BTreeMap::new(),
            mailboxes: BTreeMap::new(),
            tasks: BTreeMap::from([(TaskId::root(), task)]),
            world: self.prog.delta0(),
        }
    }

    /// `A = { tη | ā ∈ ext(p), η = mgu(ū, ā) exists }` of R-TAB-ALL and R-GPU-ALL.
    fn bulk_answers(&self, template: &Term, q: &Query) -> Result<BTreeSet<Term>, String> {
        let rows = self
            .ext
            .get(&q.pred)
            .ok_or_else(|| format!("`{}` has no extension: it is not GPU-eligible", q.pred))?;
        let args = q.tuple();
        Ok(rows
            .iter()
            .filter_map(|row| mgu(&args, &Term::Tup(row.clone())).map(|eta| eta.apply(template)))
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
                Proc::Act(act, _) => match act {
                    Action::Send(Term::Name(c), t) => {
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
                    Action::Recv(Term::Name(c), _) => match (c, s.mailboxes.get(c)) {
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
            (Rule::NewC, Proc::NewChan(c, ty, capacity, rest)) => {
                let Name::Bound(base, n) = &c else {
                    return Err("R-NEWC: the binder is not a placeholder".into());
                };
                let fresh = Name::Alloc(base.clone(), id.clone(), *n);
                mailboxes.insert(fresh.clone(), Mailbox { queue: VecDeque::new(), capacity });
                world.insert(fresh.clone(), Ty::ch(ty));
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
            (Rule::Send, Proc::Act(Action::Send(Term::Name(ref c), t), rest)) => {
                mailboxes.get_mut(c).expect("enabled").queue.push_back(t);
                *rest
            }
            (Rule::SendBlk, p @ Proc::Act(Action::Send(..), _)) => {
                let Proc::Act(Action::Send(Term::Name(c), _), _) = &p else { unreachable!() };
                task.status = Status::Blk(c.clone());
                p
            }
            (Rule::Out, Proc::Act(Action::Send(Term::Name(Name::Ext(ref c)), t), rest)) => {
                label = Label::Out(c.clone(), t);
                *rest
            }
            (Rule::Recv, Proc::Act(Action::Recv(Term::Name(ref c), x), rest)) => {
                let v = mailboxes.get_mut(c).expect("enabled").queue.pop_front().expect("nonempty");
                Subst::single(x, v).apply_proc(&rest)
            }
            (Rule::RecvEmpty, p @ Proc::Act(Action::Recv(..), _)) => {
                let Proc::Act(Action::Recv(Term::Name(c), _), _) = &p else { unreachable!() };
                task.status = Status::WaitC(c.clone());
                p
            }
            (Rule::In, Proc::Act(Action::Recv(Term::Name(Name::Ext(ref c)), x), rest)) => {
                let c = c.clone();
                let v = input.expect("an input value").clone();
                // ·;· ⊢ v : τ — the typing world of an input is the empty world (§3.2).
                let payload = self.prog.ext_payload(&c).ok_or("R-IN: not an environment channel")?;
                if let Err(why) = self.checker.check(&Gamma::new(), &Delta::new(), &v, payload) {
                    task.proc = Proc::Act(Action::Recv(Term::Name(Name::Ext(c.clone())), x), rest);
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
                task.status = Status::Srch(root(&q), BTreeSet::new());
                task.witness = Some(Traversal::start(&q, task.supply.clone()));
                p
            }
            (Rule::Search, p) => {
                let Status::Srch(stack, _) = &mut task.status else { unreachable!() };
                s_step(self.prog, stack, &mut task.supply)?;
                if let Some(w) = &mut task.witness {
                    w.advance(self.prog)?;
                }
                p
            }
            (Rule::OnceYes, Proc::Act(Action::Once(q), rest)) => {
                let theta = Self::first_answer(&mut task.status, &q)?;
                task.witness = None;
                theta.apply_proc(&rest)
            }
            (Rule::IfYes, Proc::If(q, p1, _)) => {
                let theta = Self::first_answer(&mut task.status, &q)?;
                task.witness = None;
                theta.apply_proc(&p1)
            }
            (Rule::IfNo, Proc::If(_, _, p2)) => {
                task.status = Status::Run;
                task.witness = None;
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
