//! The operational semantics of specification §3, executed literally: one function arm per
//! rule, one task step per transition.

use crate::ext::{ext, ext_at, relation_positions};
use crate::instance::{SearchTypes, instance};
use crate::search::{Branch, Pending, SUB_STEPS, Stack, Traversal, answer_subst, root, s_step};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use streamlog_check::{Checker, Delta, Gamma, gpu_eligible};
use streamlog_core::{
    Action, Actual, AllKind, Cap, ErrorValue, FutState, Instantiate, Label, Name, Outcome, ParamSubst, Pole,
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
    /// `grp(i)`, the group of the task, or `None` for `⊤` (§3.1, v0.13).
    pub group: Option<GroupId>,
}

/// A group name `h` (§3.1, v0.13). The identity of the group's first member, the task that
/// R-GROUP made, which is never reused: so `h` is fresh. Group names are not names of terms.
pub type GroupId = TaskId;

/// A group `𝔾(h) = (parent, φ!, mark)` (§3.1, v0.13).
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Group {
    /// The group of the task that made it, or `None` for `⊤`.
    pub parent: Option<GroupId>,
    /// The future whose capability the group holds and resolves when it ends.
    pub future: Name,
    /// The mark: the error of its first member that failed, or `aborted` for a group below a
    /// failed one.
    pub mark: Option<ErrorValue>,
}

/// A message `⟨v ; φ₁!,…,φₙ!⟩`: a value and the futures whose write capabilities it carries
/// (§3.1, v0.13; none before).
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Message {
    pub value: Term,
    pub caps: Vec<Name>,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Mailbox {
    pub queue: VecDeque<Message>,
    pub capacity: u32,
    /// The failure mark `mk(c)` (§3.1, v0.13): the error of the first task that failed while
    /// it could send on the channel.
    pub mark: Option<ErrorValue>,
}

/// A state `S = ⟨Φ, M, T⟩` (§3.1). `world` is the name context `Δ` under which the state
/// is typed (§4.1); it is bookkeeping and no rule reads it.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct State {
    pub futures: BTreeMap<Name, FutState>,
    pub mailboxes: BTreeMap<Name, Mailbox>,
    pub tasks: BTreeMap<TaskId, Task>,
    pub world: Delta,
    /// The groups `𝔾` (§3.1, v0.13); `grp` is the field `group` of each task.
    pub groups: BTreeMap<GroupId, Group>,
}

/// A name as it occurs in a state: a channel, a future, or an end `c⁺` or `c⁻` of a channel,
/// which are names of their own (§3.1, v0.13).
pub type Occurrence = (Name, Option<Pole>);

/// The names that occur in a term, ends with their pole.
pub(crate) fn term_names(t: &Term, out: &mut BTreeSet<Occurrence>) {
    t.any_subterm(true, |u| {
        match u {
            Term::Name(n) => {
                out.insert((n.clone(), None));
            }
            Term::End(n, p) => {
                out.insert((n.clone(), Some(*p)));
            }
            _ => {}
        }
        false
    });
}

/// `fn(P)` with ends kept apart (§1.7, §3.1): the allocated and environment names of the
/// process. A write capability `φ!` counts as an occurrence of `φ`. The placeholders of `ν`
/// binders not yet executed are not allocated names and are left out.
pub fn proc_names(p: &Proc) -> BTreeSet<Occurrence> {
    let mut out = BTreeSet::new();
    p.walk(&mut |part| match part {
        streamlog_core::Part::Term(t) => term_names(t, &mut out),
        streamlog_core::Part::Cap(Cap::Fut(n)) => {
            out.insert((n.clone(), None));
        }
        _ => {}
    });
    out.retain(|(n, _)| !matches!(n, Name::Bound(..)));
    out
}

/// `reach(S)` (§3.1, v0.13): the names of every task's process, whatever its status; the
/// names of the value of every future reached; and, for a channel reached as `c` or `c⁻`,
/// the names of its queued messages, `φ` for each capability among them.
pub fn reach(s: &State) -> BTreeSet<Occurrence> {
    let mut seen: BTreeSet<Occurrence> = BTreeSet::new();
    let mut todo: Vec<Occurrence> = s.tasks.values().flat_map(|t| proc_names(&t.proc)).collect();
    while let Some(occ) = todo.pop() {
        if !seen.insert(occ.clone()) {
            continue;
        }
        let mut more = BTreeSet::new();
        let (n, pole) = &occ;
        if pole.is_none() {
            if let Some(FutState::Some(v)) = s.futures.get(n) {
                term_names(v, &mut more);
            }
        }
        if *pole != Some(Pole::Send) {
            if let Some(m) = s.mailboxes.get(n) {
                for msg in &m.queue {
                    term_names(&msg.value, &mut more);
                    more.extend(msg.caps.iter().map(|f| (f.clone(), None)));
                }
            }
        }
        todo.extend(more.into_iter().filter(|o| !seen.contains(o)));
    }
    seen
}

/// Every name that occurs in the state: in a task's process, in the value of a bound future,
/// in a queued message (its capabilities as `φ`). A step that shrinks this set has dropped a
/// name for good; whether a channel is closed or abandoned can change only at such a step
/// (the replay of v0.13 programs, `crate::replay`, defers those steps).
pub fn held_names(s: &State) -> BTreeSet<Occurrence> {
    let mut out: BTreeSet<Occurrence> = s.tasks.values().flat_map(|t| proc_names(&t.proc)).collect();
    for f in s.futures.values() {
        if let FutState::Some(v) = f {
            term_names(v, &mut out);
        }
    }
    for m in s.mailboxes.values() {
        for msg in &m.queue {
            term_names(&msg.value, &mut out);
            out.extend(msg.caps.iter().map(|f| (f.clone(), None)));
        }
    }
    out
}

/// A channel is **closed** if neither `c` nor `c⁺` is in `reach(S)` (§3.1).
pub fn closed(reach: &BTreeSet<Occurrence>, c: &Name) -> bool {
    !reach.contains(&(c.clone(), None)) && !reach.contains(&(c.clone(), Some(Pole::Send)))
}

/// A channel is **abandoned** if neither `c` nor `c⁻` is in `reach(S)` (§3.1).
pub fn abandoned(reach: &BTreeSet<Occurrence>, c: &Name) -> bool {
    !reach.contains(&(c.clone(), None)) && !reach.contains(&(c.clone(), Some(Pole::Recv)))
}

/// A channel is **plainly abandoned** if neither `c` nor `c⁻` occurs anywhere in the state:
/// in no process, in no value stored in `Φ`, in no queued message (§3.1, v0.13.2). It is
/// then abandoned, and stays plainly abandoned. A send there must fail: R-SEND asks for the
/// channel not plainly abandoned (§3.3), so only R-SEND-GONE applies (B46).
pub fn plainly_abandoned(s: &State, c: &Name) -> bool {
    let hit = |o: &BTreeSet<Occurrence>| {
        o.contains(&(c.clone(), None)) || o.contains(&(c.clone(), Some(Pole::Recv)))
    };
    if s.tasks.values().any(|t| hit(&proc_names(&t.proc))) {
        return false;
    }
    let mut stored = BTreeSet::new();
    for f in s.futures.values() {
        if let FutState::Some(v) = f {
            term_names(v, &mut stored);
        }
    }
    for m in s.mailboxes.values() {
        for msg in &m.queue {
            term_names(&msg.value, &mut stored);
        }
    }
    !hit(&stored)
}

/// A task is **doomed** if its group has a mark (§3.3, *Groups*). A group below a marked
/// group is marked as well (§4.1, `Δ ⊢ 𝔾`), so the task's own group decides.
pub fn doomed(s: &State, task: &Task) -> bool {
    task.group.as_ref().is_some_and(|h| s.groups.get(h).is_some_and(|g| g.mark.is_some()))
}

/// The groups above `h`, `h` included, up to `⊤`.
pub fn ancestry(s: &State, h: &GroupId) -> Vec<GroupId> {
    let mut out = Vec::new();
    let mut next = Some(h.clone());
    while let Some(g) = next {
        if out.contains(&g) {
            break;
        }
        next = s.groups.get(&g).and_then(|grp| grp.parent.clone());
        out.push(g);
    }
    out
}

/// The channel name of a channel position `k`: `c`, `c⁺` or `c⁻` give `c` (`base(k)`, §3.3).
fn base(k: &Term) -> Option<&Name> {
    match k {
        Term::Name(n) | Term::End(n, _) => Some(n),
        _ => None,
    }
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
    SendGone,
    Out,
    Recv,
    RecvEmpty,
    RecvEnd,
    OnRecv,
    OnEmpty,
    OnEnd,
    OnErr,
    OnIn,
    In,
    Bind,
    WaitReady,
    WaitErr,
    WaitSusp,
    Wake,
    Proc,
    Spawn,
    Group,
    Kill,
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
            Rule::SendGone => "R-SEND-GONE",
            Rule::Out => "R-OUT",
            Rule::Recv => "R-RECV",
            Rule::RecvEmpty => "R-RECV-EMPTY",
            Rule::RecvEnd => "R-RECV-END",
            Rule::OnRecv => "R-ON-RECV",
            Rule::OnEmpty => "R-ON-EMPTY",
            Rule::OnEnd => "R-ON-END",
            Rule::OnErr => "R-ON-ERR",
            Rule::OnIn => "R-ON-IN",
            Rule::In => "R-IN",
            Rule::Bind => "R-BIND",
            Rule::WaitReady => "R-WAIT-READY",
            Rule::WaitErr => "R-WAIT-ERR",
            Rule::WaitSusp => "R-WAIT-SUSP",
            Rule::Wake => "R-WAKE",
            Rule::Proc => "R-PROC",
            Rule::Spawn => "R-SPAWN",
            Rule::Group => "R-GROUP",
            Rule::Kill => "R-KILL",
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
        let mut table = BTreeMap::new();
        for (p, sig) in &prog.preds {
            if gpu_eligible(prog, p).is_err() {
                continue;
            }
            let rows = if sig.kind == PredKind::Table {
                prog.tables.get(p).map(|rows| rows.to_rows()).unwrap_or_default()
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
            group: None,
        };
        State {
            futures: BTreeMap::new(),
            mailboxes: BTreeMap::new(),
            tasks: BTreeMap::from([(TaskId::root(), task)]),
            world: self.prog.delta0(),
            groups: BTreeMap::new(),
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
            .filter_map(|row| mgu(&out, &Term::Tup(row.clone().into())).map(|eta| eta.apply(template)))
            .collect())
    }

    /// Which transition the task `id` has in `s`. A task has at most one, except that the
    /// value of an input is chosen by the environment, and that at a send that finds room
    /// on a channel abandoned but not plainly so R-SEND applies beside the R-SEND-GONE named
    /// here (v0.13.2; `alternatives`).
    pub fn enabled(&self, s: &State, id: &TaskId) -> Enabled {
        let Some(task) = s.tasks.get(id) else { return Enabled::Stuck("no such task".into()) };
        let stuck = |why: &str| Enabled::Stuck(format!("{why}: {}", task.proc));
        // A doomed task takes no step of its own: R-WAKE if it is suspended, then R-KILL
        // (§3.3, *Groups*).
        if doomed(s, task) {
            return match task.status {
                Status::Run | Status::Srch(..) => Enabled::Step(Rule::Kill),
                _ => Enabled::Step(Rule::Wake),
            };
        }
        match &task.status {
            Status::WaitF(f) => match s.futures.get(f) {
                Some(FutState::None) => Enabled::Suspended,
                Some(_) => Enabled::Step(Rule::Wake),
                None => stuck("waiting on an unallocated future"),
            },
            Status::WaitC(c) => match s.mailboxes.get(c) {
                Some(m) if !m.queue.is_empty() => Enabled::Step(Rule::Wake),
                Some(_) if closed(&reach(s), c) => Enabled::Step(Rule::Wake),
                Some(_) => Enabled::Suspended,
                None => stuck("waiting on a channel without a mailbox"),
            },
            Status::Blk(c) => match s.mailboxes.get(c) {
                Some(m) if (m.queue.len() as u32) < m.capacity => Enabled::Step(Rule::Wake),
                Some(_) if abandoned(&reach(s), c) => Enabled::Step(Rule::Wake),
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
                Proc::On(k, ..) => match base(k).map(|c| (c, s.mailboxes.get(c))) {
                    Some((Name::Ext(base), _)) if matches!(k, Term::Name(_)) => Enabled::Input(base.clone()),
                    Some((_, Some(m))) if !m.queue.is_empty() => Enabled::Step(Rule::OnRecv),
                    Some((c, Some(m))) if closed(&reach(s), c) => {
                        Enabled::Step(if m.mark.is_none() { Rule::OnEnd } else { Rule::OnErr })
                    }
                    Some((_, Some(_))) => Enabled::Step(Rule::OnEmpty),
                    Some((_, None)) => stuck("`on` on a name without a mailbox"),
                    None => stuck("the channel position is not a name"),
                },
                Proc::Act(act, _) => match act {
                    Action::Send(k @ (Term::Name(_) | Term::End(_, Pole::Send)), t, ws) => {
                        let c = base(k).expect("a name");
                        if !t.is_ground() {
                            return stuck("no rule for a non-ground send");
                        }
                        if ws.iter().any(|w| matches!(w, Cap::Var(_))) {
                            return stuck("a send of an unsubstituted promise variable");
                        }
                        match (c, s.mailboxes.get(c)) {
                            (Name::Ext(_), _) if ws.is_empty() && matches!(k, Term::Name(_)) => {
                                Enabled::Step(Rule::Out)
                            }
                            (Name::Ext(_), _) => {
                                stuck("a send on an environment channel with an end or capabilities")
                            }
                            (_, Some(_)) if abandoned(&reach(s), c) => Enabled::Step(Rule::SendGone),
                            (_, Some(m)) if (m.queue.len() as u32) < m.capacity => Enabled::Step(Rule::Send),
                            (_, Some(_)) => Enabled::Step(Rule::SendBlk),
                            (_, None) => stuck("send on a name without a mailbox"),
                        }
                    }
                    Action::Recv(k @ (Term::Name(_) | Term::End(_, Pole::Recv)), _, _) => {
                        let c = base(k).expect("a name");
                        match (c, s.mailboxes.get(c)) {
                            (Name::Ext(base), _) if matches!(k, Term::Name(_)) => {
                                Enabled::Input(base.clone())
                            }
                            (Name::Ext(_), _) => stuck("a receive on an end of an environment channel"),
                            (_, Some(m)) if !m.queue.is_empty() => Enabled::Step(Rule::Recv),
                            (_, Some(_)) if closed(&reach(s), c) => Enabled::Step(Rule::RecvEnd),
                            (_, Some(_)) => Enabled::Step(Rule::RecvEmpty),
                            (_, None) => stuck("receive on a name without a mailbox"),
                        }
                    }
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
                    Action::Group(Cap::Fut(_), ..) => Enabled::Step(Rule::Group),
                    Action::Group(Cap::Var(_), ..) => {
                        stuck("a group through an unsubstituted promise variable")
                    }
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

    /// R-ERROR: the task is removed, and every future it still owns is poisoned with `e`.
    /// Since v0.13 every channel on which it could send, by `c` or `c⁺`, gets the mark `e`
    /// if it has none; and a task in a group is `caught(e)`: its group gets the mark `e`
    /// and every unmarked group below it the mark `aborted`. A task in no group is `err(e)`.
    fn raise(&self, s: &mut State, id: &TaskId, e: ErrorValue) -> Label {
        let task = Self::remove_poisoning(s, id, &e);
        match task.group {
            None => Label::Err(e),
            Some(h) => {
                if let Some(g) = s.groups.get_mut(&h) {
                    g.mark.get_or_insert_with(|| e.clone());
                }
                let below: Vec<GroupId> =
                    s.groups.keys().filter(|g| **g != h && ancestry(s, g).contains(&h)).cloned().collect();
                for g in below {
                    s.groups.get_mut(&g).expect("a group").mark.get_or_insert(ErrorValue::Aborted);
                }
                Label::Caught(e)
            }
        }
    }

    /// `Φ'` and `M'` of R-ERROR for the error `e`: the task is removed, the futures it owns
    /// are poisoned, the channels on which it could send are marked.
    fn remove_poisoning(s: &mut State, id: &TaskId, e: &ErrorValue) -> Task {
        let task = s.tasks.remove(id).expect("actor exists");
        for f in task.proc.fwc() {
            s.futures.insert(f, FutState::Err(e.clone()));
        }
        let names = proc_names(&task.proc);
        for (c, m) in s.mailboxes.iter_mut() {
            if m.mark.is_none()
                && (names.contains(&(c.clone(), None)) || names.contains(&(c.clone(), Some(Pole::Send))))
            {
                m.mark = Some(e.clone());
            }
        }
        task
    }

    /// Settling after a transition (§3.1, v0.13): every group without a member ends and
    /// resolves its future with `std::done` or `std::failed(⌜e⌝)`; every abandoned channel
    /// with a non-empty queue is emptied, and the futures whose capabilities its messages
    /// held become `Err(dropped)`. Once is enough.
    pub fn settle(s: &mut State) {
        if !s.groups.is_empty() {
            let mut live = BTreeSet::new();
            for task in s.tasks.values() {
                if let Some(h) = &task.group {
                    live.extend(ancestry(s, h));
                }
            }
            let ended: Vec<GroupId> = s.groups.keys().filter(|h| !live.contains(*h)).cloned().collect();
            for h in ended {
                let g = s.groups.remove(&h).expect("a group");
                s.futures.insert(g.future, FutState::Some(ErrorValue::outcome(g.mark.as_ref())));
            }
        }
        if s.mailboxes.values().any(|m| !m.queue.is_empty()) {
            let reach = reach(s);
            let mut dropped = Vec::new();
            for (c, m) in s.mailboxes.iter_mut() {
                if !m.queue.is_empty() && abandoned(&reach, c) {
                    for msg in m.queue.drain(..) {
                        dropped.extend(msg.caps);
                    }
                }
            }
            for f in dropped {
                s.futures.insert(f, FutState::Err(ErrorValue::Dropped));
            }
        }
    }

    /// Every program transition the task `id` may take in `s`: the one `enabled` names, and
    /// at a send that finds room on a channel that is abandoned but not plainly so, R-SEND
    /// beside R-SEND-GONE (§3.3, v0.13.2; §4.5, R39). `enabled` names R-SEND-GONE there, so
    /// a scheduler that always takes the step `enabled` names is fair (§3.7, clause (iii));
    /// the exploration of every interleaving takes both.
    pub fn alternatives(&self, s: &State, id: &TaskId) -> Vec<Rule> {
        match self.enabled(s, id) {
            Enabled::Step(Rule::SendGone) if self.send_goes_through(s, id) => {
                vec![Rule::SendGone, Rule::Send]
            }
            Enabled::Step(rule) => vec![rule],
            _ => Vec::new(),
        }
    }

    /// Whether R-SEND applies to the task's send although its channel is abandoned: the
    /// mailbox has room and the channel is not plainly abandoned (§3.3, v0.13.2).
    fn send_goes_through(&self, s: &State, id: &TaskId) -> bool {
        let Some(task) = s.tasks.get(id) else { return false };
        let Proc::Act(Action::Send(k, _, _), _) = &task.proc else { return false };
        let Some(c) = base(k) else { return false };
        s.mailboxes.get(c).is_some_and(|m| (m.queue.len() as u32) < m.capacity) && !plainly_abandoned(s, c)
    }

    /// Takes the transition `rule` of task `id`, which must be one of its `alternatives`.
    pub fn step_with(&self, s: &mut State, id: &TaskId, rule: Rule) -> Result<Fired, String> {
        if !self.alternatives(s, id).contains(&rule) {
            return Err(format!("task {id} has no {rule} enabled"));
        }
        let label = self.apply(s, id, rule, None)?;
        Self::settle(s);
        Ok(Fired { actor: id.clone(), rule, label })
    }

    /// Takes the transition of task `id`. `input` supplies the value of an R-IN step and
    /// must be absent otherwise.
    pub fn step(&self, s: &mut State, id: &TaskId, input: Option<&Term>) -> Result<Fired, String> {
        let rule = match (self.enabled(s, id), input) {
            (Enabled::Step(rule), None) => rule,
            (Enabled::Input(_), Some(_)) if matches!(s.tasks[id].proc, Proc::On(..)) => Rule::OnIn,
            (Enabled::Input(_), Some(_)) => Rule::In,
            (Enabled::Input(c), None) => return Err(format!("task {id} needs an input on `{c}`")),
            (Enabled::Step(_), Some(_)) => {
                return Err(format!("task {id} is not at a receive on an environment channel"));
            }
            (Enabled::Suspended, _) => return Err(format!("task {id} is suspended and has no enabled wake")),
            (Enabled::Stuck(why), _) => return Err(format!("task {id} is stuck: {why}")),
        };
        let label = self.apply(s, id, rule, input)?;
        Self::settle(s);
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
                    group: task.group.clone(),
                };
                s.tasks.insert(id.left(), child(*p));
                s.tasks.insert(id.right(), child(*q));
                return Ok(Label::Tau);
            }
            Rule::UnifyFail | Rule::OnceNo | Rule::AllFail | Rule::GpuFail | Rule::TabFail => {
                return Ok(self.raise(s, id, ErrorValue::Fail));
            }
            // R-SEND-GONE: a send on an abandoned channel.
            Rule::SendGone => return Ok(self.raise(s, id, ErrorValue::Closed)),
            // R-RECV-END and R-ON-ERR: the end of a stream, with or without a mark.
            Rule::RecvEnd | Rule::OnErr => {
                let k = match &s.tasks[id].proc {
                    Proc::Act(Action::Recv(k, ..), _) | Proc::On(k, ..) => k,
                    _ => unreachable!(),
                };
                let c = base(k).expect("a name").clone();
                let e = match &s.mailboxes[&c].mark {
                    None => ErrorValue::Closed,
                    Some(e) => ErrorValue::Poisoned(Box::new(e.clone())),
                };
                return Ok(self.raise(s, id, e));
            }
            // R-KILL: a doomed task is removed silently; what it owns is poisoned with
            // `aborted`, the channels it could send on are marked `aborted`.
            Rule::Kill => {
                Self::remove_poisoning(s, id, &ErrorValue::Aborted);
                return Ok(Label::Tau);
            }
            Rule::WaitErr => {
                let task = &s.tasks[id];
                let Proc::Act(Action::Wait(Term::Name(f), _), _) = &task.proc else { unreachable!() };
                let Some(FutState::Err(e)) = s.futures.get(f).cloned() else { unreachable!() };
                return Ok(self.raise(s, id, ErrorValue::Poisoned(Box::new(e))));
            }
            _ => {}
        }

        let State { futures, mailboxes, tasks, world, groups } = s;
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
                mailboxes.insert(fresh.clone(), Mailbox { queue: VecDeque::new(), capacity, mark: None });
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
            (Rule::Send, Proc::Act(Action::Send(k, t, ws), rest)) => {
                // The capabilities leave the process and are held by the mailbox.
                let caps = ws
                    .into_iter()
                    .map(|w| match w {
                        Cap::Fut(f) => f,
                        Cap::Var(_) => unreachable!("enabled"),
                    })
                    .collect();
                let c = base(&k).expect("enabled");
                mailboxes.get_mut(c).expect("enabled").queue.push_back(Message { value: t, caps });
                *rest
            }
            (Rule::SendBlk, p @ Proc::Act(Action::Send(..), _)) => {
                let Proc::Act(Action::Send(k, ..), _) = &p else { unreachable!() };
                task.status = Status::Blk(base(k).expect("enabled").clone());
                p
            }
            (Rule::Out, Proc::Act(Action::Send(Term::Name(Name::Ext(ref c)), t, _), rest)) => {
                label = Label::Out(c.clone(), t);
                *rest
            }
            (Rule::Recv, Proc::Act(Action::Recv(k, x, ys), rest)) => {
                let c = base(&k).expect("enabled");
                let msg = mailboxes.get_mut(c).expect("enabled").queue.pop_front().expect("nonempty");
                Self::received(x, &ys, msg)?.apply_proc(&rest)
            }
            (Rule::OnRecv, Proc::On(k, x, ys, p, _)) => {
                let c = base(&k).expect("enabled");
                let msg = mailboxes.get_mut(c).expect("enabled").queue.pop_front().expect("nonempty");
                Self::received(x, &ys, msg)?.apply_proc(&p)
            }
            (Rule::OnEnd, Proc::On(_, _, _, _, q)) => *q,
            (Rule::RecvEmpty, p @ Proc::Act(Action::Recv(..), _)) | (Rule::OnEmpty, p @ Proc::On(..)) => {
                let (Proc::Act(Action::Recv(k, ..), _) | Proc::On(k, ..)) = &p else { unreachable!() };
                task.status = Status::WaitC(base(k).expect("enabled").clone());
                p
            }
            (Rule::OnIn, Proc::On(Term::Name(Name::Ext(ref c)), x, ys, p, q)) => {
                let c = c.clone();
                let v = input.expect("an input value").clone();
                let payload = self.prog.ext_payload(&c).ok_or("R-ON-IN: not an environment channel")?;
                if let Err(why) = self.checker.check(&Gamma::new(), &Delta::new(), &v, payload) {
                    task.proc = Proc::On(Term::Name(Name::Ext(c.clone())), x, ys, p, q);
                    return Err(format!(
                        "R-ON-IN: the environment may supply only values of the payload type: {why}"
                    ));
                }
                label = Label::In(c, v.clone());
                Subst::single(x, v).apply_proc(&p)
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
                    group: task.group.clone(),
                };
                spawned_task = Some((id.spawned(task.spawned), child));
                task.spawned += 1;
                *rest
            }
            // R-GROUP: R-SPAWN into a new group `h` below the maker's, which holds `φ!`.
            (Rule::Group, Proc::Act(Action::Group(Cap::Fut(f), q, es), rest)) => {
                let child_id = id.spawned(task.spawned);
                groups.insert(child_id.clone(), Group { parent: task.group.clone(), future: f, mark: None });
                let child = Task {
                    proc: Proc::act(Action::Call(q, es), Proc::Nil),
                    status: Status::Run,
                    supply: Supply::default(),
                    spawned: 0,
                    var_types: BTreeMap::new(),
                    witness: None,
                    search_types: SearchTypes::default(),
                    pending: None,
                    group: Some(child_id.clone()),
                };
                spawned_task = Some((child_id, child));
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

    /// `[x ↦ v, ȳ ↦ φ̄!]` of R-RECV and R-ON-RECV: the value and the capabilities of the
    /// message, in place of the binders.
    fn received(x: Var, ys: &[Var], msg: Message) -> Result<ParamSubst, String> {
        if ys.len() != msg.caps.len() {
            return Err(format!(
                "R-RECV: the message carries {} capabilities and the receive binds {}",
                msg.caps.len(),
                ys.len()
            ));
        }
        let mut theta = ParamSubst::default();
        theta.vals.0.insert(x, msg.value);
        for (y, f) in ys.iter().zip(msg.caps) {
            theta.caps.insert(y.clone(), Cap::Fut(f));
        }
        Ok(theta)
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
