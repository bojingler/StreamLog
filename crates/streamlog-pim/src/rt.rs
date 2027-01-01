//! What the workers share: the resources (futures, channels, environment channels), the
//! shared run queue beside the workers' own ones, the census from which halting is detected,
//! and the events of the run.
//!
//! **Where a task is.** A task is owned by exactly one place at a time: the worker that
//! runs it, a run queue, the wait queue of the future or channel it is suspended on, the
//! environment channel it is parked on (§5, F3), or the batcher while its `@gpu all`
//! request is pending. Nothing else refers to it.
//!
//! **The wake protocol** (§5, F4 to F6). Each resource has one lock. An enabling operation
//! changes the resource and, under the same lock, takes the waiters it wakes out of the
//! wait queue and gives them status `run`: that is the logical wake, R-WAKE. Putting them
//! on the run queue, the physical dispatch, happens after the lock is released. A task
//! that suspends checks the condition and enters the wait queue under the same lock, so it
//! cannot miss the operation that would have woken it. A resolved future wakes all its
//! waiters; a message wakes one receiver and a freed slot one sender, each from the head
//! of a first-in first-out queue, and a task that suspends again enters at the tail.
//!
//! **Halting** (§4.4). The census counts the tasks that exist, the *active* ones (status
//! `run` or `srch`, and not parked on an environment channel) and the parked ones. Only an
//! active task can make another task active, and the wake above is counted before the
//! lock is released, so the count of active tasks reaches zero exactly when no task has a
//! transition of its own. At that moment the state is terminal (`✓` if no task is left,
//! `δ` otherwise) or quiescent (some task is parked), and it stays so until the
//! environment supplies an input. The counts are atomic, since tasks come, wait and go all the
//! time and a lock around each step would hold up every worker. The census's lock is taken by the
//! task that brings the number of active tasks to zero, which then looks at the state, and
//! by whoever raises it from zero: so nothing moves while the state is looked at. A worker
//! counts some tasks in advance and settles before it waits for work ([`Credit`]): until
//! then the number of active tasks does not reach zero.
//!
//! **Bulk queries** (§5, *GPU phases*). A task at a `@gpu all` query hands its request,
//! and itself, to the batcher; it is still in status `run` and still counted as active,
//! because the pending batch contributes nothing to the state (§4.1). A batch is evaluated
//! when it is full, when its oldest request has waited `t_flush`, or when no task is
//! runnable: a worker that finds the run queue empty while no other worker is in a turn
//! evaluates what is pending. The task comes back to the run queue with its answer and
//! takes its transition, R-GPU-ALL or R-GPU-FAIL, in its next turn.
//!
//! Lock order: a resource (several, in the order of their numbers) or an environment channel,
//! then the books (`crate::holders`), then the census, then the events or the shared run queue,
//! then a worker's own queue (`crate::lanes`), then the state of the batcher. No lock is taken
//! in the other direction; the batcher delivers answers while it holds no lock.

use crate::Config;
use crate::code::{CProc, Code, NodeId};
use crate::lanes::{self, Credit, Elsewhere, Lane};
use crate::orpar::{Job, Record};
use crate::sync::{Apart, AtomicBool, AtomicU64, Condvar, Latch, Lock, Mutex, MutexGuard, Ordering, fence};
use crate::table::Table;
use crate::task::{Status, Task};
use std::collections::{BTreeMap, VecDeque};
use std::sync::{Arc, PoisonError, Weak};
use std::time::{Duration, Instant};
use streamlog_core::{ErrorValue, FutState, Label, Outcome, Symbol, Term};
use streamlog_delta::{Answer, Batcher, Delivery, Request};
use streamlog_harness::{Entry, Query, SharedLog};

/// Locks a `Mutex` or a `Latch`; a panic of another holder does not make the data unusable here.
pub fn lock<L: Lock>(m: &L) -> L::Guard<'_> {
    m.guard()
}

/// The same for a lock that every worker takes all the time and nobody holds for long: it tries
/// for a moment before it sleeps, because to put a thread to sleep and wake it again takes
/// many times as long as the lock is held.
fn lock_soon<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    #[cfg(not(loom))]
    for _ in 0..SPINS {
        match m.try_lock() {
            Ok(guard) => return guard,
            Err(std::sync::TryLockError::Poisoned(guard)) => return guard.into_inner(),
            Err(std::sync::TryLockError::WouldBlock) => std::hint::spin_loop(),
        }
    }
    lock(m)
}

/// The promise of a part of a search to a waiting worker ([`Shared::wants_work`]).
pub struct Promise<'a>(&'a Shared);

impl Drop for Promise<'_> {
    fn drop(&mut self) {
        self.0.promised.fetch_sub(1, Ordering::SeqCst);
    }
}

/// Adds `n` to a count that satisfies `may`, and says whether it did.
fn raise(count: &AtomicU64, n: u64, may: impl Fn(u64) -> bool) -> bool {
    let mut now = count.load(Ordering::SeqCst);
    while may(now) {
        match count.compare_exchange(now, now + n, Ordering::SeqCst, Ordering::SeqCst) {
            Ok(_) => return true,
            Err(other) => now = other,
        }
    }
    false
}

/// How often [`Shared::watch`] looks before the last time: for ten or twenty microseconds. (Under
/// loom it looks once in all: a loop that waits multiplies the interleavings, and adds none.)
const LOOKS: u32 = if cfg!(loom) { 0 } else { 1_000 };

/// How often [`lock_soon`] tries.
#[cfg(not(loom))]
const SPINS: u32 = 200;

pub struct Fut {
    pub id: u32,
    pub base: Symbol,
    pub inner: Latch<FutInner>,
}

pub struct FutInner {
    pub state: FutState,
    /// The tasks in status `waitf` on this future.
    pub waiters: Vec<Box<Task>>,
}

pub struct Chan {
    pub id: u32,
    pub base: Symbol,
    pub capacity: usize,
    pub inner: Latch<ChanInner>,
}

/// A message in a mailbox: a value and the futures whose write capabilities it carries
/// (v0.13; none before). While it is queued the mailbox holds them.
#[derive(Clone, Debug)]
pub struct Message {
    pub value: Term,
    pub caps: Vec<u32>,
}

pub struct ChanInner {
    pub queue: VecDeque<Message>,
    /// The failure mark `mk(c)` (v0.13): the error of the first task that failed while it
    /// could send on the channel. Read at the end of the stream only.
    pub mark: Option<ErrorValue>,
    /// The tasks in status `waitc`, first-in first-out.
    pub receivers: VecDeque<Box<Task>>,
    /// The tasks in status `blk`, first-in first-out.
    pub senders: VecDeque<Box<Task>>,
    /// Record and replay (`Config::recording`): the R-SEND (`true`) and R-RECV steps on the
    /// channel, in their order, with the task of each.
    pub log: Vec<(streamlog_core::TaskId, bool)>,
}

#[derive(Clone)]
pub enum Resource {
    Fut(Arc<Fut>),
    Chan(Arc<Chan>),
}

/// The tasks parked at a receive on one environment channel (F3), first-in first-out.
#[derive(Default)]
pub struct ExtChan {
    pub parked: VecDeque<Box<Task>>,
}

/// The counts of the census (`Census`), as the workers keep them: never too low, and exact when
/// no worker is in a turn ([`Credit`]).
struct Counts {
    live: Apart<AtomicU64>,
    active: Apart<AtomicU64>,
    parked: AtomicU64,
}

/// How many tasks a worker counts in advance ([`Credit`]); it keeps at most twice as many. (One
/// under loom.)
const CREDIT: u64 = if cfg!(loom) { 1 } else { 32 };

/// What the lock of the census guards: how the run ended, and whether its present standstill
/// has been reported.
#[derive(Default)]
struct Verdict {
    errors: bool,
    halted: Option<Outcome>,
    stopped: Option<Stop>,
    /// `Event::Quiescent` has been reported since a task was last active.
    quiet: bool,
}

/// The counts from which halting is detected, and how the run ended.
#[derive(Clone, Debug, Default)]
pub struct Census {
    /// Tasks that exist.
    pub live: usize,
    /// Tasks in status `run` or `srch` that are not parked on an environment channel.
    pub active: usize,
    /// Tasks parked at a receive on an environment channel.
    pub parked: usize,
    /// An `err` label has been emitted.
    pub errors: bool,
    pub halted: Option<Outcome>,
    /// The run was stopped: a resource limit, or a state for which there is no rule.
    pub stopped: Option<Stop>,
}

/// Why the implementation stopped a run that had not halted.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Stop {
    /// A resource limit was hit (§5, X5).
    Resource(String),
    /// A task reached a state for which the specification has no rule. Unreachable from a
    /// well-typed program (Theorem 2).
    Fault(String),
}

/// What the diagnostics say about one task that exists.
#[derive(Clone, Debug)]
pub struct Remaining {
    /// The task's identity as the reference machine has it (`Task::path`), so that the
    /// reports of the two machines name the same task the same way.
    pub id: streamlog_core::TaskId,
    pub status: Status,
    pub node: NodeId,
    /// The futures whose write capability the task holds.
    pub owned: Vec<u32>,
}

impl Remaining {
    fn of(task: &Task) -> Remaining {
        Remaining { id: task.path.id(), status: task.status, node: task.node, owned: task.owned.clone() }
    }
}

/// What the host of a run observes.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Event {
    /// A visible label of a task: `c!v` or `err(e)`.
    Label(Label),
    /// The state has become quiescent (§4.4): the run waits for the environment.
    Quiescent,
    /// The budget of transitions of the run (`Config::budget`) is spent: no task moves
    /// until `Machine::resume` grants more. Not an outcome; the run goes on after it.
    Paused,
    /// The run has halted with this outcome.
    Halt(Outcome),
    Stopped(Stop),
}

/// Who waits for the answer to a staged request.
pub enum Waiter {
    /// A task under the workers. It comes back to the run queue with its answer.
    Task(Box<Task>),
    /// The labelled task with this index under the controlled harness, which holds the
    /// task itself: the answer is kept back until the commit of the query (§5.1).
    Label(usize),
}

/// The batching backend of `@gpu all`.
pub struct Bulk {
    pub batcher: Batcher<Waiter>,
    /// Test mode: the batch record and the test event sequence (§5.1).
    pub record: Option<SharedLog>,
    /// The answers for labelled tasks that have not been committed yet.
    ready: Mutex<BTreeMap<usize, Answer>>,
    arrived: Condvar,
}

/// What a worker runs: a turn of a task, or a turn of a job of a task's `all`.
pub enum Work {
    Task(Box<Task>),
    Job(Box<Job>),
}

/// The shared run queue. The tasks that workers make runnable go to their own ones
/// ([`crate::lanes`]).
#[derive(Default)]
struct RunQueue {
    tasks: VecDeque<Box<Task>>,
    /// The jobs of or-parallel searches that no worker runs at the moment, oldest first.
    /// A worker takes one only when no task is waiting.
    jobs: VecDeque<Box<Job>>,
    /// The workers that are in a turn, or between two turns without having looked here. Only
    /// they and the holder of this lock take tasks from the lanes.
    busy: usize,
    /// The workers that sleep until there is work, those of a run whose budget is spent among
    /// them, and how many of them have been called.
    asleep: usize,
    called: usize,
    /// The workers that no thread has been started for yet: the last ones by their numbers.
    unstarted: usize,
    /// A worker looks whether a task comes ([`Shared::watch`]), and looks here again afterwards.
    watched: bool,
}

#[derive(Default)]
struct Events {
    /// Every visible label so far, inputs included, in order.
    trace: Vec<Label>,
    /// With `Config::recording`: the task of each label of `trace`.
    by: Vec<streamlog_core::TaskId>,
    /// What the host has not taken yet.
    pending: VecDeque<Event>,
    /// How many threads of the host wait for an event, and how many workers for the host to take
    /// some: only they are woken, since that costs more than all the rest of an event.
    awaited: usize,
    held_up: usize,
    /// The host is to look at something else ([`Shared::nudge`]).
    nudged: bool,
}

pub struct Shared {
    pub code: Arc<Code>,
    pub config: Config,
    /// What the workers counted, added as each ends (`crate::counters`).
    pub counters: Mutex<crate::counters::Counters>,
    /// With `Config::recording`: the channels each task allocated, in the order of the
    /// allocations (record and replay, W4).
    pub allocations: Mutex<Vec<(streamlog_core::TaskId, u32, bool)>>,
    /// In a recorded run, how many steps each member of a group has taken that the failure of
    /// another member would have kept from it and that no other entry shows ([`Shared::did`]).
    pub effects: Mutex<BTreeMap<streamlog_core::TaskId, u32>>,
    resources: Table,
    /// A collection of the table is wanted (W5): no work is handed out, and the worker
    /// that ends the last turn collects (`Shared::next_work`).
    collect_wanted: AtomicBool,
    /// A worker is collecting.
    collecting: AtomicBool,
    /// The futures and channels that may have waiters or queued messages, for programs with
    /// ends, capabilities in messages or groups (`None` otherwise): settling and the wake of
    /// doomed tasks visit these instead of the whole table (`Shared::note_busy`).
    busy: Option<Mutex<std::collections::HashSet<u32>>>,
    pub ext: Vec<Mutex<ExtChan>>,
    counts: Counts,
    census: Mutex<Verdict>,
    events: Mutex<Events>,
    events_ready: Condvar,
    /// The host took an event (`Config::max_pending`).
    events_taken: Condvar,
    /// How many events the host has not taken: written under their lock, read without it.
    unread: Apart<AtomicU64>,
    /// How often [`Shared::watch`] looks.
    looks: u32,
    /// The run queues of the workers, by their numbers.
    lanes: Vec<Lane>,
    queue: Apart<Mutex<RunQueue>>,
    /// A sleeping worker has been called for the tasks in the lanes and has not looked yet: no
    /// other need be called ([`Shared::call`]).
    called: Apart<AtomicBool>,
    /// The number of tasks on the shared run queue: written under its lock, read without it.
    queued: AtomicU64,
    /// The workers waiting for work, and the jobs waiting for a worker: written under the
    /// lock of the run queue, read without it.
    idle: Apart<AtomicU64>,
    /// Starts the worker of a number ([`Shared::start_when_needed`]).
    starter: std::sync::OnceLock<Box<dyn Fn(u64) + Send + Sync>>,
    spare: AtomicU64,
    /// The parts that searches are splitting off for a waiting worker at the moment
    /// ([`Shared::wants_work`]).
    promised: AtomicU64,
    /// The jobs that searches have handed over (`orpar`): a counter for tests and
    /// measurements, no part of the protocol, so a standard atomic also under loom.
    pub splits: std::sync::atomic::AtomicU64,
    /// Of those, the ones that a job handed to its waiting owner (`orpar::answer`), and the
    /// jobs that handed over themselves: counters for tests, like `splits`.
    pub answered: [std::sync::atomic::AtomicU64; 2],
    work: Condvar,
    stopping: AtomicBool,
    /// The transitions the run may still take (`Config::budget`); `u64::MAX` without a
    /// budget. Taken a turn at a time (`grant`), and what a turn did not use is given back.
    remaining: AtomicU64,
    /// The pause that the spent budget brought has been reported (`Event::Paused`).
    paused: AtomicBool,
    /// The host asked a run with a budget to pause now (`hold`): no transition is granted
    /// until `resume`, as if the budget were spent.
    held: AtomicBool,
    /// The futures that the initial task allocated before it split, by name (`inspect`).
    prefix: Mutex<BTreeMap<Symbol, u32>>,
    task_ids: Apart<AtomicU64>,
    /// How many tasks a worker counts in advance. None if the limit on tasks is small, which
    /// such a count would make inexact.
    credit: u64,
    /// `None`: there are no batches, and `@gpu all` is evaluated at its own transition.
    pub bulk: Option<Bulk>,
    /// The books of who holds which names, for programs that use ends or capabilities in
    /// messages (`crate::holders`); `None` otherwise.
    pub holders: Option<crate::holders::Registry>,
}

impl Shared {
    pub fn new(code: Arc<Code>, config: Config) -> Arc<Shared> {
        let ext = code.ext.iter().map(|_| Mutex::new(ExtChan::default())).collect();
        let budget = config.budget.unwrap_or(u64::MAX);
        let tracking = code.tracking;
        let watching = tracking || code.nodes.iter().any(|n| matches!(n, CProc::Group(..)));
        let recording = config.recording;
        let lanes = (0..config.workers.max(1)).map(|_| Lane::new()).collect();
        // Recorded runs name resources by number, and the controlled harness (no workers)
        // holds tasks itself: neither collects.
        let collect_at = match config.collect {
            Some(min) if !config.recording && config.workers > 0 => min.max(1),
            _ => usize::MAX,
        };
        // One by one where the numbers show.
        let in_order = config.recording || config.workers <= 1;
        let resources = Table::new(config.workers, collect_at, in_order);
        let credit = if config.workers > 1 && config.max_tasks >= 1 << 16 { CREDIT } else { 0 };
        Arc::new_cyclic(|me: &Weak<Shared>| {
            let bulk = config.batch.map(|policy| {
                let engine = config.engine.clone().unwrap_or_else(|| code.default_engine());
                let me = me.clone();
                let deliver = move |waiter, delivery| {
                    if let Some(rt) = me.upgrade() {
                        rt.delivered(waiter, delivery);
                    }
                };
                let batcher =
                    Batcher::new(engine, Some(code.stand_in()), policy, config.record.clone(), deliver);
                if config.batches {
                    batcher.keep_view();
                }
                Bulk {
                    batcher,
                    record: config.record.clone(),
                    ready: Mutex::new(BTreeMap::new()),
                    arrived: Condvar::new(),
                }
            });
            Shared {
                code,
                config,
                counters: Mutex::new(crate::counters::Counters::default()),
                allocations: Mutex::new(Vec::new()),
                effects: Mutex::new(BTreeMap::new()),
                resources,
                collect_wanted: AtomicBool::new(false),
                collecting: AtomicBool::new(false),
                busy: watching.then(|| Mutex::new(std::collections::HashSet::new())),
                ext,
                counts: Counts {
                    live: Apart(AtomicU64::new(0)),
                    active: Apart(AtomicU64::new(0)),
                    parked: AtomicU64::new(0),
                },
                census: Mutex::new(Verdict::default()),
                events: Mutex::new(Events::default()),
                events_ready: Condvar::new(),
                events_taken: Condvar::new(),
                unread: Apart(AtomicU64::new(0)),
                looks: if streamlog_memory::processors() > 1 { LOOKS } else { 0 },
                lanes,
                called: Apart(AtomicBool::new(false)),
                queue: Apart(Mutex::new(RunQueue::default())),
                queued: AtomicU64::new(0),
                idle: Apart(AtomicU64::new(0)),
                starter: std::sync::OnceLock::new(),
                spare: AtomicU64::new(0),
                promised: AtomicU64::new(0),
                splits: std::sync::atomic::AtomicU64::new(0),
                answered: Default::default(),
                work: Condvar::new(),
                stopping: AtomicBool::new(false),
                remaining: AtomicU64::new(budget),
                paused: AtomicBool::new(false),
                held: AtomicBool::new(false),
                prefix: Mutex::new(BTreeMap::new()),
                task_ids: Apart(AtomicU64::new(0)),
                credit,
                holders: tracking.then(|| crate::holders::Registry::new(recording)),
                bulk,
            }
        })
    }

    pub fn next_task_id(&self) -> u64 {
        lanes::number(|n| self.task_ids.fetch_add(n, Ordering::Relaxed))
    }

    // -- resources ---------------------------------------------------------------------

    /// A new resource, under the first free number (`collect`). Asks for a collection
    /// when the live count reaches the mark set by the last one.
    fn register(&self, make: impl FnOnce(u32) -> Resource) -> u32 {
        let (id, full) = self.resources.enter(make);
        if full {
            self.collect_wanted.store(true, Ordering::SeqCst);
        }
        id
    }

    /// The live futures and channels, the size of the table, the collections made and
    /// the resources they freed (for tests and reports).
    pub fn table_counts(&self) -> [u64; 4] {
        self.resources.counts()
    }

    /// R-NEWF: a fresh future, unresolved.
    pub fn new_future(&self, base: &Symbol) -> u32 {
        self.register(|id| {
            Resource::Fut(Arc::new(Fut {
                id,
                base: base.clone(),
                inner: Latch::new(FutInner { state: FutState::None, waiters: Vec::new() }),
            }))
        })
    }

    /// R-NEWC: a fresh channel with an empty mailbox.
    pub fn new_channel(&self, base: &Symbol, capacity: u32) -> u32 {
        self.register(|id| {
            Resource::Chan(Arc::new(Chan {
                id,
                base: base.clone(),
                capacity: capacity as usize,
                inner: Latch::new(ChanInner {
                    queue: VecDeque::new(),
                    mark: None,
                    receivers: VecDeque::new(),
                    senders: VecDeque::new(),
                    log: Vec::new(),
                }),
            }))
        })
    }

    pub fn resource(&self, id: u32) -> Option<Resource> {
        self.resources.get(id)
    }

    pub fn future(&self, id: u32) -> Option<Arc<Fut>> {
        match self.resource(id) {
            Some(Resource::Fut(f)) => Some(f),
            _ => None,
        }
    }

    pub fn channel(&self, id: u32) -> Option<Arc<Chan>> {
        match self.resource(id) {
            Some(Resource::Chan(c)) => Some(c),
            _ => None,
        }
    }

    pub fn resources(&self) -> Vec<Resource> {
        self.resources.iter().collect()
    }

    /// The resource `id` may get a waiter or a message (programs with ends, capabilities in
    /// messages or groups). Called under the resource's own lock, before the check for a
    /// closed or abandoned channel, so that a settling that does not see the note comes
    /// before the check, and the check sees what the settling saw. A doomed task enters a
    /// wait queue under its group's lock, which the marking takes too.
    pub fn note_busy(&self, id: u32) {
        if let Some(busy) = &self.busy {
            lock(busy).insert(id);
        }
    }

    /// The resource `id` has no waiter and no message: dropped from the notes. Called under
    /// its own lock, so that no waiter or message can come between the look and the drop.
    pub fn not_busy(&self, id: u32) {
        if let Some(busy) = &self.busy {
            lock(busy).remove(&id);
        }
    }

    /// How many resources are noted busy.
    pub fn noted(&self) -> usize {
        self.busy.as_ref().map_or(0, |busy| lock(busy).len())
    }

    /// The resources that may have waiters or queued messages, by number: those noted busy,
    /// or every resource in a program that keeps no notes.
    pub fn busy_resources(&self) -> Vec<Resource> {
        match &self.busy {
            None => self.resources(),
            Some(busy) => {
                let mut ids: Vec<u32> = lock(busy).iter().copied().collect();
                ids.sort_unstable();
                ids.into_iter().filter_map(|id| self.resource(id)).collect()
            }
        }
    }

    /// Records a future that the initial task allocated before it split, under its written
    /// name. Of two with the same name the first is kept.
    pub fn note_prefix(&self, base: &Symbol, id: u32) {
        lock(&self.prefix).entry(base.clone()).or_insert(id);
    }

    /// The environment channels on which a task is parked at a receive, in declaration
    /// order.
    pub fn receiving(&self) -> Vec<Symbol> {
        let mut out = Vec::new();
        for (ext, (name, _)) in self.ext.iter().zip(&self.code.ext) {
            if !lock(ext).parked.is_empty() {
                out.push(name.clone());
            }
        }
        out
    }

    /// R-IN: the input `c?v`. The value goes to the task that has been parked longest at a
    /// receive on `c`; `false`, and nothing changes, if there is none. An input that cannot be one
    /// is refused.
    ///
    /// No rule but R-WAKE and R-KILL applies to a doomed task (§3.3), so one that still stands here
    /// takes no input: it is sent on to its removal, and the next one is looked at. Its group is
    /// locked over the check and the step, as for every step with an effect outside the task
    /// (`crate::groups`), and a group is locked before a resource.
    pub fn offer(&self, channel: &Symbol, value: &Term) -> Result<bool, String> {
        let Some(&ix) = self.code.ext_index.get(channel) else {
            return Err(format!("`{channel}` is not an environment channel"));
        };
        let ty = &self.code.ext[ix as usize].1;
        if !self.code.has_type(value, ty) {
            return Err(format!("`{value}` is not a value of the payload type of `{channel}`"));
        }
        loop {
            let (id, group) = match lock(&self.ext[ix as usize]).parked.front() {
                Some(task) => (task.id, task.group.clone()),
                None => return Ok(false),
            };
            let group = group.as_deref().map(|g| lock(&g.inner));
            let mut ext = lock(&self.ext[ix as usize]);
            // Another input may have taken the task between the two locks.
            if ext.parked.front().is_none_or(|task| task.id != id) {
                continue;
            }
            let mut task = ext.parked.pop_front().expect("the queue has a front");
            task.status = Status::Run;
            self.unparked();
            let taken = group.as_ref().is_none_or(|g| g.mark.is_none());
            if taken {
                task.input = Some(value.clone());
                self.emit(&task.path, Label::In(channel.clone(), value.clone()));
            }
            drop(ext);
            drop(group);
            self.dispatch(task);
            if taken {
                return Ok(true);
            }
        }
    }

    /// `inspect(φ)`: the store entry of a prefix future.
    pub fn inspect(&self, phi: &Symbol) -> Option<FutState> {
        let id = *lock(&self.prefix).get(phi)?;
        let fut = self.future(id)?;
        let state = lock(&fut.inner).state.clone();
        Some(state)
    }

    /// Resolves a future, by R-BIND or by the poisoning of R-ERROR, and wakes every task
    /// that waits on it (F4, F6). `false` if the future was resolved already.
    pub fn resolve(&self, id: u32, to: FutState) -> bool {
        let Some(fut) = self.future(id) else { return false };
        let mut inner = lock(&fut.inner);
        if inner.state != FutState::None {
            return false;
        }
        // The names in the value are held by the future from now on (v0.13, `holders`).
        if let (Some(holders), FutState::Some(v)) = (&self.holders, &to) {
            let mut names = std::collections::BTreeSet::new();
            crate::holders::names_in(v, &mut names);
            lock(&holders.books).set_future(id, names);
        }
        inner.state = to;
        let mut woken = std::mem::take(&mut inner.waiters);
        if !woken.is_empty() {
            // Nobody waits on a resolved future: settling need not visit it any more.
            self.not_busy(id);
        }
        for task in &mut woken {
            task.status = Status::Run;
        }
        self.woken(woken.len());
        drop(inner);
        for task in woken {
            self.dispatch(task);
        }
        true
    }

    /// The names that the messages of a mailbox hold (v0.13): those of their values, and the
    /// futures of their capabilities.
    pub fn queue_names(queue: &VecDeque<Message>) -> std::collections::BTreeSet<crate::holders::Occ> {
        let mut names = std::collections::BTreeSet::new();
        for m in queue {
            crate::holders::names_in(&m.value, &mut names);
            names.extend(m.caps.iter().map(|f| (*f, None)));
        }
        names
    }

    /// After the books lost names (v0.13): every receiver that waits on a channel that is now
    /// closed and every sender blocked on one that is now abandoned is woken (R-WAKE: the
    /// condition is stable), and the queue of every abandoned channel is emptied, its
    /// capabilities poisoned with `dropped` (settling, §3.1). Called with no lock held.
    pub fn settle_channels(&self) {
        let Some(holders) = &self.holders else { return };
        let mut woken: Vec<Box<Task>> = Vec::new();
        let mut dropped: Vec<u32> = Vec::new();
        for resource in self.busy_resources() {
            let Resource::Chan(chan) = resource else { continue };
            let mut inner = lock(&chan.inner);
            if inner.receivers.is_empty() && inner.senders.is_empty() && inner.queue.is_empty() {
                self.not_busy(chan.id);
                continue;
            }
            // The books are the innermost lock: decide, release them, then act.
            let (closed, abandoned) = {
                let mut books = lock(&holders.books);
                let closed = !inner.receivers.is_empty() && books.closed(chan.id);
                let abandoned = books.abandoned(chan.id);
                if abandoned && !inner.queue.is_empty() {
                    // The queue of an abandoned channel adds nothing to `reach`: no change.
                    let _ = books.set_queue(chan.id, std::collections::BTreeSet::new());
                }
                (closed, abandoned)
            };
            if closed {
                let n = inner.receivers.len();
                woken.extend(inner.receivers.drain(..));
                self.woken(n);
            }
            if abandoned {
                let n = inner.senders.len();
                woken.extend(inner.senders.drain(..));
                self.woken(n);
                for m in inner.queue.drain(..) {
                    dropped.extend(m.caps);
                }
            }
        }
        for f in dropped {
            self.resolve(f, FutState::Err(ErrorValue::Dropped));
        }
        for mut task in woken {
            task.status = Status::Run;
            self.dispatch(task);
        }
    }

    // -- the run queue -----------------------------------------------------------------

    /// The physical dispatch: the task becomes available to the workers, at the back of a
    /// queue (first-in first-out, so every runnable task is eventually scheduled: F2). A
    /// worker's own queue, if a worker calls; the shared one otherwise.
    pub fn dispatch(&self, task: Box<Task>) {
        if let Some(lane) = self.my_lane() {
            // The only task there may well be the next one of this worker.
            if lane.push(task) > 1 || !lanes::may_defer() {
                self.call();
            }
            return;
        }
        let mut queue = lock(&self.queue);
        queue.tasks.push_back(task);
        self.queued.store(queue.tasks.len() as u64, Ordering::SeqCst);
        // The worker that watches for a task sees this one; the next task wakes another.
        if !std::mem::take(&mut queue.watched) {
            self.wake(queue);
        }
    }

    /// The run queue of the calling thread, if it is one of the workers.
    fn my_lane(&self) -> Option<&Lane> {
        self.lanes.get(lanes::mine()?)
    }

    /// Calls a sleeping worker, if there is one, for tasks that were put into a lane before.
    ///
    /// Either this sees the sleeper (`idle`), or the sleeper, which counts itself before it
    /// looks at the lanes for the last time, sees the task: the two fences allow no third
    /// case. One call at a time is enough. The worker that comes takes the call back before
    /// it looks, and calls the next one if it leaves tasks behind.
    pub fn call(&self) {
        fence(Ordering::SeqCst);
        if self.idle.load(Ordering::SeqCst) > 0 && !self.called.swap(true, Ordering::SeqCst) {
            // A worker that is about to sleep holds the lock until it does.
            self.wake(lock(&self.queue));
        }
    }

    /// One more worker comes to look at the queues: one that sleeps, or else one that has not
    /// been started yet. If there is neither, all of them are at work and will look by themselves.
    fn wake(&self, mut queue: MutexGuard<'_, RunQueue>) {
        if queue.asleep > queue.called {
            queue.called += 1;
            drop(queue);
            self.work.notify_one();
        } else if queue.unstarted > 0 {
            queue.unstarted -= 1;
            let index = self.config.workers.max(1) - 1 - queue.unstarted;
            drop(queue);
            if let Some(start) = self.starter.get() {
                start(index as u64);
            }
        }
    }

    /// The calling worker sleeps until [`Shared::wake`] calls it, or all of them are woken.
    fn sleep<'q>(&self, mut queue: MutexGuard<'q, RunQueue>) -> MutexGuard<'q, RunQueue> {
        queue.asleep += 1;
        queue = self.work.wait(queue).unwrap_or_else(PoisonError::into_inner);
        queue.asleep -= 1;
        // Woken by a call, by one for all, or by nobody: calls are only ever for sleepers.
        queue.called = queue.called.saturating_sub(1).min(queue.asleep);
        queue
    }

    /// From now on [`Shared::wake`] starts the workers, each with `start`, when there is work for
    /// them: a short run does not wait for the threads of a large machine. Until then they count
    /// as idle.
    pub fn start_when_needed(&self, start: impl Fn(u64) + Send + Sync + 'static) {
        let workers = self.config.workers.max(1);
        lock(&self.queue).unstarted = workers;
        self.idle.store(workers as u64, Ordering::SeqCst);
        let _ = self.starter.set(Box::new(start));
    }

    /// The workers that have nothing to do, those not started yet among them.
    #[cfg(test)]
    pub fn idle(&self) -> u64 {
        self.idle.load(Ordering::SeqCst)
    }

    /// A worker that [`Shared::wake`] has started is there, or could not be started.
    pub fn no_longer_idle(&self) {
        self.idle.fetch_sub(1, Ordering::SeqCst);
    }

    /// The workers must do something other than to take the next task: the run is over, a
    /// collection is wanted, or a run with a budget pauses. [`Shared::next_work`] sees to it.
    fn is_interrupted(&self) -> bool {
        self.stopping.load(Ordering::SeqCst)
            || self.collect_wanted.load(Ordering::SeqCst)
            || self.config.budget.is_some()
                && (self.remaining.load(Ordering::SeqCst) == 0 || self.held.load(Ordering::SeqCst))
    }

    /// The task from another queue that is due before the worker's own ones, now and then
    /// ([`lanes::elsewhere`]).
    fn take_elsewhere(&self) -> Option<Box<Task>> {
        match lanes::elsewhere(lanes::mine()?, self.lanes.len())? {
            Elsewhere::Lane(other) => self.lanes[other].oldest(),
            Elsewhere::Shared if self.queued.load(Ordering::SeqCst) == 0 => None,
            Elsewhere::Shared => self.take_shared(&mut lock(&self.queue)),
        }
    }

    /// The task at the head of the shared queue.
    fn take_shared(&self, queue: &mut RunQueue) -> Option<Box<Task>> {
        let task = queue.tasks.pop_front()?;
        self.queued.store(queue.tasks.len() as u64, Ordering::SeqCst);
        Some(task)
    }

    /// A task from any queue: the shared one, the worker's own, then the others from the next
    /// one on. Of another worker's tasks it takes the older half, and the first of them to
    /// run. With the lock of the shared queue, so that no task moves while all are looked for.
    fn take_any(&self, queue: &mut RunQueue) -> Option<Box<Task>> {
        if let Some(task) = self.take_shared(queue) {
            return Some(task);
        }
        let me = lanes::mine().filter(|&me| me < self.lanes.len())?;
        if let Some(task) = self.lanes[me].next() {
            return Some(task);
        }
        for k in 1..self.lanes.len() {
            let tasks = self.lanes[(me + k) % self.lanes.len()].half(64);
            if let Some(task) = self.lanes[me].next_of(tasks) {
                return Some(task);
            }
        }
        None
    }

    /// The task to run after `task` has used up its quantum, and is still runnable; `None`
    /// when the run is over. The worker stays in its turn.
    ///
    /// If no task is waiting in the worker's lane or on the shared queue, it goes on with `task`
    /// and takes no lock: running it again passes over no task that it has to serve, so F2 holds
    /// as with the queue. Otherwise `task` goes to the back of those in the lane that have used up
    /// their quantum, and the worker takes the next one, under one lock.
    pub fn requeue(&self, task: Box<Task>) -> Option<Work> {
        let Some(lane) = self.my_lane() else {
            // Only a worker has turns.
            self.dispatch(task);
            return self.next_work(true);
        };
        if self.is_interrupted() {
            // The task stays on the queue, where the report of the run finds it.
            lane.push_spent(task);
            return self.next_work(true);
        }
        if let Some(other) = self.take_elsewhere() {
            lane.push_spent(task);
            self.call();
            return Some(Work::Task(other));
        }
        if lane.is_empty() {
            if self.queued.load(Ordering::SeqCst) == 0 {
                return Some(Work::Task(task));
            }
            let other = self.take_shared(&mut lock(&self.queue));
            let Some(other) = other else { return Some(Work::Task(task)) };
            lane.push_spent(task);
            return Some(Work::Task(other));
        }
        let (next, left) = lane.exchange(task);
        if left {
            self.call();
        }
        next.map(Work::Task)
    }

    /// What to run next: a task from the worker's own queue, or else from another one, or if
    /// there is none, the oldest job of an or-parallel search; waits while there is neither.
    /// `None` when the run is over. `after_turn`: the calling worker has just finished a turn.
    pub fn next_work(&self, after_turn: bool) -> Option<Work> {
        if after_turn && !self.is_interrupted() {
            // The way of a worker that has work, which takes only the lock of its own lane: it
            // stays counted as busy.
            let task = self.take_elsewhere().or_else(|| self.my_lane()?.next());
            if let Some(task) = task {
                if self.my_lane().is_some_and(|lane| !lane.is_empty()) {
                    self.call();
                }
                return Some(Work::Task(task));
            }
        }
        self.settle();
        let mut queue = lock_soon(&self.queue);
        if after_turn {
            queue.busy -= 1;
        }
        let mut watched = !after_turn;
        loop {
            if self.stopping.load(Ordering::SeqCst) {
                return None;
            }
            if self.collect_wanted.load(Ordering::SeqCst) {
                // No work is handed out; the worker that ends the last turn collects, and
                // the others wait until it is done (`collect`).
                if queue.busy == 0 && !self.collecting.swap(true, Ordering::SeqCst) {
                    drop(queue);
                    self.collect();
                    queue = lock_soon(&self.queue);
                    self.collect_wanted.store(false, Ordering::SeqCst);
                    self.collecting.store(false, Ordering::SeqCst);
                    self.work.notify_all();
                    continue;
                }
                queue = self.work.wait(queue).unwrap_or_else(PoisonError::into_inner);
                continue;
            }
            if self.remaining.load(Ordering::SeqCst) == 0 || self.held.load(Ordering::SeqCst) {
                // The budget is spent: nothing is handed out until `resume`. The last
                // worker to stop reports the pause, if work is left to do; with none left,
                // the census decides whether the run waits or has halted, as without one.
                let left = self.tasks_waiting() || !queue.jobs.is_empty();
                if queue.busy == 0 && left && !self.paused.swap(true, Ordering::SeqCst) {
                    self.report(Event::Paused);
                }
                // An input may still come: then there is work left, and a pause to report.
                queue = self.sleep(queue);
                continue;
            }
            // Whoever called for the tasks in the lanes has an answer now (`call`).
            self.called.swap(false, Ordering::SeqCst);
            fence(Ordering::SeqCst);
            if let Some(task) = self.take_any(&mut queue) {
                queue.busy += 1;
                drop(queue);
                if self.lanes.iter().any(|lane| !lane.is_empty()) {
                    self.call();
                }
                return Some(Work::Task(task));
            }
            if let Some(job) = queue.jobs.pop_front() {
                queue.busy += 1;
                self.spare.store(queue.jobs.len() as u64, Ordering::SeqCst);
                return Some(Work::Job(job));
            }
            // No task is runnable: the requests that are staged are evaluated now, so that
            // a query is never delayed while the processors have nothing to do (§5). The
            // worker that ends the last turn makes this check, so no other need be woken.
            let pending = match &self.bulk {
                Some(bulk) if queue.busy == 0 => bulk.batcher.pending() > 0,
                _ => false,
            };
            if pending {
                drop(queue);
                if let Some(bulk) = &self.bulk {
                    bulk.batcher.idle();
                }
                queue = lock_soon(&self.queue);
                continue;
            }
            // Nothing moves until something comes from outside, an input or the answers to a batch:
            // often at once, and then this worker need not be woken. It looks at everything again
            // before it sleeps.
            if queue.busy == 0 && !queue.watched && !std::mem::replace(&mut watched, true) {
                queue.watched = true;
                drop(queue);
                self.watch(|| self.queued.load(Ordering::SeqCst) > 0 || self.is_interrupted());
                queue = lock_soon(&self.queue);
                queue.watched = false;
                continue;
            }
            self.idle.fetch_add(1, Ordering::SeqCst);
            // A task that was put into a lane since: its worker may not have seen that this one
            // is idle (`call`).
            fence(Ordering::SeqCst);
            if self.lanes.iter().all(Lane::is_empty) {
                queue = self.sleep(queue);
            }
            self.idle.fetch_sub(1, Ordering::SeqCst);
        }
    }

    // -- or-parallel search ------------------------------------------------------------

    /// Whether a worker waits for work that no job yet offered or promised could give it: then
    /// a search splits off part of its tree (`orpar`), and holds the promise until the part is
    /// on the list, or until it turns out that it has none to give.
    /// With a budget (`Config::budget`) no search splits, so that every step it takes is
    /// counted against the budget in the turns of its own task.
    pub fn wants_work(&self) -> Option<Promise<'_>> {
        if self.config.workers == 1
            || self.config.budget.is_some()
            || self.collect_wanted.load(Ordering::SeqCst)
        {
            return None;
        }
        let wanted = |promised| {
            self.idle.load(Ordering::SeqCst) > self.spare.load(Ordering::SeqCst).saturating_add(promised)
        };
        raise(&self.promised, 1, wanted).then(|| Promise(self))
    }

    // -- the budget of transitions ------------------------------------------------------

    /// Up to `want` transitions of the budget for one turn; all of them without a budget,
    /// none when it is spent.
    pub fn grant(&self, want: u32) -> u32 {
        if self.config.budget.is_none() {
            return want;
        }
        if self.held.load(Ordering::SeqCst) {
            return 0;
        }
        let mut left = self.remaining.load(Ordering::SeqCst);
        loop {
            let take = left.min(u64::from(want));
            match self.remaining.compare_exchange(left, left - take, Ordering::SeqCst, Ordering::SeqCst) {
                Ok(_) => return take as u32,
                Err(now) => left = now,
            }
        }
    }

    /// The transitions of a grant that a turn did not take.
    pub fn refund(&self, unused: u32) {
        if self.config.budget.is_some() && unused > 0 {
            self.remaining.fetch_add(u64::from(unused), Ordering::SeqCst);
        }
    }

    /// Work that a worker took but for which the budget had no transition left: back at the
    /// head of the run queue, where it was (F2), and the worker no longer busy. It waits in
    /// [`Shared::next_work`] until the budget grows.
    pub fn hold_back(&self, work: Work) {
        let mut queue = lock(&self.queue);
        match work {
            Work::Task(task) => {
                queue.tasks.push_front(task);
                self.queued.store(queue.tasks.len() as u64, Ordering::SeqCst);
            }
            Work::Job(job) => {
                queue.jobs.push_front(job);
                self.spare.store(queue.jobs.len() as u64, Ordering::SeqCst);
            }
        }
        queue.busy -= 1;
    }

    /// The transitions a run with a budget may still take; `None` without a budget. While
    /// the run is paused this is 0, and the transitions taken are the budget granted.
    ///
    /// A worker gives back what its turn did not use when the turn ends, and an outcome,
    /// a stop or quiescence is reported during the turn. So once no task can move, this
    /// waits for the turns still under way, which end at once: the count is exact after
    /// any event. While tasks run, it is the count at the moment.
    pub fn budget_left(&self) -> Option<u64> {
        self.config.budget?;
        // A turn that has ended its task ends in microseconds; the bound only guards
        // against waiting for ever on a worker that does something else.
        let until = Instant::now() + Duration::from_secs(1);
        loop {
            let settled = {
                let census = lock(&self.census);
                self.counts.active.load(Ordering::SeqCst) == 0
                    || census.halted.is_some()
                    || census.stopped.is_some()
            };
            if !settled || lock(&self.queue).busy == 0 || Instant::now() >= until {
                return Some(self.remaining.load(Ordering::SeqCst));
            }
            std::thread::yield_now();
        }
    }

    /// More transitions for a run with a budget: the workers that wait for them go on.
    pub fn resume(&self, more: u64) {
        let queue = lock(&self.queue);
        if self.config.budget.is_some() {
            let left = self.remaining.load(Ordering::SeqCst);
            self.remaining.store(left.saturating_add(more), Ordering::SeqCst);
            self.held.store(false, Ordering::SeqCst);
            self.paused.store(false, Ordering::SeqCst);
        }
        drop(queue);
        self.work.notify_all();
    }

    /// Sets the budget of a paused run with a budget to exactly `transitions`, whatever was
    /// left of it, and lets the run go on. Without a budget, nothing happens.
    pub fn set_budget(&self, transitions: u64) {
        let queue = lock(&self.queue);
        if self.config.budget.is_some() {
            self.remaining.store(transitions, Ordering::SeqCst);
            self.held.store(false, Ordering::SeqCst);
            self.paused.store(false, Ordering::SeqCst);
        }
        drop(queue);
        self.work.notify_all();
    }

    /// Pauses a run with a budget at its next safe points, whatever is left of the budget:
    /// the workers finish their turns and wait, and `Event::Paused` follows as when the
    /// budget is spent. `resume` lets it go on. Without a budget, nothing happens.
    pub fn hold(&self) {
        if self.config.budget.is_none() {
            return;
        }
        let queue = lock(&self.queue);
        self.held.store(true, Ordering::SeqCst);
        // A worker that waits for work while some is queued is woken to see the hold and
        // report the pause, if it is the last.
        drop(queue);
        self.work.notify_all();
    }

    /// Whether a job under a worker may go on for another turn rather than go back to the
    /// list of jobs: no task waits, every job on the list has a waiting worker to take it or
    /// the job is still `in_round`, and the run is not stopping. (Its owner may still want a
    /// part of it: `orpar::help`.)
    pub fn job_may_go_on(&self, in_round: bool) -> bool {
        !self.tasks_waiting()
            && (in_round || self.spare.load(Ordering::SeqCst) <= self.idle.load(Ordering::SeqCst))
            && !self.stopping.load(Ordering::SeqCst)
            && !self.collect_wanted.load(Ordering::SeqCst)
    }

    /// The work to run after `job`, which has used its turn and may not go on: `job` goes
    /// to the back of the jobs, and the worker takes the task at the head of the queue, or
    /// if there is none, the oldest job (`job` itself if no other waits), under one lock.
    /// When it takes a job, the number of jobs on the list is unchanged, so no waiting
    /// worker is woken and no other job sees more jobs than idle workers. `None` when the
    /// run is over, or when a collection is wanted: then the turn has ended, and the caller
    /// waits in `next_work(false)`. The flag: whether `job` stays on the list.
    pub fn requeue_job(&self, job: Box<Job>) -> (Option<Work>, bool) {
        let mut queue = lock(&self.queue);
        queue.jobs.push_back(job);
        if self.stopping.load(Ordering::SeqCst) {
            queue.busy -= 1;
            self.spare.store(queue.jobs.len() as u64, Ordering::SeqCst);
            return (None, true);
        }
        if self.collect_wanted.load(Ordering::SeqCst) {
            // A collection is wanted: the job waits on the list and the turn ends. The
            // caller tells the owner first and then waits (`orpar::help`): an owner may be
            // waiting in its own turn for this change, and the collection waits for that turn.
            queue.busy -= 1;
            self.spare.store(queue.jobs.len() as u64, Ordering::SeqCst);
            return (None, true);
        }
        if let Some(task) = self.take_any(&mut queue) {
            self.spare.store(queue.jobs.len() as u64, Ordering::SeqCst);
            // One more job waits: a waiting worker may take it.
            self.wake(queue);
            return (Some(Work::Task(task)), true);
        }
        let left = queue.jobs.len() > 1;
        let next = queue.jobs.pop_front().map(Work::Job);
        (next, left)
    }

    /// A job for the workers, at the back of the jobs; a waiting worker is woken for it.
    /// Its record already counts it as open.
    pub fn offer_job(&self, job: Box<Job>) {
        let mut queue = lock(&self.queue);
        queue.jobs.push_back(job);
        self.spare.store(queue.jobs.len() as u64, Ordering::SeqCst);
        self.wake(queue);
    }

    /// The oldest job of this record that no worker runs at the moment: the task that
    /// owns the record runs it in its own turn.
    pub fn take_job(&self, record: &Arc<Record>) -> Option<Box<Job>> {
        let mut queue = lock(&self.queue);
        let at = queue.jobs.iter().position(|job| Arc::ptr_eq(&job.record, record))?;
        let job = queue.jobs.remove(at);
        self.spare.store(queue.jobs.len() as u64, Ordering::SeqCst);
        job
    }

    /// For `once` and `if`: the job of this record that comes first in depth-first order
    /// among those on the list, if it comes before `before` (the owner's own job).
    pub fn take_first_job(&self, record: &Arc<Record>, before: Option<&[u32]>) -> Option<Box<Job>> {
        let mut queue = lock(&self.queue);
        let at = (0..queue.jobs.len())
            .filter(|&i| Arc::ptr_eq(&queue.jobs[i].record, record))
            .min_by(|&i, &j| queue.jobs[i].key().cmp(queue.jobs[j].key()))?;
        if before.is_some_and(|before| queue.jobs[at].key() >= before) {
            return None;
        }
        let job = queue.jobs.remove(at);
        self.spare.store(queue.jobs.len() as u64, Ordering::SeqCst);
        job
    }

    /// Whether some task waits on a run queue.
    pub fn tasks_waiting(&self) -> bool {
        self.queued.load(Ordering::SeqCst) > 0 || self.lanes.iter().any(|lane| !lane.is_empty())
    }

    // -- bulk queries ------------------------------------------------------------------

    /// The name of a query in the test log: `(task, query number)`.
    fn tag(&self, task: &Task) -> Query {
        (format!("t{}", task.id), task.committed as usize + 1)
    }

    /// Writes an entry of the test event sequence, in test mode.
    pub fn note(&self, entry: impl FnOnce() -> Entry) {
        if let Some(log) = self.bulk.as_ref().and_then(|bulk| bulk.record.as_ref()) {
            log.push(entry());
        }
    }

    /// `commit-begin` or `commit-end` for the bulk query at which the task stands or
    /// stood, in test mode under the workers.
    pub fn note_commit(&self, tag: &Option<Query>, end: bool) {
        if let Some(tag) = tag {
            let query = tag.clone();
            self.note(
                || if end { Entry::CommitEnd { query, bulk: true } } else { Entry::CommitBegin(query) },
            );
        }
    }

    /// The name of the task's query for the test log, in test mode.
    pub fn commit_tag(&self, task: &Task) -> Option<Query> {
        self.bulk.as_ref()?.record.as_ref().map(|_| self.tag(task))
    }

    /// Stages the request of a task that stands at a `@gpu all` query and hands the task
    /// to the batcher. `Err` gives the task back if there is no batcher.
    pub fn stage(&self, task: Box<Task>, request: Request) -> Result<(), Box<Task>> {
        let Some(bulk) = &self.bulk else { return Err(task) };
        let tag = bulk.record.as_ref().map(|_| self.tag(&task));
        bulk.batcher.submit(request, tag, Waiter::Task(task));
        Ok(())
    }

    /// An answer arrives from the batcher. Nothing of it takes effect here: the task takes
    /// its transition when it runs again (§5.1, *Staging and commitment*, rules 3 and 4).
    fn delivered(&self, waiter: Waiter, delivery: Delivery) {
        match (waiter, delivery) {
            (_, Err(why)) => {
                self.stop(Stop::Fault(why));
                if let Some(bulk) = &self.bulk {
                    bulk.arrived.notify_all();
                }
            }
            (Waiter::Task(mut task), Ok(answer)) => {
                task.delivered = Some(answer);
                self.dispatch(task);
            }
            (Waiter::Label(i), Ok(answer)) => {
                if let Some(bulk) = &self.bulk {
                    lock(&bulk.ready).insert(i, answer);
                    bulk.arrived.notify_all();
                }
            }
        }
    }

    /// Whether the answer for the labelled task has arrived and is being held back.
    pub fn is_ready(&self, label: usize) -> bool {
        self.bulk.as_ref().is_some_and(|bulk| lock(&bulk.ready).contains_key(&label))
    }

    /// Takes the answer for the labelled task; waits for it up to `patience`.
    pub fn take_ready(&self, label: usize, patience: Duration) -> Option<Answer> {
        let bulk = self.bulk.as_ref()?;
        let deadline = Instant::now() + patience;
        let mut ready = lock(&bulk.ready);
        loop {
            if let Some(answer) = ready.remove(&label) {
                return Some(answer);
            }
            let left = deadline.checked_duration_since(Instant::now())?;
            if left.is_zero() || lock(&self.census).stopped.is_some() {
                return None;
            }
            ready = bulk.arrived.wait_timeout(ready, left).unwrap_or_else(PoisonError::into_inner).0;
        }
    }

    /// A collection of the table (`crate::collect`): called by the worker that ended the
    /// last turn while one was wanted, so that no worker runs; the host and the batcher's
    /// timer may still move a task, which the count of tasks detects.
    fn collect(&self) {
        let min = self.config.collect.unwrap_or(usize::MAX).max(1);
        // `Some(0)`: a collection at every allocation (for tests).
        let every = self.config.collect == Some(0);
        let mut marks = crate::collect::Marks::new(self.resources.len());
        let mut seen: Vec<u64> = Vec::new();
        let mut task = |marks: &mut crate::collect::Marks, t: &Task| {
            seen.push(t.id);
            marks.task(t);
        };
        // The tasks in the wait queues, and the resources that are kept as they are: those
        // with waiters, and the channels whose queue holds a capability.
        for resource in self.resources() {
            match resource {
                Resource::Fut(f) => {
                    let inner = lock(&f.inner);
                    if !inner.waiters.is_empty() {
                        marks.id(f.id);
                    }
                    for t in &inner.waiters {
                        task(&mut marks, t);
                    }
                }
                Resource::Chan(c) => {
                    let inner = lock(&c.inner);
                    if !inner.receivers.is_empty()
                        || !inner.senders.is_empty()
                        || inner.queue.iter().any(|m| !m.caps.is_empty())
                    {
                        marks.id(c.id);
                    }
                    for t in inner.receivers.iter().chain(inner.senders.iter()) {
                        task(&mut marks, t);
                    }
                }
            }
        }
        for ext in &self.ext {
            for t in &lock(ext).parked {
                task(&mut marks, t);
            }
        }
        if let Some(bulk) = &self.bulk {
            bulk.batcher.for_each_pending(|waiter| {
                if let Waiter::Task(t) = waiter {
                    task(&mut marks, t);
                }
            });
        }
        {
            let queue = lock(&self.queue);
            for t in &queue.tasks {
                task(&mut marks, t);
            }
            for lane in &self.lanes {
                lane.with(|tasks| tasks.iter().for_each(|t| task(&mut marks, t)));
            }
            for job in &queue.jobs {
                job.visit(&mut marks);
            }
        }
        for id in lock(&self.prefix).values() {
            marks.id(*id);
        }
        // A task that moved meanwhile may have been seen twice.
        seen.sort_unstable();
        seen.dedup();
        let live_tasks = self.counts.live.load(Ordering::SeqCst) as usize;
        if seen.len() != live_tasks {
            // A task was between two places: free nothing now, and try again later.
            self.resources.put_off(min);
            return;
        }
        // What the marked resources hold: the messages of a channel, the value of a future.
        while let Some(id) = marks.next_to_visit() {
            match self.resource(id) {
                Some(Resource::Chan(c)) => {
                    let inner = lock(&c.inner);
                    for m in &inner.queue {
                        marks.term(&m.value);
                        for f in &m.caps {
                            marks.id(*f);
                        }
                    }
                }
                Some(Resource::Fut(f)) => {
                    let value = match &lock(&f.inner).state {
                        FutState::Some(v) => Some(v.clone()),
                        _ => None,
                    };
                    if let Some(v) = value {
                        marks.term(&v);
                    }
                }
                None => {}
            }
        }
        let next = |live: u64| if every { live + 1 } else { live.saturating_mul(2).max(min as u64) };
        let freed = self.resources.sweep(|id| marks.is_marked(id), next);
        if self.busy.is_none() && self.holders.is_none() {
            return;
        }
        let freed: std::collections::HashSet<u32> = freed.into_iter().collect();
        if let Some(busy) = &self.busy {
            lock(busy).retain(|id| !freed.contains(id));
        }
        if let Some(holders) = &self.holders {
            lock(&holders.books).forget(&freed);
        }
    }

    /// Every task that is not being run at this moment: the suspended ones, the parked
    /// ones and the ones on the run queue, by identity. After the run has halted or the
    /// workers have stopped these are all the tasks there are.
    pub fn remaining(&self) -> Vec<Remaining> {
        let mut out = Vec::new();
        for resource in self.resources() {
            match resource {
                Resource::Fut(f) => out.extend(lock(&f.inner).waiters.iter().map(|t| Remaining::of(t))),
                Resource::Chan(c) => {
                    let inner = lock(&c.inner);
                    out.extend(inner.receivers.iter().chain(inner.senders.iter()).map(|t| Remaining::of(t)));
                }
            }
        }
        for ext in &self.ext {
            out.extend(lock(ext).parked.iter().map(|t| Remaining::of(t)));
        }
        out.extend(lock(&self.queue).tasks.iter().map(|t| Remaining::of(t)));
        for lane in &self.lanes {
            lane.with(|tasks| out.extend(tasks.iter().map(Remaining::of)));
        }
        if let Some(bulk) = &self.bulk {
            bulk.batcher.for_each_pending(|waiter| {
                if let Waiter::Task(t) = waiter {
                    out.push(Remaining::of(t));
                }
            });
        }
        out.sort_by(|a, b| a.id.cmp(&b.id));
        out
    }

    /// Takes every task off the run queue (the controlled harness holds them itself).
    pub fn drain_queue(&self) -> Vec<Box<Task>> {
        let mut queue = lock(&self.queue);
        self.queued.store(0, Ordering::SeqCst);
        queue.tasks.drain(..).collect()
    }

    pub fn is_stopping(&self) -> bool {
        self.stopping.load(Ordering::SeqCst)
    }

    /// Ends the work of the workers: none takes another task.
    pub fn stop_workers(&self) {
        // Under the queue lock, so that no worker checks the flag and then waits.
        let queue = lock(&self.queue);
        self.stopping.store(true, Ordering::SeqCst);
        drop(queue);
        self.work.notify_all();
    }

    // -- the census --------------------------------------------------------------------

    fn report(&self, event: Event) {
        let mut events = lock(&self.events);
        self.show(&mut events, event);
        let first = events.pending.len() == 1;
        self.shown(events);
        self.tell(first);
    }

    /// Calls the hook of the host, if this event is the `first` one that waits for it.
    fn tell(&self, first: bool) {
        if let Some(hook) = self.config.on_event.as_ref().filter(|_| first) {
            (hook.0)();
        }
    }

    /// Ends the wait of [`Shared::next_event`], the one going on or the next.
    pub fn nudge(&self) {
        let mut events = lock(&self.events);
        events.nudged = true;
        let (wake, first) = (events.awaited > 0, events.pending.is_empty());
        drop(events);
        if wake {
            self.events_ready.notify_all();
        }
        self.tell(first);
    }

    /// An event for the host.
    fn show(&self, events: &mut Events, event: Event) {
        events.pending.push_back(event);
        self.unread.store(events.pending.len() as u64, Ordering::SeqCst);
    }

    /// The host is woken if it waits for an event and there is one, once the lock is free.
    fn shown(&self, events: MutexGuard<'_, Events>) {
        let wake = events.awaited > 0 && !events.pending.is_empty();
        drop(events);
        if wake {
            self.events_ready.notify_all();
        }
    }

    /// The oldest event that the host has not taken.
    fn taken(&self, events: &mut Events) -> Option<Event> {
        let event = events.pending.pop_front()?;
        self.unread.store(events.pending.len() as u64, Ordering::SeqCst);
        if events.held_up > 0 {
            self.events_taken.notify_all();
        }
        Some(event)
    }

    /// One fewer of a count: it goes to the credit of the worker. Of more than twice what it
    /// takes in advance, it gives back all but that. How many to take off the count now.
    fn give(&self, of: Credit) -> u64 {
        if self.credit == 0 || lanes::mine().is_none() {
            return 1;
        }
        lanes::credit(of, |have| match have + 1 {
            much if much > 2 * self.credit => (self.credit, much - self.credit),
            now => (now, 0),
        })
    }

    /// `n` more of a count, if the credit of the worker has them.
    fn take(of: Credit, n: u64) -> bool {
        lanes::credit(of, |have| if have >= n { (have - n, true) } else { (have, false) })
    }

    /// How many to add to a count of which a worker needs `n` more than its credit has. After that
    /// it has what it takes in advance.
    fn advance(&self, of: Credit, n: u64) -> u64 {
        match lanes::mine() {
            Some(_) => n + self.credit - lanes::credit(of, |have| (have, have)),
            None => n,
        }
    }

    /// The worker has added that many.
    fn advanced(&self, of: Credit) {
        if lanes::mine().is_some() {
            lanes::credit(of, |_| (self.credit, ()));
        }
    }

    /// Takes the credit of the worker off the counts, which are exact then as far as it is
    /// concerned. The tasks that exist first: once none is active, that count is looked at.
    fn settle(&self) {
        let [live, active] = [Credit::Live, Credit::Active].map(|of| lanes::credit(of, |have| (0, have)));
        if live > 0 {
            self.counts.live.fetch_sub(live, Ordering::SeqCst);
        }
        self.fewer(active);
    }

    /// One active task fewer.
    fn rest(&self) {
        self.fewer(self.give(Credit::Active));
    }

    /// `n` active tasks fewer. Who takes off the last one looks at the state, which nothing can
    /// change meanwhile: no task is active, and the lock keeps the environment out.
    fn fewer(&self, n: u64) {
        if n == 0 || self.counts.active.fetch_sub(n, Ordering::SeqCst) > n {
            return;
        }
        let mut census = lock(&self.census);
        // An input may have come before the lock was taken, and its task may even have come to
        // rest again and looked at the state itself.
        if self.counts.active.load(Ordering::SeqCst) > 0
            || census.halted.is_some()
            || census.stopped.is_some()
            || census.quiet
        {
            return;
        }
        if self.counts.parked.load(Ordering::SeqCst) > 0 {
            census.quiet = true;
            self.report(Event::Quiescent);
            return;
        }
        // Terminal (§4.4): R-HALT.
        let live = self.counts.live.load(Ordering::SeqCst);
        let outcome = if live == 0 { Outcome::Completed } else { Outcome::Deadlocked };
        census.halted = Some(outcome);
        self.report(Event::Halt(outcome));
        self.stop_workers();
    }

    /// `n` more active tasks. From zero, which only the environment and the start of the run
    /// do, under the lock of the census.
    fn rouse(&self, n: u64) {
        if n == 0 || Self::take(Credit::Active, n) {
            return;
        }
        if raise(&self.counts.active, self.advance(Credit::Active, n), |active| active > 0) {
            self.advanced(Credit::Active);
        } else {
            let mut census = lock(&self.census);
            census.quiet = false;
            self.counts.active.fetch_add(n, Ordering::SeqCst);
        }
    }

    /// A task came to exist (the initial task, R-SPAWN, the second task of R-PAR). `false`
    /// if the limit on live tasks is reached; the task must then not be started.
    pub fn born(&self) -> bool {
        if !Self::take(Credit::Live, 1) {
            // What the workers count in advance does not count against the limit.
            let most = self.config.max_tasks as u64 + 2 * self.credit * self.config.workers as u64;
            if !raise(&self.counts.live, self.advance(Credit::Live, 1), |live| live < most) {
                return false;
            }
            self.advanced(Credit::Live);
        }
        self.rouse(1);
        true
    }

    /// R-WAKE for `n` tasks. Called under the lock of the resource.
    pub fn woken(&self, n: usize) {
        self.rouse(n as u64);
    }

    /// A task suspended (R-WAIT-SUSP, R-RECV-EMPTY, R-SEND-BLK). Called under the lock of
    /// the resource, after the task entered its wait queue.
    pub fn suspended(&self) {
        self.rest();
    }

    /// A task ended or failed (R-END, R-ERROR).
    pub fn gone(&self) {
        let ended = self.give(Credit::Live);
        if ended > 0 {
            self.counts.live.fetch_sub(ended, Ordering::SeqCst);
        }
        self.rest();
    }

    /// A task parked at a receive on an environment channel. Called under the lock of
    /// that channel, after the task entered its queue.
    pub fn parked(&self) {
        self.counts.parked.fetch_add(1, Ordering::SeqCst);
        self.rest();
    }

    /// R-IN: a parked task took an input. Called under the lock of the channel.
    pub fn unparked(&self) {
        // First active, then no longer parked: a state that is looked at in between, with
        // another task at rest, is not taken for a terminal one.
        self.rouse(1);
        self.counts.parked.fetch_sub(1, Ordering::SeqCst);
    }

    /// The counts and how the run ended. While tasks run, the counts are of one moment each.
    pub fn census(&self) -> Census {
        let census = lock(&self.census);
        let count = |n: &AtomicU64| n.load(Ordering::SeqCst) as usize;
        Census {
            live: count(&self.counts.live),
            active: count(&self.counts.active),
            parked: count(&self.counts.parked),
            errors: census.errors,
            halted: census.halted,
            stopped: census.stopped.clone(),
        }
    }

    /// Whether the memory in use has passed seven eighths of the limit of the process, also after the engine gave back what it
    /// held only to be quicker. Asked at safe points.
    pub fn is_out_of_memory(&self) -> bool {
        streamlog_memory::exceeded() && {
            self.bulk.iter().for_each(|bulk| bulk.batcher.spare());
            streamlog_memory::exceeded()
        }
    }

    /// It has: a resource stop. Called at safe points.
    pub fn memory_stop(&self) {
        let limit = streamlog_memory::limit().unwrap_or(0) >> 20;
        self.stop(Stop::Resource(format!(
            "the memory in use passed seven eighths of the limit of {limit} MiB"
        )));
    }

    /// Stops a run that has not halted: a resource limit, or a state without a rule.
    pub fn stop(&self, why: Stop) {
        let mut census = lock(&self.census);
        if census.halted.is_none() && census.stopped.is_none() {
            census.stopped = Some(why.clone());
            self.report(Event::Stopped(why));
        }
        drop(census);
        self.stop_workers();
    }

    // -- events ------------------------------------------------------------------------

    /// A visible label of a task. Inputs are recorded in the trace and not reported back
    /// to the host that supplied them.
    /// `who` is the task whose step it is (`Task::path`), for record and replay.
    pub fn emit(&self, who: &crate::path::Path, label: Label) {
        if matches!(label, Label::Err(_)) {
            lock(&self.census).errors = true;
        }
        let shown = self.config.show_inputs || !matches!(label, Label::In(..));
        let mut events = lock(&self.events);
        if shown {
            self.show(&mut events, Event::Label(label.clone()));
        }
        let first = shown && events.pending.len() == 1;
        if self.config.recording {
            events.by.push(who.id());
        }
        let output = matches!(label, Label::Out(..));
        // Kept only when asked (`Config::trace`) or recorded: a long run keeps no labels.
        if self.config.trace || self.config.recording {
            events.trace.push(label);
        }
        // Told before the wait below, which ends only when the host reads.
        if first && self.config.on_event.is_some() {
            self.shown(events);
            self.tell(true);
            events = lock(&self.events);
        }
        // Backpressure: an output waits while the host has too many unread ones. It holds
        // no other lock here, and a stop ends the wait.
        if let Some(max) = self.config.max_pending {
            if output {
                if events.pending.len() > max && self.my_lane().is_some_and(|lane| !lane.is_empty()) {
                    // This worker is held up: another takes what waits in its lane.
                    drop(events);
                    self.call();
                    events = lock(&self.events);
                }
                if events.pending.len() > max && events.awaited > 0 {
                    self.events_ready.notify_all();
                }
                while events.pending.len() > max && !self.stopping.load(Ordering::SeqCst) {
                    events.held_up += 1;
                    events = self
                        .events_taken
                        .wait_timeout(events, Duration::from_millis(20))
                        .unwrap_or_else(PoisonError::into_inner)
                        .0;
                    events.held_up -= 1;
                }
            }
        }
        self.shown(events);
    }

    /// Notes, in a recorded run, that `task` has bound a future or made a task or a group, if
    /// it is a member of a group. A failure in the group cuts such steps off, and the end of a
    /// task ([`crate::groups::leave`]), so the replay must know how many of them came before it.
    /// Called in the critical section of the group's lock that the step holds.
    pub fn did(&self, task: &Task) {
        if task.group.is_some() {
            self.did_as(&task.path);
        }
    }

    /// As [`Shared::did`], for the member `path` of a group.
    pub fn did_as(&self, path: &crate::path::Path) {
        if self.config.recording {
            *lock(&self.effects).entry(path.id()).or_default() += 1;
        }
    }

    /// The record of the run for `streamlog replay` (W4), once the workers have stopped:
    /// the allocations of channels by each task, the steps on each channel in order, the
    /// steps of the members of groups that a failure can cut off ([`Shared::did`]), and
    /// the visible labels with their tasks. `docs/reference/cli.md`, *Record and replay*.
    pub fn record(&self) -> String {
        let mut out = String::new();
        // Futures are listed only in runs that keep books (C39), as `f<id>`.
        for (who, id, future) in lock(&self.allocations).iter() {
            out.push_str(&format!("alloc {who} {}{id}\n", if *future { "f" } else { "" }));
        }
        for r in self.resources.iter() {
            if let Resource::Chan(c) = &r {
                for (who, send) in &lock(&c.inner).log {
                    out.push_str(&format!("chan {} {} {who}\n", c.id, if *send { "send" } else { "recv" }));
                }
            }
        }
        for (who, steps) in lock(&self.effects).iter() {
            out.push_str(&format!("member {who} {steps}\n"));
        }
        let events = lock(&self.events);
        for (who, label) in events.by.iter().zip(&events.trace) {
            out.push_str(&format!("event {who} {label}\n"));
        }
        drop(events);
        // The books log, in its order (C39).
        if let Some(holders) = &self.holders {
            for entry in lock(&holders.books).log.iter().flatten() {
                out.push_str(&format!("{entry}\n"));
            }
        }
        out
    }

    /// The visible labels so far, in order, inputs included; the outcome is not a member.
    pub fn trace(&self) -> Vec<Label> {
        lock(&self.events).trace.clone()
    }

    /// The next event for the host; waits for it without limit.
    pub fn wait_event(&self) -> Event {
        self.event_soon();
        let mut events = lock(&self.events);
        loop {
            if let Some(event) = self.taken(&mut events) {
                return event;
            }
            events.awaited += 1;
            events = self.events_ready.wait(events).unwrap_or_else(PoisonError::into_inner);
            events.awaited -= 1;
        }
    }

    /// How many events the host has not taken yet.
    pub fn unread(&self) -> usize {
        self.unread.load(Ordering::SeqCst) as usize
    }

    /// Whether there is an event for the host, or one comes within some microseconds: an input
    /// is often answered sooner than a thread falls asleep and is woken.
    pub fn event_soon(&self) -> bool {
        self.watch(|| self.unread() > 0)
    }

    /// Looks again and again for a short time whether `there` holds. Not on a machine with one
    /// core, where nothing happens meanwhile.
    fn watch(&self, there: impl Fn() -> bool) -> bool {
        for _ in 0..self.looks {
            if there() {
                return true;
            }
            crate::sync::pause();
        }
        there()
    }

    /// The next event for the host; waits for one for at most `timeout`.
    pub fn next_event(&self, timeout: Duration) -> Option<Event> {
        if !timeout.is_zero() {
            self.event_soon();
        }
        let deadline = Instant::now() + timeout;
        let mut events = lock(&self.events);
        loop {
            if let Some(event) = self.taken(&mut events) {
                return Some(event);
            }
            if std::mem::take(&mut events.nudged) {
                return None;
            }
            let now = Instant::now();
            if now >= deadline {
                return None;
            }
            events.awaited += 1;
            let (guard, _) = self
                .events_ready
                .wait_timeout(events, deadline - now)
                .unwrap_or_else(PoisonError::into_inner);
            events = guard;
            events.awaited -= 1;
        }
    }
}
