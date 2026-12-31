//! PIM: the parallel runtime of StreamLog on the CPU, after the implementation contract of
//! specification §5.
//!
//! A program is compiled once ([`code`]) and run by a fixed number of worker threads ([`rt`]),
//! each with a run queue of its own, from which it takes the newest task (`lanes`). Each task is a
//! resumable interpreter state
//! with its own binding store ([`task`], [`store`]); pure queries run on a trail-based
//! depth-first engine ([`engine`]); `tabled all` and `@gpu all` read `ext(p)`, computed
//! once at load by semi-naive iteration ([`tabled`]). A predicate whose extension depends
//! on the sets a query passes (relation positions, specification v0.12) has it computed
//! when a `tabled all` or an `@gpu all` first asks for it, at the values of its relation
//! positions, by strata and components ([`relations`]), and kept for the run. The requests
//! of `@gpu all` queries
//! go through the batcher of `streamlog-delta` and are evaluated together; the annotation
//! does not change a result (Theorem 4(a)).
//!
//! [`Machine`] is the embedding interface: it starts a run and hands the visible events,
//! quiescence and the outcome to the host, which may supply inputs. [`UncontrolledRun`]
//! and [`ControlledRun`] are the two test modes of §5.

pub mod code;
pub mod collect;
pub mod controlled;
pub mod counters;
pub mod engine;
pub mod frames;
pub mod groups;
pub mod holders;
mod lanes;
pub mod ops;
pub mod orpar;
pub mod path;
pub mod query;
pub mod relations;
pub mod report;
pub mod rt;
mod sole;
pub mod store;
pub mod sync;
mod table;
pub mod tabled;
pub mod task;

#[cfg(all(test, loom))]
mod model;

pub use controlled::{Batching, ControlledRun};
pub use query::{Answers, Next};
pub use rt::{Census, Event, Stop};
pub use streamlog_delta::{Engine, Policy};
pub use streamlog_harness::{SharedLog, TestLog};

use code::Code;
use rt::{Shared, Work, lock};
use std::sync::Arc;
use std::thread::JoinHandle;
use std::time::Duration;
use streamlog_core::{FutState, Label, Program, Symbol, Term};
use streamlog_delta::datalog::{Evaluation, Rules};
use streamlog_harness::{Observation, Uncontrolled};
use sync::Mutex;
use task::{Mode, Ran, Task};

/// What a run calls when the host has something to read ([`Config::on_event`]).
#[derive(Clone)]
pub struct Hook(pub Arc<dyn Fn() + Send + Sync>);

impl std::fmt::Debug for Hook {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Hook")
    }
}

/// Ends the waits of the host early ([`Machine::nudger`]).
#[derive(Clone)]
pub struct Nudger(std::sync::Weak<Shared>);

impl Nudger {
    /// The host's call of [`Machine::next_event`] that waits now, or else its next one, gives
    /// `None` at once if there is no event, and [`Config::on_event`] is called. Nothing happens once
    /// the machine is gone.
    pub fn nudge(&self) {
        if let Some(rt) = self.0.upgrade() {
            rt.nudge();
        }
    }
}

/// How a run is executed.
#[derive(Clone, Debug)]
pub struct Config {
    /// The number of worker threads.
    pub workers: usize,
    /// The transitions a task may take in one turn before it goes to the back of the run
    /// queue (§5, F1). Steps of a pure search count.
    pub quantum: u32,
    /// The limit on the number of tasks that exist at one time. Reaching it stops the run
    /// with a diagnostic (§5, X5).
    pub max_tasks: usize,
    /// With a seed, the length of every turn is drawn at random between one transition
    /// and the quantum. This varies the interleavings from run to run; F1 holds as before.
    pub jitter: Option<u64>,
    /// How `@gpu all` is evaluated. With a policy, the requests of the tasks that stand at
    /// such a query are collected and evaluated in batches, which are flushed by size, by
    /// timeout or when no task is runnable (§5). Without one there are no batches: the
    /// query is evaluated at its own transition, as `tabled all` is.
    pub batch: Option<Policy>,
    /// The engine that evaluates the batches, built for the program that runs (see
    /// [`code::Code::extensions`]). Without one the device `cores` is used, every core of the
    /// CPU ([`code::Code::default_engine`]). A batch on which the engine fails is evaluated on the
    /// `cpu` device, and the failure is kept as a diagnostic: a device failure changes no result.
    pub engine: Option<Arc<dyn Engine>>,
    /// Test mode: the batch record and the test event sequence of §5.1 are written here.
    pub record: Option<SharedLog>,
    /// The transitions the run may take before it pauses (`Event::Paused`); none: no
    /// limit. `Machine::resume` grants more. A worker takes the transitions of a turn from
    /// the budget before the turn and gives back what the turn did not use, so the run
    /// takes exactly this many transitions, steps of pure searches included, and then
    /// holds every task at a safe point (F1). With a budget no search splits (`orpar`),
    /// so every step is a step of its own task's turn. On one worker the point at which
    /// a run pauses is the same every time.
    pub budget: Option<u64>,
    /// Count what the run does (`counters`): read with [`Machine::counters`] at its end.
    pub counters: bool,
    /// Keep a line per batch of `@gpu all` requests (C28): read with [`Machine::batches`].
    pub batches: bool,
    /// Record the run for replay on the reference machine (W4): read with
    /// [`Machine::record`] at its end.
    pub recording: bool,
    /// Keep every visible label, for [`Machine::trace`]. Off by default: a run that is not
    /// checked against a trace keeps none, so a long run does not grow by its labels.
    /// A recorded run keeps them in any case.
    pub trace: bool,
    /// Reclaim the futures and channels that nothing can reach any more (W5): when the
    /// table of resources has grown by the live count after the last collection, and by at
    /// least this many, the workers stop at their next safe points and the table is
    /// collected (`collect`). `Some(0)` collects at every allocation, for tests. `None`:
    /// never. Recorded runs and the controlled harness (no workers) never collect.
    ///
    /// A pure search gives back the frames that it cannot reach any more by the same setting
    /// (`frames`), in every kind of run: when it has grown to four times this many cells and by
    /// three times what the last collection left, or later if that promises little. `Some(0)`: before
    /// every step. `None`: only on backtracking and at its end.
    pub collect: Option<usize>,
    /// The outputs the host may leave unread: a task at an output step waits while more are
    /// pending (backpressure; the step itself is unchanged). `None`: no limit, for a host
    /// that does not read the events. `streamlog run` sets a limit, so that a program that
    /// writes faster than its output is printed does not grow without bound.
    pub max_pending: Option<usize>,
    /// Called when an event comes that the host has not been told of: when it is the only one
    /// unread. A host that then reads until nothing is left misses none, and need not wait in
    /// [`Machine::next_event`]. It is called on a thread of the run, which holds locks: it must not
    /// wait, and not call the machine.
    pub on_event: Option<Hook>,
    /// The inputs are events too, `Event::Label(Label::In(..))`, each in its place among the others.
    pub show_inputs: bool,
}

impl Config {
    /// The default configuration that keeps the trace of visible labels.
    pub fn traced() -> Config {
        Config { trace: true, ..Config::default() }
    }
}

impl Default for Config {
    fn default() -> Config {
        Config {
            workers: streamlog_memory::processors(),
            quantum: 256,
            max_tasks: 1_000_000,
            jitter: None,
            batch: Some(Policy::default()),
            engine: None,
            record: None,
            budget: None,
            counters: false,
            batches: false,
            recording: false,
            trace: false,
            collect: Some(1 << 16),
            max_pending: None,
            on_event: None,
            show_inputs: false,
        }
    }
}

/// Compiles a well-typed program for this machine: `ext(p)` for every GPU-eligible
/// predicate, then the code.
///
/// `ext(p)` is computed on every core: by `streamlog_delta::datalog` on the device
/// `cores`, independent components at the same time. If that evaluation refuses the
/// program (a relation too large for its 32-bit indices, say), the evaluation by terms
/// (`tabled::extensions`, on one core) computes it instead; both give the least model.
///
/// Runs on a stack that holds the deepest program the parsers accept
/// (`streamlog_core::deep`).
///
/// A program that still holds operator notation is elaborated first
/// (`streamlog_check::elaborate`).
pub fn load(prog: &Program) -> Result<Arc<Code>, String> {
    streamlog_core::deep(|| {
        if prog.has_notation() {
            let mut expanded = prog.clone();
            streamlog_check::elaborate(&mut expanded)
                .map_err(|es| es.iter().map(ToString::to_string).collect::<Vec<_>>().join("\n"))?;
            return load(&expanded);
        }
        let on_cores = tabled::rules(prog).and_then(|rules| {
            let evaluation = streamlog_delta::datalog::evaluate(&streamlog_delta::Cores::new(), &rules)?;
            Ok(tabled::extensions_of(evaluation))
        });
        let extensions = match on_cores {
            Ok(extensions) => extensions,
            Err(_) => tabled::extensions(prog)?.into_iter().map(|(p, rows)| (p, rows.into())).collect(),
        };
        Ok(Arc::new(code::compile(prog, extensions)?))
    })
}

/// As [`load`], for a program asked a query (`streamlog_syntax::load_query`) and elaborated, whose
/// answers [`Answers`] gives: no `ext(p)` is computed. Only the all forms of processes read them,
/// and the one process of such a program asks the query with `once`.
pub fn load_asked(prog: &Program) -> Result<Arc<Code>, String> {
    streamlog_core::deep(|| Ok(Arc::new(code::compile(prog, Default::default())?)))
}

/// As [`load`], with the rules of the program (`tabled::rules`) evaluated by `evaluate`: on a
/// device, with `streamlog_delta::datalog`. What it computes is read as it is, by the codes that the
/// evaluation gave the constants.
/// An error of `evaluate` is the error of the load; nothing is computed here instead.
/// Unlike [`load`], it runs on the caller's stack: for a deeply nested program, call it
/// inside `streamlog_core::deep`.
pub fn load_with(
    prog: &Program,
    evaluate: &dyn Fn(&Rules) -> Result<Evaluation, String>,
) -> Result<Arc<Code>, String> {
    let rules = tabled::rules(prog)?;
    let extensions = tabled::extensions_of(evaluate(&rules)?);
    Ok(Arc::new(code::compile(prog, extensions)?))
}

/// The initial task: the initial process in a frame of its own.
fn initial_task(rt: &Shared) -> Box<Task> {
    let mut root = Box::new(Task::new(rt.next_task_id(), rt.code.main));
    root.store.alloc(rt.code.main_slots);
    root.root = true;
    root
}

/// Reports a panic of a worker as a fault of the run, so that the host does not wait for
/// an outcome that cannot come.
struct OnPanic<'a>(&'a Shared);

impl Drop for OnPanic<'_> {
    fn drop(&mut self) {
        // Under the model checker a panic is the report of the checker itself, and the
        // locks must not be touched while it unwinds.
        if cfg!(not(loom)) && std::thread::panicking() {
            self.0.stop(Stop::Fault("a worker thread panicked".into()));
        }
    }
}

fn worker(rt: &Shared, index: u64) {
    let _guard = OnPanic(rt);
    lanes::enter(index as usize);
    let mut rng = rt.config.jitter.map(|seed| (seed ^ index.wrapping_mul(0x9E37_79B9_7F4A_7C15)) | 1);
    let quantum = rt.config.quantum.max(1);
    let counting = rt.config.counters;
    if counting {
        counters::start();
    }
    let mut next = rt.next_work(false);
    while let Some(work) = next {
        let turn = match &mut rng {
            None => quantum,
            Some(x) => {
                *x ^= *x << 13;
                *x ^= *x >> 7;
                *x ^= *x << 17;
                1 + (*x % u64::from(quantum)) as u32
            }
        };
        next = match work {
            Work::Task(task) => match rt.grant(turn) {
                // The budget of the run is spent: the task goes back to where it was, and
                // the worker waits for more.
                0 => {
                    rt.hold_back(Work::Task(task));
                    rt.next_work(false)
                }
                granted => {
                    let mut left = granted;
                    lanes::turn(true);
                    let ran = task::run_within(task, rt, Mode::Quantum(granted), &mut left);
                    lanes::turn(false);
                    rt.refund(left);
                    if counting {
                        counters::count(|c| {
                            c.turns += 1;
                            c.transitions += u64::from(granted - left);
                            match &ran {
                                Ran::Suspended => c.suspensions += 1,
                                Ran::Parked => c.parks += 1,
                                Ran::Staged => c.staged += 1,
                                Ran::Ended | Ran::Failed => c.ended += 1,
                                _ => {}
                            }
                        });
                    }
                    match ran {
                        // A task that is still runnable goes to the back of the queue (F2),
                        // or on, if no other task is waiting.
                        Ran::Yielded(task) => rt.requeue(task),
                        _ => rt.next_work(true),
                    }
                }
            },
            // A part of the search of some task's `all` (`orpar`), for as many turns as
            // nothing else wants the worker.
            Work::Job(job) => orpar::help(rt, job, turn),
        };
    }
    if let Some(mine) = counters::take() {
        lock(&rt.counters).add(&mine);
    }
    engine::add_calls();
}

/// A run of a program under the machine's own scheduler.
pub struct Machine {
    rt: Arc<Shared>,
    /// The threads of the workers started so far.
    workers: Arc<Mutex<Vec<JoinHandle<()>>>>,
}

impl Machine {
    /// Starts a run: the initial state has one task, the initial process.
    pub fn start(code: Arc<Code>, config: Config) -> Machine {
        let rt = Shared::new(code, config);
        let workers = Arc::new(Mutex::new(Vec::new()));
        let (of, threads) = (Arc::downgrade(&rt), workers.clone());
        rt.start_when_needed(move |i| {
            let Some(rt) = of.upgrade() else { return };
            let mut threads = lock(&*threads);
            // Once a run is to stop, its threads are waited for, and no further one comes
            // (`Machine::join`).
            if rt.is_stopping() {
                return;
            }
            let run = {
                let rt = rt.clone();
                move || {
                    rt.no_longer_idle();
                    worker(&rt, i);
                }
            };
            let thread = std::thread::Builder::new()
                .name(format!("pim-{i}"))
                // Unification and the construction of values recurse over terms.
                .stack_size(16 << 20)
                .spawn(run);
            match thread {
                Ok(thread) => threads.push(thread),
                // The run goes on with the workers it has, if it has any.
                Err(why) if threads.is_empty() => panic!("a worker thread cannot be started: {why}"),
                Err(_) => rt.no_longer_idle(),
            }
        });
        let root = initial_task(&rt);
        if rt.born() {
            rt.dispatch(root);
        } else {
            rt.stop(Stop::Resource("the limit on live tasks is zero".into()));
        }
        Machine { rt, workers }
    }

    /// The next thing the host can see: a visible label, quiescence, the outcome, or a
    /// stop. `None` if nothing came within `timeout`, or if the wait was ended ([`Machine::nudger`]).
    pub fn next_event(&self, timeout: Duration) -> Option<Event> {
        self.rt.next_event(timeout)
    }

    /// What ends a wait in [`Machine::next_event`] from another thread, for a host that waits for
    /// something else as well.
    pub fn nudger(&self) -> Nudger {
        Nudger(Arc::downgrade(&self.rt))
    }

    /// How many events wait for the host now. A host that offers inputs before the run is
    /// quiescent can take a report of quiescence that is out of date: the run may have gone on
    /// and be quiescent again, with its labels and the next report still to be read.
    pub fn unread(&self) -> usize {
        self.rt.unread()
    }

    /// Whether something waits for the host, or comes within some microseconds. For a host that
    /// has work of its own to do before it waits: to pass on what it has collected.
    pub fn event_soon(&self) -> bool {
        self.rt.event_soon()
    }

    /// The next thing the host can see; waits for it without limit. After the outcome or
    /// a stop nothing more comes.
    pub fn wait_event(&self) -> Event {
        self.rt.wait_event()
    }

    /// Sets the budget of a run with a budget (`Config::budget`) to exactly `transitions`,
    /// dropping what was left of it, and lets it go on: what a host that grants budgets in
    /// slices uses after each `Event::Paused`.
    pub fn set_budget(&self, transitions: u64) {
        self.rt.set_budget(transitions);
    }

    /// Pauses a run with a budget (`Config::budget`) at its next safe points, whatever is
    /// left of the budget: `Event::Paused` follows, and `resume` lets it go on (with what was
    /// left, plus what it grants). Without a budget, nothing happens.
    pub fn hold(&self) {
        self.rt.hold();
    }

    /// The transitions a run with a budget (`Config::budget`) may still take; `None`
    /// without one.
    pub fn budget_left(&self) -> Option<u64> {
        self.rt.budget_left()
    }

    /// More transitions for a run with a budget (`Config::budget`), after
    /// `Event::Paused` or before: the run goes on until it has taken them too.
    pub fn resume(&self, transitions: u64) {
        self.rt.resume(transitions);
    }

    /// The input `c?v` (R-IN). Refused, with nothing changed, unless a task is at a
    /// receive on `c` and `v` is a value of the payload type.
    pub fn offer(&self, channel: &Symbol, value: &Term) -> Result<(), String> {
        match self.rt.offer(channel, value)? {
            true => Ok(()),
            false => Err(format!("no task is receiving on `{channel}`")),
        }
    }

    /// As [`Machine::offer`], for a host that offers inputs while the run goes on: `false`, and
    /// nothing changes, if no task is at a receive on `c`. [`Machine::receiving`] may have named the
    /// channel a moment before: a task that waits there is removed when its group fails.
    pub fn offer_if_receiving(&self, channel: &Symbol, value: &Term) -> Result<bool, String> {
        self.rt.offer(channel, value)
    }

    /// The environment channels on which a task is at a receive, in declaration order.
    /// Stable while the state is quiescent.
    pub fn receiving(&self) -> Vec<Symbol> {
        self.rt.receiving()
    }

    /// The store entry of a future bound by the `ν` prefix of the initial process.
    pub fn inspect(&self, future: &Symbol) -> Option<FutState> {
        self.rt.inspect(future)
    }

    /// The visible labels so far, inputs included, in order.
    pub fn trace(&self) -> Vec<Label> {
        self.rt.trace()
    }

    /// The live futures and channels, the size of their table, the collections made and
    /// the resources they freed (`Config::collect`).
    pub fn resources_live(&self) -> [u64; 4] {
        self.rt.table_counts()
    }

    /// The futures and channels that settling and the removal of doomed tasks visit: those
    /// that may have a waiter or a message now (0 in a program that keeps no notes).
    pub fn resources_noted(&self) -> usize {
        self.rt.noted()
    }

    pub fn census(&self) -> Census {
        self.rt.census()
    }

    /// Test mode: the batch record and the test event sequence so far (§5.1). `None`
    /// unless the configuration asked for a record and `@gpu all` is batched.
    pub fn test_log(&self) -> Option<TestLog> {
        Some(self.rt.bulk.as_ref()?.record.as_ref()?.snapshot())
    }

    /// The failures of a device that were made up for by evaluating the batch elsewhere.
    pub fn device_diagnostics(&self) -> Vec<String> {
        self.rt.bulk.as_ref().map(|bulk| bulk.batcher.diagnostics()).unwrap_or_default()
    }

    /// The deadlock diagnostic (§5). Meaningful once the run has halted with `δ`.
    pub fn deadlock_report(&self) -> String {
        report::deadlock_report(&self.rt)
    }

    /// The parts of `all` searches that were handed over to idle workers so far
    /// (`orpar`).
    pub fn splits(&self) -> u64 {
        self.rt.splits.load(std::sync::atomic::Ordering::Relaxed)
    }

    /// Ends the run from outside: the workers finish their turns and stop. Returns the
    /// diagnostic of §5, X4: whether the state was quiescent and whether an `err` label
    /// had been emitted.
    pub fn interrupt(&self) -> String {
        self.join();
        report::interruption_report(&self.rt)
    }

    /// Every task that exists and where it stands. Meaningful once the workers have
    /// stopped: after the outcome, a stop, or [`Machine::interrupt`].
    pub fn task_list(&self) -> String {
        report::task_list(&self.rt)
    }

    /// What the run did (`Config::counters`), once the workers have stopped; `None` if the
    /// run did not count. Stops the workers.
    pub fn counters(&self) -> Option<counters::Counters> {
        self.join();
        self.rt.config.counters.then(|| lock(&self.rt.counters).clone())
    }

    /// The record of the run (`Config::recording`): text for `streamlog replay`, without the
    /// outcome, which the host adds. Stops the workers.
    pub fn record(&self) -> String {
        self.join();
        self.rt.record()
    }

    /// The batches of `@gpu all` requests evaluated so far (`Config::batches`, C28): a line
    /// each, with the device, the requests by predicate and why the batch was formed.
    pub fn batches(&self) -> Vec<String> {
        self.rt.bulk.as_ref().map(|bulk| bulk.batcher.view()).unwrap_or_default()
    }

    fn join(&self) {
        self.rt.stop_workers();
        let workers = std::mem::take(&mut *lock(&*self.workers));
        for worker in workers {
            // A panic of a worker has been reported as a fault already.
            let _ = worker.join();
        }
    }
}

impl Drop for Machine {
    fn drop(&mut self) {
        self.join();
    }
}

/// The machine under the uncontrolled harness of §5.2: scheduling is the machine's own.
pub struct UncontrolledRun {
    machine: Machine,
    /// How long `observe` waits for the next observation before it gives up (§5.1,
    /// *Pass criterion*: the watchdog).
    pub watchdog: Duration,
    halted: bool,
}

impl UncontrolledRun {
    pub fn new(code: Arc<Code>, config: Config) -> UncontrolledRun {
        UncontrolledRun {
            machine: Machine::start(code, config),
            watchdog: Duration::from_secs(20),
            halted: false,
        }
    }

    pub fn machine(&self) -> &Machine {
        &self.machine
    }
}

impl Uncontrolled for UncontrolledRun {
    fn observe(&mut self) -> Result<Observation, String> {
        if self.halted {
            return Err("the run has already halted".into());
        }
        match self.machine.next_event(self.watchdog) {
            Some(Event::Label(label)) => Ok(Observation::Event(label)),
            Some(Event::Quiescent) => Ok(Observation::Quiescent),
            Some(Event::Halt(outcome)) => {
                self.halted = true;
                Ok(Observation::Outcome(outcome))
            }
            Some(Event::Stopped(Stop::Resource(why))) => Err(format!("resource stop: {why}")),
            Some(Event::Stopped(Stop::Fault(why))) => Err(format!("fault: {why}")),
            // The harness runs without a budget, so nothing pauses.
            Some(Event::Paused) => Err("the run paused, and the harness gives it no budget".into()),
            None => Err(format!(
                "the watchdog expired: no observation within {:?} ({:?})",
                self.watchdog,
                self.machine.census()
            )),
        }
    }

    fn input(&mut self, channel: &Symbol, value: &Term) -> Result<(), String> {
        self.machine.offer(channel, value)
    }

    fn inspect(&self, future: &Symbol) -> Option<FutState> {
        self.machine.inspect(future)
    }
}

#[cfg(all(test, not(loom)))]
mod tests {
    use super::*;

    /// The engine that stands in for a device has a copy of all relations: it is made for the first
    /// batch that the device fails, and gives the answers then.
    #[test]
    fn the_engine_that_stands_in_is_made_when_a_device_fails() {
        struct Fails(Arc<dyn streamlog_delta::Engine>, bool);
        impl streamlog_delta::Engine for Fails {
            fn device(&self) -> &str {
                "fails"
            }
            fn evaluate(
                &self,
                batch: &[streamlog_delta::Request],
            ) -> Result<Vec<streamlog_delta::Answer>, String> {
                if self.1 { Err("no answer today".into()) } else { self.0.evaluate(batch) }
            }
        }
        let src = "
            :- table e(-int, -int) = {(1, 2), (2, 3)}.
            :- ext n : ch(int).
            main :- S = @gpu all(X : e(X, _)), once set::card(S, N), n ! N.";
        let prog = streamlog_syntax::load(src, streamlog_syntax::Syntax::Kl1).expect("the program is read");
        for fails in [false, true] {
            let code = load(&prog).expect("the program loads");
            let cores = streamlog_delta::ColumnEngine::new(streamlog_delta::Cpu, &code.extensions()).unwrap();
            let engine = Fails(Arc::new(cores), fails);
            let config = Config { engine: Some(Arc::new(engine)), ..Config::default() };
            let machine = Machine::start(code.clone(), config);
            assert!(matches!(machine.wait_event(), Event::Label(label) if label.to_string() == "n!2"));
            assert_eq!(machine.wait_event(), Event::Halt(streamlog_core::Outcome::Completed));
            assert_eq!(machine.device_diagnostics().len(), usize::from(fails));
            machine.join();
            assert_eq!(code.stand_in_made(), fails);
        }
    }

    /// A worker is started when there is work for it: one for a run with one task, all of them for
    /// a tree of tasks, and none after the last.
    #[test]
    fn workers_are_started_when_there_is_work_for_them() {
        let run = |src: &str| {
            let prog =
                streamlog_syntax::load(src, streamlog_syntax::Syntax::Kl1).expect("the program is read");
            let config = Config { workers: 6, ..Config::default() };
            let machine = Machine::start(load(&prog).expect("the program loads"), config);
            assert_eq!(machine.wait_event(), Event::Halt(streamlog_core::Outcome::Completed));
            let started = lock(&*machine.workers).len();
            machine.join();
            // None comes once the run is over.
            for _ in 0..10 {
                machine.rt.call();
            }
            assert_eq!(lock(&*machine.workers).len(), 0);
            started
        };
        assert_eq!(run("main :- true."), 1);
        // Those that work are not counted as idle, or searches would be split for nobody.
        let spin = "
            :- proc spin(+int).
            spin(N) :- spin(N + 1).
            main :- spin(0) | spin(0) | spin(0).";
        let prog = streamlog_syntax::load(spin, streamlog_syntax::Syntax::Kl1).unwrap();
        let machine = Machine::start(load(&prog).unwrap(), Config { workers: 3, ..Config::default() });
        let until = std::time::Instant::now() + Duration::from_secs(20);
        while machine.rt.idle() > 0 {
            assert!(std::time::Instant::now() < until, "{} workers count as idle", machine.rt.idle());
            std::thread::sleep(Duration::from_millis(1));
        }
        drop(machine);
        let tree = "
            :- proc tree(+int).
            tree(N) :- if N > 0 then spawn tree(N - 1), tree(N - 1) else true.
            main :- tree(16).";
        assert_eq!((0..20).map(|_| run(tree)).max(), Some(6));
    }
}
