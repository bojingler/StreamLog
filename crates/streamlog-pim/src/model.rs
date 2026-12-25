//! Model check of the wake protocol and of halting detection (specification §5, F3 to F6
//! and X1), with the `loom` model checker.
//!
//! Each test runs a small program on two workers and a host thread, with the locks, the
//! condition variables and the atomics of the runtime replaced by loom's. Loom then
//! executes the test under every interleaving of those operations, up to a bound on the
//! number of preemptions, and fails if in some interleaving
//!
//! - a thread waits for ever: a wake that was lost, or an outcome that was never reported
//!   (loom reports the deadlock);
//! - the host sees anything but the events the semantics allows, in order, with exactly
//!   one outcome and nothing after it.
//!
//! Run with
//!
//! ```text
//! RUSTFLAGS="--cfg loom" cargo test -p streamlog-pim --lib model
//! ```
//!
//! `LOOM_MAX_PREEMPTIONS` sets the bound (default here: 3).

use crate::rt::{Event, Shared};
use crate::{Config, initial_task, worker};
use std::time::Duration;
use streamlog_check::elaborate;
use streamlog_core::{Label, Symbol, Term};
use streamlog_syntax::load_formal;

const WORKERS: u64 = 2;

/// Runs `src` under every interleaving within the bound. The host answers a quiescent
/// state with `input`; the events it sees must be exactly `expected`. Returns the numbers
/// of executions in which a search handed parts of its tree to the other worker (`orpar`),
/// in which a job handed a part of its own to its waiting owner, and in which a job
/// handed over itself to its waiting owner.
fn explore(src: &str, quantum: u32, input: Option<(&str, i64)>, expected: &'static str) -> [usize; 3] {
    let [splits, parts, whole, _] = explore_within(src, quantum, None, None, WORKERS, 3, input, expected);
    [splits, parts, whole]
}

/// As [`explore`], with a collection of the resources wanted at every chance
/// (`Config::collect`, `crate::collect`): the workers stop between their turns and one of
/// them collects. Returns the number of executions in which some collection freed a
/// resource.
fn explore_collecting(src: &str, quantum: u32, input: Option<(&str, i64)>, expected: &'static str) -> usize {
    explore_within(src, quantum, None, Some(1), WORKERS, 3, input, expected)[3]
}

/// As [`explore`], for a run with a budget of transitions (`Config::budget`): the host
/// grants as many again at every pause, and the pauses are not among the events compared.
/// With `collect`, as `Config::collect`; the fourth count is of the executions in which a
/// collection freed a resource.
fn explore_within(
    src: &str,
    quantum: u32,
    budget: Option<u64>,
    collect: Option<usize>,
    workers: u64,
    preemptions: usize,
    input: Option<(&str, i64)>,
    expected: &'static str,
) -> [usize; 4] {
    explore_with(src, quantum, budget, collect, workers, preemptions, input, false, expected)
}

/// As [`explore_within`]; with `eager` there is one input, and the host offers it as soon as it sees
/// the failure of a member of a group, and again when the run is quiescent if no task took it.
#[allow(clippy::too_many_arguments)]
fn explore_with(
    src: &str,
    quantum: u32,
    budget: Option<u64>,
    collect: Option<usize>,
    workers: u64,
    preemptions: usize,
    input: Option<(&str, i64)>,
    eager: bool,
    expected: &'static str,
) -> [usize; 4] {
    let mut prog = load_formal(src).unwrap_or_else(|ds| panic!("{ds:?}"));
    elaborate(&mut prog).unwrap_or_else(|es| panic!("{es:?}"));
    let code = crate::load(&prog).expect("the program compiles");
    let input = input.map(|(c, v)| (Symbol::new(c), Term::int(v)));

    let mut builder = loom::model::Builder::new();
    // `LOOM_MAX_PREEMPTIONS` overrides the bound of the model.
    if builder.preemption_bound.is_none() {
        builder.preemption_bound = Some(preemptions);
    }
    builder.max_branches = 100_000;
    // The executions are counted outside the model, with a counter loom does not see.
    let executions = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let with_parts: std::sync::Arc<[std::sync::atomic::AtomicUsize; 4]> = Default::default();
    let (counter, parts) = (executions.clone(), with_parts.clone());
    builder.check(move || {
        counter.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let config = Config {
            workers: workers as usize,
            quantum,
            max_tasks: 64,
            jitter: None,
            batch: None,
            engine: None,
            record: None,
            budget,
            counters: false,
            batches: false,
            recording: false,
            trace: false,
            collect,
            max_pending: None,
            on_event: None,
            show_inputs: false,
        };
        // A plain `Arc`: the reference count is not part of the protocol under test.
        let rt: std::sync::Arc<Shared> = Shared::new(code.clone(), config);
        let root = initial_task(&rt);
        assert!(rt.born());
        rt.dispatch(root);
        let workers: Vec<_> = (0..workers)
            .map(|i| {
                let rt = rt.clone();
                loom::thread::spawn(move || worker(&rt, i))
            })
            .collect();

        // The host: it takes every event, and answers quiescence with the input.
        let mut seen: Vec<String> = Vec::new();
        let mut taken = false;
        loop {
            match rt.wait_event() {
                Event::Label(label) => {
                    seen.push(label.to_string());
                    if eager && matches!(label, Label::Caught(_)) && !taken {
                        let (c, v) = input.as_ref().expect("an input");
                        taken = rt.offer(c, v).expect("the input is one of the program");
                    }
                }
                // A report that the input has overtaken.
                Event::Quiescent if eager && taken => {}
                Event::Quiescent => {
                    seen.push("quiescent".into());
                    let (c, v) = input.as_ref().expect("the program waits for an input");
                    taken = rt.offer(c, v).expect("the input is one of the program");
                    assert!(taken, "a task is receiving");
                }
                Event::Halt(outcome) => {
                    seen.push(Label::Halt(outcome).to_string());
                    break;
                }
                Event::Stopped(why) => panic!("the run was stopped: {why:?}"),
                // Every worker holds at a safe point: grant the budget again.
                Event::Paused => rt.resume(budget.expect("only a run with a budget pauses")),
            }
        }
        // The outcome ends the work of the workers: none waits for a task that cannot come.
        for worker in workers {
            worker.join().expect("a worker does not panic");
        }
        // One trace, or several with ` | ` between them.
        let seen = seen.join(" ");
        assert!(expected.split(" | ").any(|trace| trace == seen), "`{seen}` is not `{expected}`");
        assert_eq!(rt.next_event(Duration::ZERO), None, "an event after the outcome");
        let counts = [&rt.splits, &rt.answered[0], &rt.answered[1]];
        for (count, executions) in counts.iter().zip(parts.iter()) {
            if count.load(std::sync::atomic::Ordering::Relaxed) > 0 {
                executions.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            }
        }
        if rt.table_counts()[3] > 0 {
            parts[3].fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
    });
    let executions = executions.load(std::sync::atomic::Ordering::Relaxed);
    println!("`{expected}`: {executions} executions, preemption bound {:?}", builder.preemption_bound);
    // A model that explored a handful of executions has not interleaved the workers.
    assert!(executions > 100, "only {executions} executions were explored");
    with_parts.each_ref().map(|n| n.load(std::sync::atomic::Ordering::Relaxed))
}

/// F4 and F5 on a future: the waiter either finds the value or is woken by the bind.
#[test]
fn a_bind_and_a_wait_never_miss_each_other() {
    explore(
        "Ext: out : ch(int)\n\
         main = (νφ:int) ( wait φ(x) . out⟨x⟩ . 0 | (φ! := 1) . 0 )\n",
        256,
        None,
        "out!1 ✓",
    );
}

/// F6: a resolved future wakes every waiter.
#[test]
fn a_bind_wakes_every_waiter() {
    explore(
        "Ext: out : ch(int)\n\
         main = (νφ:int) ( wait φ(x) . out⟨x⟩ . 0 | ( wait φ(y) . out⟨y⟩ . 0 | (φ! := 1) . 0 ) )\n",
        256,
        None,
        "out!1 out!1 ✓",
    );
}

/// F4 to F6 on a channel of capacity one: the sender blocks on the full mailbox and the
/// receiver waits on the empty one; each is woken by the other's step.
#[test]
fn a_sender_and_a_receiver_never_miss_each_other() {
    explore(
        "Ext: out : ch(int)\n\
         main = (νc:int, 1) ( c(x) . c(y) . out⟨y⟩ . 0 | c⟨1⟩ . c⟨2⟩ . 0 )\n",
        256,
        None,
        "out!2 ✓",
    );
}

/// R-ERROR: the poisoning of an owned future wakes its waiter, after the `err` label.
#[test]
fn a_failing_owner_wakes_the_waiter() {
    explore(
        "Ext: out : ch(int)\n\
         main = (νφ:int) ( wait φ(x) . out⟨x⟩ . 0 | (1 = 2) . (φ! := 1) . 0 )\n",
        256,
        None,
        "err(fail) err(poisoned(fail)) ✓",
    );
}

/// Halting: a deadlock is detected in every interleaving, once, and the workers stop.
#[test]
fn a_deadlock_is_reported_exactly_once() {
    explore(
        "main = (νφ:int) (νψ:int) ( wait φ(x) . (ψ! := x) . 0 | wait ψ(y) . (φ! := y) . 0 )\n",
        256,
        None,
        "δ",
    );
}

/// F3 and quiescence: a task parked on an environment channel is not run, the state is
/// reported quiescent exactly when nothing else can move, and the input restarts the run.
#[test]
fn quiescence_is_reported_once_and_the_input_restarts_the_run() {
    explore(
        "Ext: out : ch(int), go : ch(int)\n\
         main = (νφ:int) ( go(x) . (φ! := x) . 0 | wait φ(y) . out⟨y⟩ . 0 )\n",
        256,
        Some(("go", 7)),
        "quiescent out!7 ✓",
    );
}

/// Or-parallel `all` (`orpar`): when the other worker waits, the search hands it the
/// alternatives it has not tried; the answers of both parts make the set, in every
/// interleaving, whether the owner or the other worker runs the job, and the owner waits
/// for a job under the other worker without missing its end. (An alternative is a call that calls another
/// predicate: a step is a call, so the search pauses between the two with the other alternatives open.)
#[test]
fn an_all_split_between_two_workers_loses_no_answer() {
    let [with_parts, _, whole] = explore(
        "data bit = a | b\n\
         Ext: out : ch(set(bit))\n\
         pred is : +bit × −bit\n\
         is(y, x) :- x = y . 0\n\
         pred digit : −bit\n\
         digit(x) :- is(a, x) . 0\n\
         digit(x) :- is(b, x) . 0\n\
         main = (∃r:set(bit)) (∃x:bit) (r = all(x : digit(x))) . out⟨r⟩ . 0\n",
        1,
        None,
        "out!{a,b} ✓",
    );
    println!("parts were handed over in {with_parts} executions, a job to its owner in {whole}");
    assert!(with_parts > 0, "no execution handed a part over");
    assert!(whole > 0, "no job handed over itself to its waiting owner");
}

/// The same with three alternatives: a job that still has a choice point when its owner
/// waits splits off a part for it and goes on, and no answer is lost or found twice.
#[test]
fn a_waiting_owner_gets_a_part_and_loses_no_answer() {
    let [with_parts, given, _] = explore(
        "data trit = a | b | c\n\
         Ext: out : ch(set(trit))\n\
         pred is : +trit × −trit\n\
         is(y, x) :- x = y . 0\n\
         pred digit : −trit\n\
         digit(x) :- is(a, x) . 0\n\
         digit(x) :- is(b, x) . 0\n\
         digit(x) :- is(c, x) . 0\n\
         main = (∃r:set(trit)) (∃x:trit) (r = all(x : digit(x))) . out⟨r⟩ . 0\n",
        1,
        None,
        "out!{a,b,c} ✓",
    );
    println!("parts were handed over in {with_parts} executions, to a waiting owner in {given}");
    assert!(given > 0, "no job handed a part to its waiting owner");
}

/// F1 and F2 with turns of one transition: a task that yields goes through the run queue
/// and is run again, by either worker.
#[test]
fn turns_of_one_transition_lose_no_task() {
    explore(
        "Ext: out : ch(int)\n\
         main = (νφ:int) ( wait φ(x) . out⟨x⟩ . 0 | (φ! := 1) . 0 )\n",
        1,
        None,
        "out!1 ✓",
    );
}

/// Or-parallel `once`: the task's own branch fails after a step, and the parts to its right
/// answer `b` and `c`. In every interleaving the answer is `b`, taken only once everything
/// to its left is exhausted, and its binding reaches the task.
#[test]
fn a_parallel_once_takes_the_first_answer() {
    let [with_parts, ..] = explore(
        "data trit = a | b | c\n\
         Ext: out : ch(trit)\n\
         pred is : +trit × −trit\n\
         is(y, x) :- x = y . 0\n\
         pred digit : −trit\n\
         digit(x) :- is(a, x) . x = b . 0\n\
         digit(x) :- is(b, x) . 0\n\
         digit(x) :- is(c, x) . 0\n\
         main = (∃x:trit) once digit(x) . out⟨x⟩ . 0\n",
        1,
        None,
        "out!b ✓",
    );
    println!("parts were handed over in {with_parts} executions");
    assert!(with_parts > 0, "no execution handed a part over");
}

/// The hold of a run with a budget (`Config::budget`) loses no wake-up: with a budget of
/// two transitions the run pauses again and again, at every point of the wake protocol of
/// a channel, and still shows exactly the events of the run without one.
///
/// At one preemption: 37,451 executions in about 4 s. At two (`LOOM_MAX_PREEMPTIONS=2`):
/// 3,930,083 executions in about 6 minutes, passed on 2026-12-11; at three it did not end
/// within 20 minutes.
#[test]
fn a_paused_run_loses_no_wake_up() {
    explore_within(
        "Ext: out : ch(int)\n\
         main = (νc:int, 1) ( c⟨1⟩ . c⟨2⟩ . 0 | c(x) . c(y) . out⟨y⟩ . 0 )\n",
        256,
        Some(2),
        None,
        WORKERS,
        1,
        None,
        "out!2 ✓",
    );
}

/// Closing (v0.13, R-WAKE and R-RECV-END): the receiver on `c⁻` either finds the channel
/// closed or waits and is woken when the sender's drop of `c⁺` is booked
/// (`crate::holders`); it never waits for ever.
#[test]
fn a_closing_never_misses_a_waiting_receiver() {
    explore(
        "Ext: out : ch(int)\n\
         main = (νc:int, 1) ( c⁻(x) . c⁻(y) . out⟨y⟩ . 0 | c⁺⟨1⟩ . 0 )\n",
        256,
        None,
        "err(closed) ✓",
    );
}

/// Abandonment (v0.13, R-WAKE and R-SEND-GONE): the blocked sender on `c⁺` is woken when
/// the receiver's drop of `c⁻` is booked, which happens in the critical section of its
/// receive, so a later send never finds room on an abandoned channel.
#[test]
fn an_abandonment_never_misses_a_blocked_sender() {
    explore(
        "Ext: out : ch(int)\n\
         main = (νc:int, 1) ( c⁻(x) . 0 | c⁺⟨1⟩ . c⁺⟨2⟩ . c⁺⟨3⟩ . out⟨0⟩ . 0 )\n",
        256,
        None,
        "err(closed) ✓",
    );
}

/// Collection between turns (W5, `crate::collect`): with one wanted at every chance, the
/// two workers stop at their safe points and one of them frees what nothing reaches. The
/// second allocation comes after a tail call, which leaves the first future unreachable
/// (in a spawned task: what the initial task allocates before it splits stays inspectable):
/// in some executions it is freed while the second one, its waiter and its binder are
/// kept, and no wake is lost while the workers wait for the collection.
#[test]
fn a_collection_frees_nothing_that_a_task_still_reaches() {
    let freed = explore_collecting(
        "Ext: out : ch(int)\n\
         proc fill : prom(int) × +int\n\
         fill(u, x) :- (u := x) . 0\n\
         proc two : +int\n\
         two(x) :- (νφ:int) spawn fill(φ!, x) . wait φ(y) . one(y) . 0\n\
         proc one : +int\n\
         one(x) :- (νψ:int) spawn fill(ψ!, x) . wait ψ(y) . out⟨y⟩ . 0\n\
         main = spawn two(1) . 0\n",
        1,
        None,
        "out!1 ✓",
    );
    println!("a collection freed a future in {freed} executions");
    assert!(freed > 0, "no collection freed anything");
}

/// Collection with a message in flight: a channel left unreachable by a tail call is
/// freed, while the second channel, the value queued in it and its receiver survive.
#[test]
fn a_collection_keeps_a_channel_with_messages_and_its_waiters() {
    let freed = explore_collecting(
        "Ext: out : ch(int)\n\
         proc put : +ch(int) × +int\n\
         put(c, x) :- c⟨x⟩ . 0\n\
         proc two : +int\n\
         two(x) :- (νc:int, 1) spawn put(c, x) . c(y) . one(y) . 0\n\
         proc one : +int\n\
         one(x) :- (νd:int, 1) spawn put(d, x) . d(y) . out⟨y⟩ . 0\n\
         main = two(1) . 0\n",
        1,
        None,
        "out!1 ✓",
    );
    println!("a collection freed a channel in {freed} executions");
    assert!(freed > 0, "no collection freed anything");
}

/// A collection wanted while a search is split, on three workers: the owner of an `all`
/// runs its search while another worker runs a part of it and a third task allocates a
/// channel and ends (so that no task waits on the run queue, and the owner may wait for its
/// part). Nothing is lost and nothing hangs. A part that waited for the collection before
/// counting its change could, by the argument at `orpar::help`, leave its owner waiting for
/// ever; with that fault injected, this model at its bound of 2 and 12,174,334 executions at
/// a bound of 3 (2026-12-18) did not reach such a schedule, so it does not guard that line.
#[test]
fn a_collection_wanted_during_a_split_search_does_not_stop_it() {
    let [with_parts, ..] = explore_within(
        "data trit = a | b | c\n\
         Ext: out : ch(set(trit))\n\
         pred is : +trit × −trit\n\
         is(y, x) :- x = y . 0\n\
         pred digit : −trit\n\
         digit(x) :- is(a, x) . 0\n\
         digit(x) :- is(b, x) . 0\n\
         digit(x) :- is(c, x) . 0\n\
         proc churn : +int\n\
         churn(x) :- (νk:int, 1) 0\n\
         main = ( (∃r:set(trit)) (∃x:trit) (r = all(x : digit(x))) . out⟨r⟩ . 0 | spawn churn(1) . 0 )\n",
        1,
        None,
        Some(1),
        3,
        2,
        None,
        "out!{a,b,c} ✓",
    );
    println!("parts were handed over in {with_parts} executions");
    assert!(with_parts > 0, "no search was split");
}

/// Closing without a send (v0.13): the receiver waits on a channel to which nothing was ever
/// sent, and the only holder of its send end drops it without sending, once its future is
/// bound. The receive notes the channel as busy before it checks for the end of the stream
/// (`Shared::note_busy`), so the settling after the drop either finds the receiver waiting
/// or comes before the check, which then sees the channel closed.
#[test]
fn a_drop_without_a_send_wakes_a_waiting_receiver() {
    explore(
        "Ext: out : ch(int)\n\
         proc hold : +snd(int) × +fut(int)\n\
         hold(o, f) :- wait f(y) . if ord::eq(y, 0) then 0 else o⟨y⟩ . 0\n\
         main = (νc:int, 1) (νφ:int) spawn hold(c⁺, φ) . ( (φ! := 0) . 0 | on c⁻(x) then out⟨x⟩ . 0 else out⟨0⟩ . 0 )\n",
        1,
        None,
        "out!0 ✓",
    );
}

/// As [`a_drop_without_a_send_wakes_a_waiting_receiver`], for a plain receive, which fails
/// with `closed` at the end of the stream.
#[test]
fn a_drop_without_a_send_ends_a_waiting_receive() {
    explore(
        "Ext: out : ch(int)\n\
         proc hold : +snd(int) × +fut(int)\n\
         hold(o, f) :- wait f(y) . if ord::eq(y, 0) then 0 else o⟨y⟩ . 0\n\
         main = (νc:int, 1) (νφ:int) spawn hold(c⁺, φ) . ( (φ! := 0) . 0 | c⁻(x) . out⟨x⟩ . 0 )\n",
        1,
        None,
        "err(closed) ✓",
    );
}

/// A task gives up a name in the step that hands it to a new task (R-SPAWN, R-PAR, R-GROUP),
/// however long it is delayed after that: once the new task has received and gone, nobody holds
/// `c⁻`, and the second send must fail, although it finds room (R-SEND-GONE, v0.13.2 *plainly
/// abandoned*). Found by the generated programs of v0.13 (0.3.42).
#[test]
fn a_spawner_holds_nothing_that_it_has_handed_over() {
    explore(
        "Ext: out : ch(int)\n\
         proc one : +rcv(int)\n\
         one(i) :- i(x) . 0\n\
         proc two : +snd(int)\n\
         two(o) :- o⟨1⟩ . o⟨2⟩ . out⟨0⟩ . 0\n\
         main = (νc:int, 1) spawn two(c⁺) . spawn one(c⁻) . 0\n",
        256,
        None,
        "err(closed) ✓",
    );
}

/// The same for a call that starts a group, and for `|`.
#[test]
fn a_maker_of_a_group_holds_nothing_that_it_has_handed_over() {
    explore(
        "Ext: out : ch(int)\n\
         proc one : +rcv(int)\n\
         one(i) :- i(x) . 0\n\
         proc two : +snd(int)\n\
         two(o) :- o⟨1⟩ . o⟨2⟩ . out⟨0⟩ . 0\n\
         main = (νc:int, 1) (νw:std::outcome) spawn two(c⁺) . group w! one(c⁻) . 0\n",
        256,
        None,
        "err(closed) ✓",
    );
}

#[test]
fn a_component_holds_nothing_that_only_the_other_uses() {
    explore(
        "Ext: out : ch(int)\n\
         main = (νc:int, 1) ( 0 | ( c⁻(x) . 0 | c⁺⟨1⟩ . c⁺⟨2⟩ . out⟨0⟩ . 0 ) )\n",
        256,
        None,
        "err(closed) ✓",
    );
}

/// R-ERROR is one step: who is woken by a future that the failing task poisons finds the names
/// of that task gone. Here the waiter's failure closes `d`, which lets the third task send on
/// `c`, whose receive end only the first task held.
#[test]
fn a_failure_gives_up_its_names_before_it_wakes_anyone() {
    explore(
        "Ext: out : ch(int)\n\
         proc fails : +rcv(int) × prom(int)\n\
         fails(i, u) :- (1 = 2) . i(x) . (u := x) . 0\n\
         proc waits : +fut(int) × +snd(int)\n\
         waits(f, o) :- wait f(x) . o⟨x⟩ . 0\n\
         proc sends : +fut(std::outcome) × +snd(int)\n\
         sends(w, o) :- wait w(r) . o⟨1⟩ . out⟨0⟩ . 0\n\
         main = (νc:int, 1) (νd:int, 1) (νφ:int) (νw:std::outcome) \
                spawn sends(w, c⁺) . group w! waits(φ, d⁺) . fails(c⁻, φ!) . 0\n",
        256,
        None,
        "err(fail) caught(poisoned(fail)) err(closed) ✓",
    );
}

/// Two holders of a send end fail, with different errors: the channel's mark, which its reader
/// finds at the end of the stream, is that of the failure shown first.
#[test]
fn the_mark_of_a_channel_is_that_of_the_first_failure_shown() {
    explore(
        "Ext: out : ch(int)\n\
         proc fails : +snd(int)\n\
         fails(o) :- (1 = 2) . o⟨1⟩ . 0\n\
         proc gone : +snd(int) × +snd(int)\n\
         gone(o, d) :- d⟨1⟩ . o⟨1⟩ . 0\n\
         main = (νc:int, 1) (νd:int, 1) spawn fails(c⁺) . spawn gone(c⁺, d⁺) . c⁻(x) . out⟨x⟩ . 0\n",
        256,
        None,
        "err(fail) err(closed) err(poisoned(fail)) ✓ | err(closed) err(fail) err(poisoned(closed)) ✓",
    );
}

/// The failure of a member shows before what the removal of another member causes: the future
/// that the removed one owned is poisoned after `caught(fail)`.
#[test]
fn a_failure_in_a_group_shows_before_the_removals_it_causes() {
    explore(
        "Ext: out : ch(int)\n\
         proc owner : prom(int) × +fut(int)\n\
         owner(u, g) :- wait g(x) . (u := x) . 0\n\
         proc crew : prom(int) × +fut(int)\n\
         crew(u, g) :- spawn owner(u, g) . (1 = 2) . 0\n\
         proc hold : +fut(int) × prom(int)\n\
         hold(f, v) :- wait f(x) . (v := x) . 0\n\
         main = (νφ:int) (νγ:int) (νw:std::outcome) spawn hold(φ, γ!) . group w! crew(φ!, γ) . 0\n",
        256,
        None,
        "caught(fail) err(poisoned(aborted)) ✓",
    );
}

/// §5, *Groups*: an output of a member comes before the failure of its group or not at all. To
/// check the mark and to take the effect are one step (the lock of the group is held over both):
/// with the check alone, `caught(fail) out!1` is found here.
#[test]
fn no_output_of_a_member_follows_the_failure_of_its_group() {
    explore(
        "Ext: out : ch(int)\n\
         proc says : +int\n\
         says(x) :- out⟨x⟩ . 0\n\
         proc crew : +int\n\
         crew(x) :- spawn says(x) . (1 = 2) . 0\n\
         main = (νw:std::outcome) group w! crew(1) . 0\n",
        256,
        None,
        "caught(fail) ✓ | out!1 caught(fail) ✓",
    );
}

/// F4 with R-KILL: a receive frees a slot and wakes the first blocked sender, a member of a group
/// that fails before that sender has run. The wake then goes to the second one, which is in no
/// group. Without that, the run ends in `δ` with a free slot beside a blocked sender. Both senders
/// can be blocked when the maker receives, and the group fails only after that receive (`γ`).
#[test]
fn a_wake_is_not_lost_with_a_sender_that_is_removed() {
    explore_within(
        "proc feed : +snd(int)\n\
         feed(o) :- o⟨1⟩ . 0\n\
         proc crew : +snd(int) × +fut(int)\n\
         crew(o, g) :- spawn feed(o) . wait g(x) . (1 = 2) . 0\n\
         proc tell : +snd(int) × prom(int)\n\
         tell(o, u) :- (u := 1) . o⟨1⟩ . 0\n\
         proc drain : +rcv(int)\n\
         drain(i) :- on i(x) then drain(i) . 0 else 0\n\
         main = (νc:int, 1) (νγ:int) (νδ:int) (νw:std::outcome) c⁺⟨0⟩ . group w! crew(c⁺, γ) .\n\
                spawn tell(c⁺, δ!) . wait δ(y) . c⁻(x) . (γ! := x) . drain(c⁻) . 0\n",
        256,
        None,
        None,
        WORKERS,
        2,
        None,
        "caught(fail) ✓ | caught(fail) err(poisoned(aborted)) ✓",
    );
}

/// The same for a message: it wakes the first receiver, a member of a group that fails before that
/// receiver has run, and the second one must get it. The maker holds a send end until the other
/// receiver has answered, so the end of the stream wakes nobody.
#[test]
fn a_wake_is_not_lost_with_a_receiver_that_is_removed() {
    explore_within(
        "proc get : +rcv(int)\n\
         get(i) :- i(x) . 0\n\
         proc crew : +rcv(int) × +fut(int)\n\
         crew(i, g) :- spawn get(i) . wait g(x) . (1 = 2) . 0\n\
         proc answer : +rcv(int) × prom(int) × prom(int)\n\
         answer(i, u, v) :- (v := 1) . i(x) . (u := x) . 0\n\
         proc keep : +snd(int)\n\
         keep(o) :- 0\n\
         main = (νc:int, 1) (νγ:int) (νδ:int) (νφ:int) (νw:std::outcome) group w! crew(c⁻, γ) .\n\
                spawn answer(c⁻, φ!, δ!) . wait δ(z) . c⁺⟨1⟩ . (γ! := 1) . c⁺⟨2⟩ .\n\
                wait φ(y) . keep(c⁺) . 0\n",
        256,
        None,
        None,
        WORKERS,
        2,
        None,
        "caught(fail) ✓ | caught(fail) err(closed) ✓",
    );
}

/// No input goes to a doomed task (§3.3): the host offers one as soon as it sees `caught(fail)`,
/// while the reader in the failed group may still stand at its receive, and the reader outside takes
/// it.
#[test]
fn no_input_goes_to_a_task_that_is_removed() {
    explore_with(
        "Ext: inp : ch(int), out : ch(int)\n\
         proc rd : +int\n\
         rd(n) :- inp(x) . out⟨x⟩ . 0\n\
         proc crew : +int\n\
         crew(n) :- spawn rd(n) . (1 = 2) . 0\n\
         main = (νw:std::outcome) group w! crew(1) . spawn rd(2) . 0\n",
        256,
        None,
        None,
        WORKERS,
        3,
        Some(("inp", 7)),
        true,
        "caught(fail) out!7 ✓ | caught(fail) quiescent out!7 ✓",
    );
}
