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
    explore_within(src, quantum, None, 3, input, expected)
}

/// As [`explore`], for a run with a budget of transitions (`Config::budget`): the host
/// grants as many again at every pause, and the pauses are not among the events compared.
fn explore_within(
    src: &str,
    quantum: u32,
    budget: Option<u64>,
    preemptions: usize,
    input: Option<(&str, i64)>,
    expected: &'static str,
) -> [usize; 3] {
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
    let with_parts: std::sync::Arc<[std::sync::atomic::AtomicUsize; 3]> = Default::default();
    let (counter, parts) = (executions.clone(), with_parts.clone());
    builder.check(move || {
        counter.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let config = Config {
            workers: WORKERS as usize,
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
        };
        // A plain `Arc`: the reference count is not part of the protocol under test.
        let rt: std::sync::Arc<Shared> = Shared::new(code.clone(), config);
        let root = initial_task(&rt);
        assert!(rt.born());
        rt.dispatch(root);
        let workers: Vec<_> = (0..WORKERS)
            .map(|i| {
                let rt = rt.clone();
                loom::thread::spawn(move || worker(&rt, i))
            })
            .collect();

        // The host: it takes every event, and answers quiescence with the input.
        let mut seen: Vec<String> = Vec::new();
        loop {
            match rt.wait_event() {
                Event::Label(label) => seen.push(label.to_string()),
                Event::Quiescent => {
                    seen.push("quiescent".into());
                    let (c, v) = input.as_ref().expect("the program waits for an input");
                    rt.offer(c, v).expect("a task is receiving");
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
        assert_eq!(seen.join(" "), expected);
        assert_eq!(rt.next_event(Duration::ZERO), None, "an event after the outcome");
        let counts = [&rt.splits, &rt.answered[0], &rt.answered[1]];
        for (count, executions) in counts.iter().zip(parts.iter()) {
            if count.load(std::sync::atomic::Ordering::Relaxed) > 0 {
                executions.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            }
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
/// for a job under the other worker without missing its end.
#[test]
fn an_all_split_between_two_workers_loses_no_answer() {
    let [with_parts, _, whole] = explore(
        "data bit = a | b\n\
         Ext: out : ch(set(bit))\n\
         pred digit : −bit\n\
         digit(x) :- x = a . 0\n\
         digit(x) :- x = b . 0\n\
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
         pred digit : −trit\n\
         digit(x) :- x = a . 0\n\
         digit(x) :- x = b . 0\n\
         digit(x) :- x = c . 0\n\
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
         pred digit : −trit\n\
         digit(x) :- x = a . x = b . 0\n\
         digit(x) :- x = b . 0\n\
         digit(x) :- x = c . 0\n\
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
