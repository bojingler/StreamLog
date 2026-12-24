//! A run with a budget of transitions (`Config::budget`): it pauses when the budget is
//! spent (`Event::Paused`), with every task held at a safe point, and goes on when
//! `Machine::resume` grants more. A pause is no outcome: it never stands for quiescence or
//! a deadlock, and the run that goes on shows what it would have shown without one.

use std::sync::Arc;
use std::time::Duration;
use streamlog_core::{Label, Outcome};
use streamlog_pim::{Config, Event, Machine};

const WATCH: Duration = Duration::from_secs(60);

fn code(src: &str) -> Arc<streamlog_pim::code::Code> {
    let mut prog = streamlog_syntax::load_kl1(src).unwrap_or_else(|d| panic!("{d:?}"));
    streamlog_check::elaborate(&mut prog).unwrap_or_else(|e| panic!("{e:?}"));
    streamlog_pim::load(&prog).unwrap()
}

/// What a run shows: its labels and its outcome, with the number of pauses, granting
/// `step` transitions at each.
fn run(src: &str, workers: usize, budget: Option<u64>, step: u64) -> (Vec<String>, Outcome, usize) {
    let config = Config { workers, budget, batch: None, ..Config::default() };
    let machine = Machine::start(code(src), config);
    let (mut labels, mut pauses) = (Vec::new(), 0);
    loop {
        match machine.next_event(WATCH).expect("an event within a minute") {
            Event::Label(label) => labels.push(label.to_string()),
            Event::Paused => {
                pauses += 1;
                assert_eq!(machine.budget_left(), Some(0), "a pause spends the whole budget");
                machine.resume(step);
            }
            Event::Halt(outcome) => return (labels, outcome, pauses),
            other => panic!("{other:?}"),
        }
    }
}

const COUNT: &str = "
    :- ext out : ch(int).
    :- proc count(+int).
    count(N) :- if N > 0 then out ! N, count(N - 1) else true.
    main :- count(40).
";

/// The labels of `count(40)`, in order.
fn counted() -> Vec<String> {
    (1..=40).rev().map(|n| format!("out!{n}")).collect()
}

#[test]
fn a_run_pauses_when_its_budget_is_spent_and_goes_on_when_it_gets_more() {
    let (labels, outcome, pauses) = run(COUNT, 1, Some(50), 50);
    assert_eq!((labels, outcome), (counted(), Outcome::Completed));
    assert!(pauses >= 3, "{pauses} pauses");
    // A budget the run does not spend changes nothing.
    assert_eq!(run(COUNT, 1, Some(1_000_000), 1), (counted(), Outcome::Completed, 0));
    // On several workers too.
    for workers in [2, 4] {
        let (labels, outcome, pauses) = run(COUNT, workers, Some(7), 7);
        assert_eq!((labels, outcome), (counted(), Outcome::Completed), "{workers} workers");
        assert!(pauses > 10, "{workers} workers: {pauses} pauses");
    }
}

#[test]
fn on_one_worker_a_run_pauses_at_the_same_point_every_time() {
    let at_first_pause = |budget| {
        let machine = Machine::start(
            code(COUNT),
            Config { workers: 1, budget: Some(budget), batch: None, ..Config::default() },
        );
        let mut labels = Vec::new();
        loop {
            match machine.next_event(WATCH).expect("an event") {
                Event::Label(label) => labels.push(label.to_string()),
                Event::Paused => return labels,
                other => panic!("{other:?}"),
            }
        }
    };
    for budget in [1, 13, 37, 100] {
        let first = at_first_pause(budget);
        for _ in 0..5 {
            assert_eq!(at_first_pause(budget), first, "budget {budget}");
        }
    }
    // More budget, more of the run.
    assert!(at_first_pause(13).len() < at_first_pause(100).len());
}

#[test]
fn a_pause_is_neither_quiescence_nor_a_deadlock() {
    // A deadlock: the outcome comes only after the pauses, and it is δ.
    let deadlock = "
        :- ext out : ch(int).
        main :- new C : ch(int, 1), out ! 1, C ? X, out ! X.
    ";
    let (labels, outcome, pauses) = run(deadlock, 2, Some(1), 1);
    assert_eq!(
        (labels.as_slice(), outcome),
        (
            [Label::Out("out".into(), streamlog_core::Term::int(1)).to_string()].as_slice(),
            Outcome::Deadlocked
        )
    );
    assert!(pauses >= 1);
    // A run that waits for its input pauses first, then becomes quiescent.
    let waits = "
        :- ext inp : ch(int).
        :- ext out : ch(int).
        main :- out ! 0, inp ? X, out ! X.
    ";
    let machine =
        Machine::start(code(waits), Config { workers: 2, budget: Some(1), batch: None, ..Config::default() });
    let mut seen = Vec::new();
    loop {
        match machine.next_event(WATCH).expect("an event") {
            Event::Paused => {
                seen.push("paused".to_string());
                machine.resume(1);
            }
            Event::Quiescent => {
                seen.push("quiescent".to_string());
                break;
            }
            Event::Label(label) => seen.push(label.to_string()),
            other => panic!("{other:?}"),
        }
    }
    assert_eq!(seen.last().map(String::as_str), Some("quiescent"));
    assert!(seen.contains(&"out!0".to_string()) && seen.contains(&"paused".to_string()), "{seen:?}");
}

#[test]
fn a_held_run_pauses_at_once_and_goes_on_with_its_budget() {
    let src = "
        :- ext out : ch(int).
        :- proc count(+int).
        count(N) :- if N > 0 then out ! N, count(N - 1) else true.
        main :- count(100000).
    ";
    let machine = Machine::start(
        code(src),
        Config { workers: 2, budget: Some(u64::MAX / 2), batch: None, ..Config::default() },
    );
    machine.hold();
    let mut labels = 0usize;
    let paused = loop {
        match machine.next_event(WATCH).expect("an event") {
            Event::Label(_) => labels += 1,
            Event::Paused => break true,
            other => panic!("{other:?}"),
        }
    };
    assert!(paused && labels < 100_000, "{labels} labels before the hold took");
    assert!(machine.budget_left().unwrap() > 0, "a hold keeps what is left of the budget");
    machine.resume(0);
    loop {
        match machine.next_event(WATCH).expect("an event") {
            Event::Label(_) => labels += 1,
            Event::Halt(outcome) => {
                assert_eq!(outcome, Outcome::Completed);
                break;
            }
            other => panic!("{other:?}"),
        }
    }
    assert_eq!(labels, 100_000);
}

#[test]
fn a_budget_of_exactly_the_transitions_of_a_run_completes_it() {
    // The transitions of the whole run, as a budget that is never spent counts them.
    let machine = Machine::start(
        code(COUNT),
        Config { workers: 1, budget: Some(1 << 40), batch: None, ..Config::default() },
    );
    loop {
        match machine.next_event(WATCH).expect("an event") {
            Event::Halt(_) => break,
            Event::Label(_) => {}
            other => panic!("{other:?}"),
        }
    }
    let total = (1u64 << 40) - machine.budget_left().unwrap();
    assert!(total > 40, "{total} transitions");
    // Exactly that many: no pause. One fewer: one pause, and one more transition ends it.
    for workers in [1, 4] {
        assert_eq!(
            run(COUNT, workers, Some(total), 1),
            (counted(), Outcome::Completed, 0),
            "{workers} workers"
        );
        assert_eq!(
            run(COUNT, workers, Some(total - 1), 1),
            (counted(), Outcome::Completed, 1),
            "{workers} workers"
        );
    }
}

#[test]
fn nothing_moves_while_a_run_is_paused() {
    // Several tasks on four workers: after the pause no worker is still in a turn.
    let src = "
        :- ext out : ch(int).
        :- proc count(+int).
        count(N) :- if N > 0 then out ! N, count(N - 1) else true.
        main :- count(30) | count(30) | count(30) | count(30).
    ";
    let machine =
        Machine::start(code(src), Config { workers: 4, budget: Some(9), batch: None, ..Config::default() });
    let mut pauses = 0;
    loop {
        match machine.next_event(WATCH).expect("an event") {
            Event::Label(_) => {}
            Event::Paused => {
                pauses += 1;
                assert_eq!(machine.next_event(Duration::from_millis(20)), None, "an event while paused");
                assert_eq!(machine.budget_left(), Some(0));
                machine.resume(9);
            }
            Event::Halt(outcome) => {
                assert_eq!(outcome, Outcome::Completed);
                break;
            }
            other => panic!("{other:?}"),
        }
    }
    assert!(pauses > 5, "{pauses}");
}

#[test]
fn a_run_that_waits_with_its_budget_spent_pauses_when_an_input_comes() {
    // Whatever the budget is, it may be spent just when the last task waits: no pause then, since
    // nothing is left to do. The input makes the task runnable, and the run has to say so.
    let src = "
        :- ext in : ch(int).
        :- ext out : ch(int).
        :- proc echo(+int).
        echo(N) :- if N > 0 then in ? X, out ! X, echo(N - 1) else true.
        main :- echo(5).
    ";
    for workers in [1, 2, 4] {
        for budget in 1..40 {
            let config = Config { workers, budget: Some(budget), batch: None, ..Config::default() };
            let machine = Machine::start(code(src), config);
            let (mut labels, mut inputs) = (Vec::new(), 0);
            loop {
                let event = machine.next_event(WATCH);
                match event.unwrap_or_else(|| panic!("no event: {workers} workers, budget {budget}")) {
                    Event::Label(label) => labels.push(label.to_string()),
                    Event::Paused => machine.resume(budget),
                    Event::Quiescent => {
                        inputs += 1;
                        let receiving = machine.receiving();
                        machine.offer(&receiving[0], &streamlog_core::Term::int(inputs)).unwrap();
                    }
                    Event::Halt(outcome) => {
                        assert_eq!(outcome, Outcome::Completed);
                        break;
                    }
                    other => panic!("{other:?}"),
                }
            }
            let shown: Vec<_> = (1..=5).map(|n| format!("out!{n}")).collect();
            assert_eq!(labels, shown, "{workers} workers, budget {budget}");
        }
    }
}
