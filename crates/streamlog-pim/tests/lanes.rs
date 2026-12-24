//! The run queues of the workers (`streamlog_pim::lanes`): a task that one worker has made
//! runnable is taken by another when its own worker is held up. That a run is right does not
//! depend on it, so no other test would notice.

use std::time::{Duration, Instant};
use streamlog_core::{Label, Term};
use streamlog_pim::{Config, Event, Machine};

fn start(src: &str, config: Config) -> Machine {
    let prog = streamlog_syntax::load_formal(src).unwrap_or_else(|ds| panic!("{ds:?}"));
    Machine::start(streamlog_pim::load(&prog).unwrap(), config)
}

/// The main task makes one task runnable, which its worker keeps for itself, and then takes a
/// step of a twentieth of a second or more: the closure of a chain, in one transition. The
/// other worker is called before that step, so the word of the spawned task comes first. Three
/// times, since the worker that was called must be ready for the next call.
#[test]
fn a_task_does_not_wait_for_a_long_step_of_its_worker() {
    // Three sets, so that no answer is kept from the time before.
    let step = |n: i32| {
        let chain: Vec<String> = (0..250 + n).map(|i| format!("pair({i}, {})", i + 1)).collect();
        let query = format!("(s{n} = tabled all(y : far({{{}}}, y)))", chain.join(", "));
        format!("spawn say({n}) . {query} . out⟨{}⟩ . ", 10 * n)
    };
    let src = format!(
        "Ext: out : ch(int)
pred path : +set(pair(int, int)) × −int × −int
path(e, x, y) :- member(pair(x, y), e) . 0
path(e, x, y) :- (∃z:int) path(e, x, z) . member(pair(z, y), e) . 0
pred far : +set(pair(int, int)) × −int
far(e, y) :- (∃x:int) path(e, x, y) . 0
proc say : +int
say(n) :- out⟨n⟩ . 0
main = (∃s1:set(int)) (∃s2:set(int)) (∃s3:set(int)) (∃y:int) {}{}{}0
",
        step(1),
        step(2),
        step(3)
    );
    let machine = start(&src, Config { workers: 2, batch: None, ..Config::default() });
    let mut seen = Vec::new();
    let mut last = Instant::now();
    loop {
        match machine.next_event(Duration::from_secs(120)) {
            Some(Event::Label(Label::Out(_, v))) => {
                seen.push((v, last.elapsed()));
                last = Instant::now();
            }
            Some(Event::Halt(_)) => break,
            other => panic!("unexpected: {other:?}"),
        }
    }
    let values: Vec<Term> = seen.iter().map(|(v, _)| v.clone()).collect();
    assert_eq!(values, [1, 10, 2, 20, 3, 30].map(Term::int));
    for (v, took) in seen.iter().skip(1).step_by(2) {
        assert!(*took > Duration::from_millis(5), "the step before {v} took only {took:?}: it shows little");
    }
}

/// The main task makes one task runnable and then waits, in its worker, for the host to read its
/// outputs. The other worker takes the task meanwhile, and its output is in the queue too.
#[test]
fn a_task_does_not_wait_for_a_worker_that_waits_for_the_host() {
    let src = "Ext: out : ch(int)
proc say : +int
say(n) :- out⟨n⟩ . 0
main = spawn say(9) . out⟨1⟩ . out⟨2⟩ . 0
";
    let machine = start(src, Config { workers: 2, max_pending: Some(1), ..Config::default() });
    let until = Instant::now() + Duration::from_secs(20);
    while machine.unread() < 3 {
        assert!(Instant::now() < until, "{} outputs wait for the host", machine.unread());
        std::thread::sleep(Duration::from_millis(2));
    }
    let mut seen = Vec::new();
    loop {
        match machine.next_event(Duration::from_secs(120)) {
            Some(Event::Label(Label::Out(_, v))) => seen.push(v),
            Some(Event::Halt(_)) => break,
            other => panic!("unexpected: {other:?}"),
        }
    }
    seen.sort();
    assert_eq!(seen, [1, 2, 9].map(Term::int));
}

/// A host that allows no unread output at all: the worker waits after every one until the host has
/// taken it, and each wakes the other at once. If the worker did not wake the host, the run would
/// stand still; if the host did not wake the worker, it would look every 20 ms, 40 s in all.
#[test]
fn a_host_that_takes_each_output_before_the_next_loses_no_time() {
    let src = "
        :- ext out : ch(int).
        :- proc say(+int).
        say(N) :- if N > 0 then out ! N, say(N - 1) else true.
        main :- say(2000).
    ";
    let prog = streamlog_syntax::load_kl1(src).unwrap_or_else(|ds| panic!("{ds:?}"));
    let config = Config { workers: 1, max_pending: Some(0), ..Config::default() };
    let machine = Machine::start(streamlog_pim::load(&prog).unwrap(), config);
    let started = Instant::now();
    let mut count = 0;
    loop {
        match machine.next_event(Duration::from_secs(20)) {
            Some(Event::Label(Label::Out(..))) => count += 1,
            Some(Event::Halt(_)) => break,
            other => panic!("after {count} outputs: {other:?}"),
        }
    }
    assert_eq!(count, 2000);
    assert!(started.elapsed() < Duration::from_secs(20), "{:?}", started.elapsed());
}
