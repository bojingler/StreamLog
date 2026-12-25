//! A run as its host sees it: events in their order, inputs taken and refused, the ways to end, and several
//! threads at one run.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};
use streamlog_host::{Error, Event, Options, Outcome, Program, Run, Stop, Syntax, Value};

const SOON: Duration = Duration::from_secs(20);

fn program(text: &str) -> Program {
    Program::from_text(text, Syntax::Kl1).unwrap_or_else(|e| panic!("{e}"))
}

fn start(text: &str, options: Options) -> Run {
    program(text).start(options).unwrap_or_else(|e| panic!("{e}"))
}

/// Adds up what comes on `line`.
const SUM: &str = ":- ext line : ch(int), sum : ch(int).
    :- proc add(+int).
    add(S) :- line ? N, sum ! S + N, add(S + N).
    main :- add(0).";

fn shown(event: &Event) -> String {
    match event {
        Event::Output(c, v) => format!("{c}!{v}"),
        Event::Input(c, v) => format!("{c}?{v}"),
        Event::Error(e) => format!("err({e})"),
        Event::Caught(e) => format!("caught({e})"),
        other => format!("{other:?}"),
    }
}

#[test]
fn an_input_is_taken_only_if_it_can_be() {
    let run = start(SUM, Options::new());
    assert_eq!(run.next(SOON), Some(Event::Waiting));
    assert_eq!(run.receiving().iter().map(|c| c.as_str()).collect::<Vec<_>>(), ["line"]);
    assert_eq!(run.offer("lines", 1), Err(Error::NoChannel("lines".into())));
    assert_eq!(run.offer("sum", 1), Err(Error::NotReceiving("sum".into())));
    let wrong = run.offer("line", "one").unwrap_err();
    assert_eq!(wrong.to_string(), "`line` carries int, and `\"one\"` is not of that type");
    assert!(matches!(wrong, Error::WrongValue(_)));
    // Nothing has changed, and the right one is taken.
    assert_eq!(run.next(Duration::ZERO), None);
    assert!(!run.is_over());
    run.offer("line", 4).unwrap();
    assert_eq!(run.next(SOON).map(|e| shown(&e)).as_deref(), Some("sum!4"));
}

/// Whoever offers without waiting for `Waiting` never reads one that is out of date.
#[test]
fn waiting_is_told_when_it_is_true() {
    let run = start(SUM, Options::new());
    let (mut next, mut read) = (0, 0);
    while read < 2000 {
        if next < 2000 && run.offer("line", 1).is_ok() {
            next += 1;
        }
        match run.next(Duration::ZERO) {
            Some(Event::Waiting) => {
                assert_eq!(read, next, "an output was still to be read");
                assert_eq!(run.receiving().len(), 1);
            }
            Some(Event::Output(_, sum)) => {
                read += 1;
                assert_eq!(i64::try_from(&sum), Ok(read));
            }
            None => {}
            other => panic!("{other:?}"),
        }
    }
    assert_eq!(run.next(SOON), Some(Event::Waiting));
}

#[test]
fn with_trace_every_event_is_in_its_place() {
    let run = start(SUM, Options::new().trace(true));
    let mut seen = Vec::new();
    let mut inputs = [5, 6].into_iter();
    for event in run.events() {
        if event == Event::Waiting {
            match inputs.next() {
                Some(n) => run.offer("line", n).unwrap(),
                None => run.stop(),
            }
        } else {
            seen.push(shown(&event));
        }
    }
    assert_eq!(seen, ["line?5", "sum!5", "line?6", "sum!11", "Stopped(Asked)"]);
}

#[test]
fn errors_and_outcomes_are_events() {
    let text = ":- ext out : ch(std::outcome).
        :- proc fails(+int).
        fails(N) :- N = 2.
        main :- new W : fut(std::outcome), group W! fails(1), wait(W, X), out ! X, fails(1).";
    let run = start(text, Options::new());
    let seen: Vec<String> = run.events().map(|e| shown(&e)).collect();
    assert_eq!(
        seen,
        ["caught(std::fail)", "out!std::failed(std::fail)", "err(std::fail)", "Halted(Completed)"]
    );
    assert!(run.is_over());
    assert_eq!(run.report(), "completed: no task remains\n");
    // Nothing comes any more, and nobody waits for it.
    let began = Instant::now();
    assert_eq!(run.next(SOON), None);
    assert!(began.elapsed() < Duration::from_secs(5));
    assert_eq!(run.events().count(), 0);
}

#[test]
fn a_deadlock_is_an_outcome_with_a_report() {
    let run = start("main :- new C : ch(int, 1), C ? _.", Options::new());
    assert_eq!(run.events().collect::<Vec<_>>(), [Event::Halted(Outcome::Deadlocked)]);
    let report = run.report();
    assert!(report.starts_with("deadlock: 1 task remains, and none can move\n"), "{report}");
    // Stopping what is over changes nothing.
    run.stop();
    assert_eq!(run.report(), report);
    assert_eq!(run.next(Duration::ZERO), None);
}

#[test]
fn what_was_sent_before_a_stop_is_still_read() {
    let text = ":- ext out : ch(int).
        :- proc count(+int).
        count(N) :- out ! N, count(N + 1).
        main :- count(0).";
    let run = start(text, Options::new().max_pending(100));
    std::thread::sleep(Duration::from_millis(50));
    run.stop();
    run.stop();
    assert!(!run.is_over());
    let mut events: Vec<Event> = run.events().collect();
    assert_eq!(events.pop(), Some(Event::Stopped(Stop::Asked)));
    assert!(events.len() >= 100, "{}", events.len());
    for (i, event) in events.iter().enumerate() {
        assert_eq!(shown(event), format!("out!{i}"));
    }
    assert!(run.report().starts_with("the run was ended; "), "{}", run.report());
}

/// Whoever reads while another thread stops the run gets everything that was sent, and the end after it.
#[test]
fn a_reader_loses_nothing_when_another_thread_stops() {
    let text = ":- ext out : ch(int).
        :- proc count(+int).
        count(N) :- out ! N, count(N + 1).
        main :- count(0).";
    let program = program(text);
    for _ in 0..20 {
        let run = program.start(Options::new().max_pending(10)).unwrap();
        std::thread::scope(|s| {
            s.spawn(|| {
                std::thread::sleep(Duration::from_millis(5));
                run.stop();
            });
            let mut next = 0;
            for event in run.events() {
                match event {
                    Event::Output(_, n) => {
                        assert_eq!(i64::try_from(n), Ok(next));
                        next += 1;
                    }
                    other => assert_eq!(other, Event::Stopped(Stop::Asked)),
                }
            }
        });
        assert_eq!(streamlog_host::inside::machine(&run).unread(), 0);
    }
}

#[test]
fn a_limit_stops_the_run() {
    let text = ":- proc many(+int). many(N) :- spawn many(N), many(N). main :- many(0).";
    let run = start(text, Options::new().max_tasks(1000));
    let events: Vec<Event> = run.events().collect();
    assert!(matches!(&events[..], [Event::Stopped(Stop::Limit(_))]), "{events:?}");
    assert!(run.report().starts_with("the run was stopped: "), "{}", run.report());
}

#[test]
fn a_budget_pauses_the_run() {
    let text = ":- ext out : ch(int).
        :- proc count(+int).
        count(N) :- if N = 0 then out ! 0 else count(N - 1).
        main :- count(10000).";
    let run = start(text, Options::new().budget(1000));
    let mut pauses = 0;
    let mut rest = Vec::new();
    for event in run.events() {
        match event {
            Event::Paused => {
                pauses += 1;
                assert!(run.report().starts_with("1 task, "), "{}", run.report());
                run.resume(1000);
            }
            other => rest.push(shown(&other)),
        }
    }
    assert!(pauses > 5, "{pauses}");
    assert_eq!(rest, ["out!0", "Halted(Completed)"]);
}

/// A host with a loop of its own: it waits on a condition of its own and reads only when it was called.
#[test]
fn a_host_that_is_called_misses_nothing() {
    for round in 0..50 {
        let called = Arc::new((Mutex::new(false), Condvar::new()));
        let calls = Arc::new(AtomicUsize::new(0));
        let (tell, count) = (called.clone(), calls.clone());
        let options = Options::new().max_pending(round % 3).on_event(move || {
            count.fetch_add(1, Ordering::SeqCst);
            *tell.0.lock().unwrap() = true;
            tell.1.notify_one();
        });
        let run = start(SUM, options);
        let (mut given, mut sum) = (0, 0);
        while !run.is_over() {
            let mut there = called.0.lock().unwrap();
            while !*there {
                let (guard, waited) = called.1.wait_timeout(there, SOON).unwrap();
                assert!(!waited.timed_out(), "round {round}: not called, {given} given, {}", run.report());
                there = guard;
            }
            *there = false;
            drop(there);
            while let Some(event) = run.next(Duration::ZERO) {
                match event {
                    Event::Waiting if given < 100 => {
                        given += 1;
                        run.offer("line", 1).unwrap();
                    }
                    Event::Waiting => run.stop(),
                    Event::Output(_, value) => sum = i64::try_from(value).unwrap(),
                    Event::Stopped(Stop::Asked) => {}
                    other => panic!("{other:?}"),
                }
            }
        }
        assert_eq!((given, sum), (100, 100));
        assert!(calls.load(Ordering::SeqCst) >= 100);
    }
}

#[test]
fn threads_share_a_run() {
    let run = start(SUM, Options::new());
    let last = AtomicUsize::new(0);
    std::thread::scope(|s| {
        for _ in 0..3 {
            s.spawn(|| {
                for event in run.events() {
                    if let Event::Output(_, sum) = event {
                        last.fetch_max(usize::try_from(sum).unwrap(), Ordering::SeqCst);
                    }
                }
            });
        }
        let givers: Vec<_> = (0..4)
            .map(|_| {
                s.spawn(|| {
                    for _ in 0..500 {
                        while run.offer("line", 1).is_err() {
                            std::thread::yield_now();
                        }
                    }
                })
            })
            .collect();
        givers.into_iter().for_each(|g| g.join().unwrap());
        while last.load(Ordering::SeqCst) < 2000 {
            std::thread::sleep(Duration::from_millis(1));
        }
        run.stop();
        // One reader gets the last event, and it ends the loops of all.
    });
    assert!(run.is_over());
    assert_eq!(last.load(Ordering::SeqCst), 2000);
}

#[test]
fn a_program_runs_many_times_at_once() {
    let program = program(SUM);
    std::thread::scope(|s| {
        for k in 1..=8_i64 {
            let program = program.clone();
            s.spawn(move || {
                for _ in 0..20 {
                    let run = program.start(Options::new().workers(2)).unwrap();
                    assert_eq!(run.next(SOON), Some(Event::Waiting));
                    run.offer("line", k).unwrap();
                    let Some(Event::Output(_, sum)) = run.next(SOON) else { panic!("{}", run.report()) };
                    assert_eq!(sum, Value::from(k));
                }
            });
        }
    });
}

/// Text that is no program: every message with its place, and the excerpt.
#[test]
fn what_is_wrong_is_told_with_its_place() {
    let text = ":- ext out : ch(int).\nmain :- out ! \"one\".\n";
    let Err(Error::Rejected(messages)) = Program::from_text(text, Syntax::Kl1) else { panic!() };
    let [message] = &messages[..] else { panic!("{messages:?}") };
    assert_eq!((message.file.as_str(), message.line), ("<program>", Some(2)));
    let shown = message.to_string();
    assert!(
        shown.starts_with("<program>:2:") && shown.contains("\n  2 | main :- out ! \"one\".\n"),
        "{shown}"
    );
    let Err(Error::Unreadable(why)) = Program::from_file("there/is/none.kl1") else { panic!() };
    assert!(why.starts_with("there/is/none.kl1: "), "{why}");
}

#[test]
fn a_device_that_is_not_there_is_refused_at_the_start() {
    let program = program("main :- true.");
    let why = program.start(Options::new().device("abacus")).unwrap_err();
    assert_eq!(why, Error::NoDevice("there is no device `abacus`".into()));
    // Bulk queries give the same on every device that is there.
    let text = ":- table e(-int, -int) = {(1, 2), (2, 3), (3, 4)}.
        :- pred p(-int, -int).
        p(X, Y) :- e(X, Y).
        p(X, Y) :- e(X, Z), p(Z, Y).
        :- ext out : ch(set(int)).
        main :- S = @gpu all(Y : p(1, Y)), out ! S.";
    let program = self::program(text);
    for device in ["cores", "cpu", "host", "metal", "opencl", "cuda", "ane", "xpu"] {
        match program.start(Options::new().device(device)) {
            Ok(run) => {
                let seen: Vec<String> = run.events().map(|e| shown(&e)).collect();
                assert_eq!(seen, ["out!{2,3,4}", "Halted(Completed)"], "{device}");
            }
            Err(Error::NoDevice(_)) => assert!(!["cores", "cpu", "host"].contains(&device)),
            Err(other) => panic!("{device}: {other}"),
        }
    }
}

/// A device that was named and cannot do something is made up for, with a note; without a name nobody asked.
#[test]
fn what_a_named_device_cannot_do_is_noted() {
    let text = ":- pred has(+set(int), -int).
        has(S, X) :- member(X, S).
        :- ext out : ch(set(int)).
        main :- A = @gpu all(X : has({1, 5000000000}, X)), out ! A.";
    let program = program(text);
    for (options, notes) in [(Options::new(), 0), (Options::new().device("cores"), 1)] {
        let run = program.start(options).unwrap();
        let mut seen: Vec<Event> = run.events().collect();
        let of = |e: &Event| matches!(e, Event::Note(text) if text.contains("failed on batch"));
        assert_eq!(seen.iter().filter(|e| of(e)).count(), notes, "{seen:?}");
        seen.retain(|e| !of(e));
        assert_eq!(seen.iter().map(shown).collect::<Vec<_>>(), ["out!{1,5000000000}", "Halted(Completed)"]);
    }
}

/// What a host relies on without a word: that it can hand these to its threads and tasks.
#[test]
fn everything_goes_between_threads() {
    fn both<T: Send + Sync>() {}
    fn send<T: Send>() {}
    both::<Program>();
    both::<Options>();
    both::<Run>();
    both::<Event>();
    both::<Value>();
    both::<Error>();
    both::<streamlog_host::Services>();
    both::<streamlog_host::Answer>();
    send::<streamlog_host::Answers>();
}
