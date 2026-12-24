//! Memory over long runs (W5, `crate::collect`): the futures and channels that nothing can
//! reach are reclaimed, so a run that makes one of each per round stays within a bounded
//! table; without collection the table grows with every round. And collection changes no
//! result: programs that keep futures in values, capabilities in messages and ends of
//! channels show the labels they show without it.

use std::sync::Arc;
use std::time::Duration;
use streamlog_core::Outcome;
use streamlog_pim::{Config, Event, Machine, Stop};

const WATCH: Duration = Duration::from_secs(60);

fn code(src: &str) -> Arc<streamlog_pim::code::Code> {
    let mut prog = streamlog_syntax::load_kl1(src).unwrap_or_else(|d| panic!("{d:?}"));
    streamlog_check::elaborate(&mut prog).unwrap_or_else(|e| panic!("{e:?}"));
    streamlog_pim::load(&prog).unwrap()
}

/// Every round a future made, bound and read, a channel used once, a task spawned.
const CHURN: &str = "
    :- proc child(+int).
    child(_).
    :- proc loop(+int).
    loop(N) :- new F : fut(int), F! := N, wait(F, X),
        new C : ch(int, 1), C ! X, C ? Y,
        spawn child(Y),
        loop(N + 1).
    main :- loop(0).
";

/// The live resources, the size of the table, the collections and the resources freed
/// after a run of `transitions` of `CHURN`.
fn churn(workers: usize, collect: Option<usize>, transitions: u64) -> [u64; 4] {
    let config = Config { workers, budget: Some(transitions), batch: None, collect, ..Config::default() };
    let mut machine = Machine::start(code(CHURN), config);
    match machine.next_event(WATCH).expect("an event within a minute") {
        Event::Paused => {}
        other => panic!("{other:?}"),
    }
    let counts = machine.resources_live();
    machine.interrupt();
    counts
}

#[test]
fn a_loop_that_makes_futures_and_channels_runs_in_a_bounded_table() {
    for workers in [1, 4] {
        let [live, size, collections, freed] = churn(workers, Some(64), 400_000);
        assert!(live <= 256 && size <= 256, "{workers} worker(s): {live} live, table of {size}");
        assert!(collections > 100 && freed > 10_000, "{collections} collections freed {freed}");
    }
}

#[test]
fn without_collection_the_table_grows_with_every_round() {
    let [live, size, collections, _] = churn(2, None, 400_000);
    // Each worker takes the numbers for up to 64 at a time.
    assert!(live > 10_000 && collections == 0, "{live} live, {collections} collections");
    assert!((live..live + 2 * 64).contains(&size), "{live} live, table of {size}");
}

/// The workers count some tasks in advance (`lanes::Credit`). The limit does not suffer from it:
/// a run with just as many live tasks as it allows completes, and one with some more is stopped.
#[test]
fn a_run_reaches_the_limit_on_tasks_and_does_not_pass_it_by_much() {
    let limit = 1 << 16;
    for (tasks, completes) in [(limit, true), (limit + 2_000, false)] {
        // All of them live until the last one is there; the one that makes them is one, too.
        let src = format!(
            "
    :- proc hold(+fut(int)).
    hold(F) :- wait(F, _).
    :- proc make(+int, +fut(int), prom(int)).
    make(N, F, P) :- if N > 0 then spawn hold(F), make(N - 1, F, P) else P := 0.
    main :- new F : fut(int), make({}, F, F!).
",
            tasks - 1
        );
        for workers in [1, 4, 16] {
            let config = Config { workers, max_tasks: limit, batch: None, ..Config::default() };
            let machine = Machine::start(code(&src), config);
            match machine.next_event(WATCH).expect("an event within a minute") {
                Event::Halt(outcome) => assert!(completes && outcome == Outcome::Completed, "{workers}"),
                Event::Stopped(Stop::Resource(_)) => assert!(!completes, "{workers}: stopped too early"),
                other => panic!("{workers}: {other:?}"),
            }
        }
    }
}

/// Every round a group whose end is waited for, and a request with an end for its answer,
/// as a server makes for each connection.
const SERVE: &str = "
    :- data ask = ask(int, snd(int)).
    :- proc double(+rcv(ask)).
    double(In) :- on In ? M then answer(M, In) else true.
    :- proc answer(+ask, +rcv(ask)).
    answer(ask(N, R), In) :- R ! N * 2, double(In).
    :- proc work(+int, +snd(ask)).
    work(N, S) :- new R : ch(int, 1), S ! ask(N, R⁺), R⁻ ? _.
    :- proc loop(+int, +snd(ask)).
    loop(N, S) :- new W : fut(std::outcome), group W! work(N, S), wait(W, _), loop(N + 1, S).
    main :- new S : ch(ask, 1), spawn double(S⁻), loop(0, S⁺).
";

/// What settling visits after every loss of a name (`Shared::busy_resources`) are the
/// resources with a waiter or a message now. A future that had a waiter once stayed noted
/// until the next collection before 0.4.4, so a server slowed down with every connection.
#[test]
fn what_settling_visits_does_not_grow_with_the_run() {
    for workers in [1, 4] {
        let config =
            Config { workers, budget: Some(200_000), batch: None, collect: None, ..Config::default() };
        let mut machine = Machine::start(code(SERVE), config);
        assert!(matches!(machine.next_event(WATCH), Some(Event::Paused)));
        let [live, ..] = machine.resources_live();
        let noted = machine.resources_noted();
        machine.interrupt();
        assert!(live > 5_000, "{live} live: the run was too short to show anything");
        assert!(noted <= 16, "{workers} worker(s): {noted} of {live} resources noted busy");
    }
}

/// What a run shows, with and without collection at every chance.
/// The collections made are counted in `COLLECTIONS`.
fn labels(src: &str, workers: usize, collect: Option<usize>) -> (Vec<String>, Outcome) {
    let config = Config { workers, batch: None, collect, ..Config::traced() };
    let machine = Machine::start(code(src), config);
    let mut labels = Vec::new();
    loop {
        match machine.next_event(WATCH).expect("an event within a minute") {
            Event::Label(label) => labels.push(label.to_string()),
            Event::Halt(outcome) => {
                COLLECTIONS.fetch_add(machine.resources_live()[2], std::sync::atomic::Ordering::Relaxed);
                return (labels, outcome);
            }
            other => panic!("{other:?}"),
        }
    }
}

static COLLECTIONS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// Futures inside values and inside messages, a reply channel per request, a stream that
/// ends: every name reached only through a value, a message or an end must survive.
const KEEPS: &str = "
    :- ext out : ch(int).
    :- data box = box(fut(int)).
    :- data req = ask(int, ch(int)) | quit.
    :- proc server(+ch(req)).
    server(In) :- In ? M, serve(M, In).
    :- proc serve(+req, +ch(req)).
    serve(ask(N, R), In) :- R ! N * 2, server(In).
    serve(quit, _).
    :- proc show(+box).
    show(box(H)) :- wait(H, W), out ! W.
    :- proc client(+ch(req), +int, +int).
    client(S, I, K) :-
        if I < K then
            new R : ch(int, 1), S ! ask(I, R), R ? V,
            new F : fut(int), new G : fut(box), G! := box(F), F! := V,
            wait(G, B), show(B), client(S, I + 1, K)
        else S ! quit.
    main :- new S : ch(req, 2), spawn server(S), client(S, 0, 50).
";

#[test]
fn collection_changes_no_label() {
    let (expected, outcome) = labels(KEEPS, 1, None);
    assert_eq!(outcome, Outcome::Completed);
    assert_eq!(expected.len(), 50);
    let before = COLLECTIONS.load(std::sync::atomic::Ordering::Relaxed);
    for workers in [1, 2, 4] {
        for _ in 0..20 {
            assert_eq!(labels(KEEPS, workers, Some(1)), (expected.clone(), Outcome::Completed));
        }
    }
    let made = COLLECTIONS.load(std::sync::atomic::Ordering::Relaxed) - before;
    assert!(made >= 60 * 10, "the runs collected {made} times");
}

/// The traces a program file allows (its `% events:` lines) and what it shows on a run with
/// collection at every chance, on `workers` workers.
fn example(name: &str, workers: usize) -> (Vec<String>, String) {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples").join(name);
    let src = std::fs::read_to_string(&path).unwrap();
    let allowed: Vec<String> =
        src.lines().filter_map(|l| l.strip_prefix("% events: ")).map(|l| l.trim().to_string()).collect();
    let (mut prog, _) = streamlog_syntax::load_file(&path).unwrap_or_else(|d| panic!("{d:?}"));
    streamlog_check::elaborate(&mut prog).unwrap_or_else(|e| panic!("{e:?}"));
    // The inputs of the file, offered one at a time whenever the run waits for one.
    let mut inputs: std::collections::VecDeque<(streamlog_core::Symbol, streamlog_core::Term)> = src
        .lines()
        .filter_map(|l| l.strip_prefix("% input: "))
        .map(|l| {
            let (c, v) = l.trim().split_once('?').unwrap();
            (streamlog_core::Symbol::from(c), streamlog_syntax::parse_value(&prog, v).unwrap())
        })
        .collect();
    let code = streamlog_pim::load(&prog).unwrap();
    let config = Config { workers, batch: None, collect: Some(1), ..Config::traced() };
    let machine = Machine::start(code, config);
    let outcome = loop {
        match machine.next_event(WATCH).expect("an event within a minute") {
            Event::Halt(outcome) => {
                assert!(machine.resources_live()[2] > 0, "{name} collected");
                break outcome;
            }
            Event::Label(_) => {}
            Event::Quiescent => {
                let (c, v) = inputs.pop_front().expect("an input for a waiting run");
                machine.offer(&c, &v).unwrap();
            }
            other => panic!("{other:?}"),
        }
    };
    let mut shown: Vec<String> = machine.trace().iter().map(|l| l.to_string()).collect();
    shown.push(streamlog_core::Label::Halt(outcome).to_string());
    (allowed, shown.join(" "))
}

#[test]
fn the_examples_with_ends_groups_and_reply_channels_keep_their_traces() {
    for name in ["hub.kl1", "bank.kl1", "ring.kl1", "sieve.kl1", "hamming.kl1"] {
        for workers in [1, 2, 4] {
            for _ in 0..10 {
                let (allowed, shown) = example(name, workers);
                assert!(!allowed.is_empty(), "{name} has `% events:` lines");
                assert!(allowed.contains(&shown), "{name} on {workers} worker(s) showed `{shown}`");
            }
        }
    }
}

/// Searches split between workers while other tasks allocate: collections are wanted while
/// parts of the searches run under other workers, which then end their turns and wait for
/// the collection. Every run completes with its answers.
const SEARCH_AND_CHURN: &str = "
    :- ext out : ch(int).
    :- pred between(+int, +int, -int).
    between(L, H, L) :- L =< H.
    between(L, H, X) :- L < H, between(L + 1, H, X).
    :- pred safe(+int, +list(int), +int).
    safe(_, [], _).
    safe(Q, [R | T], D) :- Q \\== R, Q - R \\== D, R - Q \\== D, safe(Q, T, D + 1).
    :- pred place(+int, +int, +list(int), -list(int)).
    place(_, 0, Qs, Qs).
    place(N, K, Qs, R) :- K > 0, between(1, N, Q), safe(Q, Qs, 1), place(N, K - 1, [Q | Qs], R).
    :- proc churn(+int).
    churn(N) :- if N > 0 then
        new F : fut(int), F! := N, wait(F, _), new C : ch(int, 1), C ! N, C ? _, churn(N - 1)
        else true.
    :- proc solve(+int).
    solve(N) :- S = all(Q : place(N, N, [], Q)), once set::card(S, C), out ! C.
    main :- spawn churn(2000), spawn churn(2000), spawn solve(7), solve(6).
";

#[test]
fn a_collection_waits_for_searches_split_between_workers() {
    let code = code(SEARCH_AND_CHURN);
    let mut parts = 0;
    for workers in [3, 4, 8] {
        for _ in 0..10 {
            let config = Config { workers, quantum: 16, batch: None, collect: Some(1), ..Config::default() };
            let machine = Machine::start(code.clone(), config);
            let mut labels = Vec::new();
            loop {
                match machine.next_event(Duration::from_secs(20)).expect("an event within 20 s: no hang") {
                    Event::Label(label) => labels.push(label.to_string()),
                    Event::Halt(outcome) => {
                        assert_eq!(outcome, Outcome::Completed);
                        break;
                    }
                    other => panic!("{other:?}"),
                }
            }
            labels.sort();
            assert_eq!(labels, ["out!4", "out!40"]);
            let [_, _, collections, _] = machine.resources_live();
            assert!(collections > 0);
            parts += machine.splits();
        }
    }
    assert!(parts > 0, "no search was split");
}

/// A task that allocates a future in every round: beside the programs below it makes the
/// collections, which `collect: Some(0)` wants at every allocation.
const CHURN_TASK: &str = "
    :- proc churn(+int).
    churn(N) :- if N > 0 then new F : fut(int), F! := N, wait(F, _), churn(N - 1) else true.
";

/// Runs `src` (with `CHURN_TASK` added) collecting at every allocation, on 1 to 8 workers,
/// many times; every run must complete with exactly `expected` (in any order if `sorted`),
/// and some collection must have freed something.
fn collected(src: &str, expected: &[&str], sorted: bool) {
    let code = code(&format!("{src}{CHURN_TASK}"));
    let mut freed = 0;
    for workers in [1, 2, 4, 8] {
        for round in 0..12 {
            let config = Config { workers, quantum: 8, collect: Some(0), ..Config::default() };
            let machine = Machine::start(code.clone(), config);
            let mut labels = Vec::new();
            loop {
                let Some(event) = machine.next_event(Duration::from_secs(20)) else {
                    panic!("{workers} workers, round {round}: no end within 20 s: {labels:?}");
                };
                match event {
                    Event::Label(label) => labels.push(label.to_string()),
                    Event::Halt(outcome) => {
                        assert_eq!(
                            outcome,
                            Outcome::Completed,
                            "{workers} workers, round {round}: {labels:?}"
                        );
                        break;
                    }
                    other => panic!("{workers} workers, round {round}: {other:?} after {labels:?}"),
                }
            }
            if sorted {
                labels.sort();
            }
            assert_eq!(labels, expected, "{workers} workers, round {round}");
            freed += machine.resources_live()[3];
        }
    }
    assert!(freed > 0, "no collection freed anything");
}

#[test]
fn a_future_and_its_channel_reachable_only_through_a_queue_survive() {
    // `fill` sends each future and lets go of it and of the channel that is its value: from
    // then on only the queue of `B`, and then the future's value, reach them.
    collected(
        "
    :- ext out : ch(int).
    :- proc fill(+ch(fut(ch(int))), +int, +int, prom(int)).
    fill(B, I, K, Done) :- if I < K then
        new D : ch(int, 1), D ! I, new G : fut(ch(int)), G! := D, B ! G, fill(B, I + 1, K, Done)
        else Done := 0.
    :- proc drain(+ch(fut(ch(int))), +int, +int).
    drain(B, K, Acc) :- if K > 0 then B ? G, wait(G, D), D ? V, drain(B, K - 1, Acc + V) else out ! Acc.
    main :- new B : ch(fut(ch(int)), 64), new Done : fut(int), spawn churn(3000),
        spawn fill(B, 0, 40, Done!), wait(Done, _), drain(B, 40, 0).
",
        &["out!780"],
        false,
    );
}

#[test]
fn a_capability_reachable_only_through_a_queue_survives() {
    // Nobody reads the futures whose capabilities travel: only the queue reaches them, and
    // a future freed too early fails its bind.
    collected(
        "
    :- ext out : ch(int).
    :- proc give(+ch(int ; prom(int)), +int, +int, prom(int)).
    give(B, I, K, Done) :- if I < K then new F : fut(int), B ! (I ; F!), give(B, I + 1, K, Done)
        else Done := 0.
    :- proc take(+ch(int ; prom(int)), +int, +int).
    take(B, K, Acc) :- if K > 0 then B ? (X ; U), U := X, take(B, K - 1, Acc + X) else out ! Acc.
    main :- new B : ch(int ; prom(int), 64), new Done : fut(int), spawn churn(3000),
        spawn give(B, 0, 40, Done!), wait(Done, _), take(B, 40, 0).
",
        &["out!780"],
        false,
    );
}

#[test]
fn a_future_that_only_its_owner_reaches_survives() {
    // Nobody reads the futures; the task that owns each binds it after a while.
    collected(
        "
    :- ext out : ch(int).
    :- proc slow(prom(int), +int).
    slow(U, N) :- if N > 0 then slow(U, N - 1) else U := 0.
    :- proc spawner(+int).
    spawner(K) :- if K > 0 then new F : fut(int), spawn slow(F!, 200), spawner(K - 1) else true.
    main :- spawn churn(3000), spawn spawner(40), out ! 1.
",
        &["out!1"],
        false,
    );
}

#[test]
fn a_new_channel_under_a_freed_number_is_not_closed() {
    // Thirty rounds of a stream that ends: the books keep closed and abandoned channels by
    // number, so a number given again must start with a clean record.
    collected(
        "
    :- ext out : ch(int).
    :- proc prod(+snd(int), +int).
    prod(O, K) :- if K > 0 then O ! K, prod(O, K - 1) else true.
    :- proc count(+rcv(int), +int, prom(int)).
    count(I, A, U) :- on I ? _ then count(I, A + 1, U) else U := A.
    :- proc rounds(+int).
    rounds(R) :- if R > 0 then
        new C : ch(int, 2), new F : fut(int), spawn prod(C⁺, 5), spawn count(C⁻, 0, F!),
        wait(F, N), out ! N, rounds(R - 1)
        else true.
    main :- spawn churn(3000), rounds(30).
",
        &["out!5"; 30],
        false,
    );
}

#[test]
fn a_task_in_a_batch_being_evaluated_keeps_what_it_holds() {
    // While a batch of `@gpu all` is evaluated, its tasks are in no queue: a collection then
    // sees fewer tasks than exist, and must free nothing.
    collected(
        "
    :- ext out : ch(int).
    :- pred edge(-int, -int).
    edge(1, 2).
    edge(2, 3).
    edge(3, 4).
    :- pred reach(-int, -int).
    reach(X, Y) :- edge(X, Y).
    reach(X, Y) :- edge(X, Z), reach(Z, Y).
    :- proc ask(+int, +int).
    ask(K, Acc) :- if K > 0 then
        new D : ch(int, 1), D ! 1, S = @gpu all(Y : reach(1, Y)), once set::card(S, C), D ? V,
        ask(K - 1, Acc + C + V)
        else out ! Acc.
    main :- spawn churn(3000), spawn ask(50, 0), spawn ask(50, 0), ask(50, 0).
",
        &["out!200"; 3],
        true,
    );
}

#[test]
fn the_future_of_a_group_that_nobody_waits_for_survives() {
    // Nobody reads `W`: only the group reaches it, through its members. Freed too early,
    // its number goes to a future of `churn`, which the group then resolves.
    collected(
        "
    :- ext out : ch(int).
    :- proc work(+int).
    work(N) :- if N > 0 then work(N - 1) else true.
    :- proc fire(+int).
    fire(K) :- if K > 0 then new W : fut(std::outcome), group W! work(200), fire(K - 1) else true.
    main :- spawn churn(3000), spawn fire(40), out ! 1.
",
        &["out!1"],
        false,
    );
}

#[test]
fn a_drop_without_a_send_wakes_a_receiver_on_a_channel_nothing_was_sent_to() {
    // Each round the receiver waits on a fresh channel that nobody sends to; the holder of
    // its send end lets it go without a send once its future is bound. Settling must find
    // the receiver, though no send ever noted the channel.
    collected(
        "
    :- ext out : ch(int).
    :- proc hold(+snd(int), +fut(int)).
    hold(O, F) :- wait(F, Y), if Y == 0 then true else O ! Y.
    :- proc late(prom(int), +int).
    late(U, N) :- if N > 0 then late(U, N - 1) else U := 0.
    :- proc rounds(+int).
    rounds(R) :- if R > 0 then
        new C : ch(int, 1), new F : fut(int), spawn hold(C⁺, F), spawn late(F!, 50),
        on C⁻ ? X then out ! X, rounds(R - 1) else out ! 7, rounds(R - 1)
        else true.
    main :- spawn churn(3000), rounds(20).
",
        &["out!7"; 20],
        false,
    );
}

#[test]
fn a_drop_without_a_send_ends_a_receive_on_a_channel_nothing_was_sent_to() {
    // As above, with a plain receive in a task of its own, which fails with `closed`.
    collected(
        "
    :- ext out : ch(int).
    :- proc hold(+snd(int), +fut(int)).
    hold(O, F) :- wait(F, Y), if Y == 0 then true else O ! Y.
    :- proc late(prom(int), +int).
    late(U, N) :- if N > 0 then late(U, N - 1) else U := 0.
    :- proc take(+rcv(int)).
    take(I) :- I ? X, out ! X.
    :- proc rounds(+int).
    rounds(R) :- if R > 0 then
        new C : ch(int, 1), new F : fut(int), spawn hold(C⁺, F), spawn take(C⁻), spawn late(F!, 50),
        rounds(R - 1)
        else true.
    main :- spawn churn(3000), rounds(20).
",
        &["err(closed)"; 20],
        false,
    );
}
