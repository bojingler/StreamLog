//! The exploration of every interleaving (`streamlog ref explore`): runs that never end are
//! fair ones (§3.7), states are taken up to renaming (§3.1), and an exploration cut off by
//! its bounds says that it is incomplete.

use std::collections::BTreeSet;
use streamlog_core::{Label, Outcome};
use streamlog_psi::{Exploration, Machine, Move, Runs, every_run};
use streamlog_syntax::{Syntax, load};

fn explore(src: &str, syntax: Syntax, options: &Exploration) -> Runs {
    let mut prog = load(src, syntax).unwrap_or_else(|d| panic!("{d:?}\n{src}"));
    streamlog_check::elaborate(&mut prog).unwrap_or_else(|e| panic!("{e:?}\n{src}"));
    let machine = Machine::new(&prog).unwrap();
    every_run(&machine, machine.initial(), &[], options).unwrap_or_else(|e| panic!("{e}\n{src}"))
}

fn kl1(src: &str) -> Runs {
    explore(src, Syntax::Kl1, &Exploration { max_states: 20_000, ..Exploration::default() })
}

fn halted(outcome: Outcome) -> Vec<Label> {
    vec![Label::Halt(outcome)]
}

/// The tasks that act in the cycle of a run that never ends, as they are named there.
fn actors(runs: &Runs) -> BTreeSet<String> {
    let endless = runs.endless.as_ref().expect("a run that never ends");
    endless
        .cycle
        .iter()
        .filter_map(|m| match m {
            Move::Step { actor, .. } => Some(actor.to_string()),
            Move::Skipped(..) => None,
        })
        .collect()
}

/// Two players pass a ball forever, and a third task would stop them. The third task is
/// enabled in every state of the ping-pong, so a run in which it never acts is not fair:
/// every fair run halts. (Before 0.1.16 the cycle of the ping-pong was reported as a run
/// that never ends.)
const STOPPED_PING_PONG: &str = "
    :- data msg = ball | stop.
    :- proc ping(+ch(msg), +ch(msg)).
    ping(In, Out) :- In ? M, if M = ball then Out ! ball, ping(In, Out) else Out ! stop.
    :- proc pong(+ch(msg), +ch(msg)).
    pong(In, Out) :- In ? M, if M = ball then Out ! ball, pong(In, Out) else true.
    main :- new A : ch(msg, 2), new B : ch(msg, 2), (ping(A, B) | pong(B, A) | A ! ball | A ! stop).
";

#[test]
fn a_cycle_in_which_an_enabled_task_never_acts_is_no_run() {
    let runs = kl1(STOPPED_PING_PONG);
    assert_eq!(runs.incomplete, None);
    assert!(runs.endless.is_none(), "{:?}", runs.endless);
    assert_eq!(runs.traces, BTreeSet::from([halted(Outcome::Completed)]));
    assert!(runs.deadlocks.is_empty());
    assert!(!runs.more);
}

/// The same with a player that tells of the ball: every fair run ends, after any number of
/// messages, so no list of the traces is complete. (Before 0.4.20 the list looked complete.)
#[test]
fn a_run_that_can_show_an_event_any_number_of_times_has_more_traces_than_are_kept() {
    let src = format!(
        ":- ext out : ch(int). {}",
        STOPPED_PING_PONG.replacen("then Out ! ball, ping", "then out ! 1, Out ! ball, ping", 1)
    );
    let runs = kl1(&src);
    assert!(runs.incomplete.is_none() && runs.endless.is_none(), "{runs:?}");
    assert!(runs.more && runs.traces.len() > 10, "{:?}", runs.traces);
    let told = |t: &Vec<Label>| t.iter().filter(|l| matches!(l, Label::Out(..))).count();
    assert!((1..5).all(|n| runs.traces.iter().any(|t| told(t) == n)), "{:?}", runs.traces);
}

const SPIN: &str = "
    :- proc spin(+int).
    spin(X) :- spin(X).
";

#[test]
fn a_task_that_spins_is_a_fair_run_that_never_ends() {
    let runs = kl1(&format!("{SPIN} main :- spin(0)."));
    assert!(runs.endless.is_some() && runs.traces.is_empty() && runs.incomplete.is_none(), "{runs:?}");
    assert!(!runs.more);
    // Two identical tasks: the two moves reach the same state up to renaming, and stay two
    // edges, so the cycle reported has both acting.
    let runs = kl1(&format!("{SPIN} main :- spin(0) | spin(0)."));
    assert_eq!(actors(&runs).len(), 2, "{:?}", runs.endless);
}

/// A receiver that is woken every round but loses the message to the other: fairness gives
/// waking, not service (§3.7), so the run in which it starves is fair and never ends. If it
/// is served, it stops the producer, and the other receiver is left waiting: `δ`.
const STARVATION: &str = "
    :- data msg = item.
    :- data ctl = go | stop.
    :- proc producer(+ch(msg), +ch(ctl)).
    producer(C, K) :- C ! item, K ? M, if M = go then producer(C, K) else true.
    :- proc taker(+ch(msg), +ch(ctl)).
    taker(C, K) :- C ? X, X = item, K ! go, taker(C, K).
    :- proc starver(+ch(msg), +ch(ctl)).
    starver(C, K) :- C ? X, X = item, K ! stop.
    main :- new C : ch(msg, 1), new K : ch(ctl, 1), (producer(C, K) | taker(C, K) | starver(C, K)).
";

#[test]
fn a_receiver_woken_and_never_served_is_a_fair_run_that_never_ends() {
    let runs = kl1(STARVATION);
    assert_eq!(runs.incomplete, None);
    assert!(runs.endless.is_some(), "the starving run must be reported");
    assert_eq!(
        runs.deadlocks.iter().map(|(t, _)| t.clone()).collect::<Vec<_>>(),
        [halted(Outcome::Deadlocked)]
    );
    // All three act in the cycle, the starving receiver too: it is woken in it.
    assert_eq!(actors(&runs).len(), 3, "{:?}", runs.endless);
    let cycle = &runs.endless.as_ref().unwrap().cycle;
    assert!(cycle.iter().any(|m| m.to_string().contains("R-WAKE")), "{cycle:?}");
}

/// A client asks on a fresh reply channel every round. The specification never
/// deallocates a mailbox, so the store grows every round; with the mailboxes that nothing
/// can reach dropped, the states repeat up to renaming.
const FRESH_REPLY_CHANNEL: &str = "
    :- data req = ask(ch(int)).
    :- proc server(+ch(req)).
    server(In) :- In ? R, R = ask(Back), Back ! 1, server(In).
    :- proc client(+ch(req)).
    client(S) :- new B : ch(int, 1), S ! ask(B), B ? X, X = 1, client(S).
    main :- new S : ch(req, 1), (server(S) | client(S)).
";

/// A search that never ends, `p(x) :- p(x)`: every call draws a fresh variant from the
/// task's supply, so the states repeat only with the counters of fresh names left out.
/// (The renaming of variables proper is what the starving receiver needs.)
const ENDLESS_SEARCH: &str = "
    :- pred p(-int).
    p(X) :- p(X).
    :- ext out : ch(int).
    main :- once p(Y), out ! Y.
";

/// The search of R21 (§4.5): after every yield the traversal returns to the same stack with
/// the same set of answers, `{1}`, while the history of its witness gets one more copy of
/// the answer. The witness is bookkeeping and stays out of the state, so the cycle closes.
const R21: &str = "
    :- pred p(-int).
    p(X) :- X = 1.
    p(X) :- p(X).
    :- ext out : ch(set(int)).
    main :- D = all(X : p(X)), out ! D.
";

#[test]
fn states_repeat_up_to_renaming_of_names_and_variables() {
    for src in [FRESH_REPLY_CHANNEL, ENDLESS_SEARCH, R21] {
        let runs = kl1(src);
        assert_eq!(runs.incomplete, None, "{src}");
        assert!(runs.endless.is_some(), "{src}");
        assert!(runs.coverage.states < 100, "{src}: {:?}", runs.coverage);
        // Taken as they are, the states never repeat, and the exploration is cut off: it
        // says so, and concludes nothing about runs that never end.
        let as_they_are = Exploration {
            max_states: 2_000,
            up_to_renaming: false,
            validating: false,
            ..Exploration::default()
        };
        let runs = explore(src, Syntax::Kl1, &as_they_are);
        assert!(runs.incomplete.as_deref().is_some_and(|why| why.contains("2000 states")), "{src}: {runs:?}");
    }
}

/// A server spawns a handler each round, and each handler ends: the task numbered above the
/// server and the third task ends in every round, so `m` is finite. Such a program has
/// infinitely many states: a handler that has sent its tick can wait for its R-END while the
/// server goes on, so finished handlers pile up in some interleavings. Its exploration is
/// incomplete, and the rule is judged on the part explored, which holds the cycle of the
/// handlers from the start (breadth first).
const SERVER_WITH_HANDLERS: &str = "
    :- data msg = tick | stop.
    :- proc server(+ch(msg)).
    server(In) :- In ? M, if M = tick then spawn handler(In), server(In) else true.
    :- proc handler(+ch(msg)).
    handler(In) :- In ! tick.
";

#[test]
fn an_older_task_below_the_least_ending_must_act() {
    let bounded = Exploration { max_states: 1_000, validating: false, ..Exploration::default() };
    // The third task would stop the server; it stays enabled and idle in the cycle of the
    // handlers, below the number at which they end: that cycle is no run.
    let runs = explore(
        &format!("{SERVER_WITH_HANDLERS} main :- new In : ch(msg, 2), In ! tick, (server(In) | In ! stop)."),
        Syntax::Kl1,
        &bounded,
    );
    assert!(runs.incomplete.is_some());
    assert!(runs.endless.is_none(), "{:?}", runs.endless);
    assert!(runs.traces.contains(&halted(Outcome::Completed)));
    // The third task spins instead: it acts in every round, and the run never ends.
    let runs = explore(
        &format!(
            "{SERVER_WITH_HANDLERS} {SPIN} main :- new In : ch(msg, 2), In ! tick, (server(In) | spin(0))."
        ),
        Syntax::Kl1,
        &bounded,
    );
    assert!(runs.endless.is_some(), "a fair run found in the part explored is real");
    let cycle = &runs.endless.as_ref().unwrap().cycle;
    assert!(cycle.iter().any(|m| m.to_string().contains("R-END")), "a handler ends in the cycle: {cycle:?}");
}

/// What the exploration finds, apart from schedules: every trace of a run that ends (those
/// that end in `δ` among them), and whether a fair run never ends. The deadlocks with their
/// schedules are given once per state reached, and states merged up to renaming can have
/// been reached by different traces, so the traces are what is compared.
fn findings(runs: &Runs) -> (BTreeSet<Vec<Label>>, bool, bool) {
    (runs.traces.clone(), !runs.deadlocks.is_empty(), runs.endless.is_some())
}

/// Two messages race. Which of them comes first decides whether the receive end of `C` ends up in a
/// future that nobody can reach, or in nothing at all; in the one case the send may go through or
/// fail, in the other it fails (§3.3, v0.13.2; §4.5, R39).
fn held_or_gone(first: i64) -> String {
    format!(
        ":- ext out : ch(int).\n:- proc put(+ch(int), +int).\nput(D, N) :- D ! N.\n\
         :- proc go(+int, +rcv(int), +rcv(int), prom(rcv(int))).\n\
         go(X, C, E, P) :- if X = {first} then P := C else P := E.\n\
         main :- new C : ch(int, 1), new E : ch(int, 1), new F : fut(rcv(int)), new D : ch(int, 2),\n\
         spawn put(D, 1), spawn put(D, 2), D ? X, D ? Y, go(X, C⁻, E⁻, F!), C⁺ ! 1, out ! 1."
    )
}

/// What nobody can reach any more still counts where it holds the receive end of a channel. Until
/// `1.0.0-beta.28` such a state was taken for one without it, and the trace `out!1` was lost
/// whenever the other state was seen first, with the claim that every run was explored.
#[test]
fn a_receive_end_that_nobody_can_reach_tells_two_states_apart() {
    for first in [1, 2] {
        let runs = explore(&held_or_gone(first), Syntax::Kl1, &Exploration::default());
        assert!(runs.incomplete.is_none(), "{:?}", runs.incomplete);
        let shown: BTreeSet<String> = runs
            .traces
            .iter()
            .map(|t| t.iter().map(ToString::to_string).collect::<Vec<_>>().join(" "))
            .collect();
        assert_eq!(shown, BTreeSet::from(["err(closed) ✓".to_string(), "out!1 ✓".to_string()]), "{first}");
    }
}

#[test]
fn up_to_renaming_and_as_they_are_the_answers_agree_where_both_are_complete() {
    // Every trace kept, so that the two sets compare.
    let renamed =
        Exploration { max_states: 20_000, keep: usize::MAX, validating: false, ..Exploration::default() };
    let plain = Exploration { up_to_renaming: false, ..renamed };
    let mut compared = 0;
    let mut check = |src: &str, syntax: Syntax, what: &str| {
        let a = explore(src, syntax, &renamed);
        let b = explore(src, syntax, &plain);
        // Numbering by age keeps apart states that differ in the order in which their tasks
        // were made, so the exploration up to renaming is not always the smaller one.
        if a.incomplete.is_none() && b.incomplete.is_none() {
            assert_eq!(findings(&a), findings(&b), "{what}\n{src}");
            compared += 1;
        }
    };
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance/examples");
    for entry in std::fs::read_dir(&root).unwrap() {
        let path = entry.unwrap().path();
        let src = std::fs::read_to_string(&path).unwrap();
        check(&src, Syntax::of_path(path.to_str().unwrap()), &path.display().to_string());
    }
    let others = [format!("{SPIN} main :- spin(0) | spin(0)."), held_or_gone(1), held_or_gone(2)];
    for src in [STOPPED_PING_PONG, STARVATION].into_iter().chain(others.iter().map(String::as_str)) {
        check(src, Syntax::Kl1, "a program of this file");
    }
    let runs: u64 = std::env::var("STREAMLOG_PROPERTY_RUNS").ok().and_then(|v| v.parse().ok()).unwrap_or(150);
    for seed in 0..runs {
        let mut rng = streamlog_gen::Rng::new(seed);
        let src = streamlog_gen::concurrent_program(&mut rng, 6);
        check(&src, Syntax::Formal, &format!("generated program, seed {seed}"));
    }
    assert!(compared >= 10, "only {compared} programs were explored completely both ways");
}
