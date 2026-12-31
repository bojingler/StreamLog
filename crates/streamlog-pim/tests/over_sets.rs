//! `tabled all` over sets that the query passes: the batcher answers it as it answers `@gpu all`, unless the sets are tiny
//! or the run keeps the batch record of §5.1. Who answers must not show (Theorem 4(a)): a run without a batcher computes
//! the same from terms (`relations.rs`).

use std::sync::Arc;
use std::time::Duration;
use streamlog_core::{Label, Outcome};
use streamlog_delta::Policy;
use streamlog_delta::conformance::Rng;
use streamlog_harness::SharedLog;
use streamlog_pim::code::Code;
use streamlog_pim::{Config, Event, Machine};

const RELATIONS: &str = "
    :- data edge = edge(int, int).
    :- data found = one(int) | two(int, int).
    :- data answer = answer(int, set(found)).
    :- ext out : ch(answer).
    :- pred path(+set(edge), -int, -int).
    path(E, X, Y) :- member(edge(X, Y), E).
    path(E, X, Z) :- path(E, X, Y), member(edge(Y, Z), E).
    :- pred starts(+set(edge), -int).
    starts(E, X) :- member(edge(X, _), E).
    :- pred ends(+set(edge), +set(int), -int).
    ends(E, S, Y) :- member(edge(_, Y), E), member(Y, S), not starts(E, Y).
    :- pred count(+set(edge), -int, -int).
    count(E, X, N) :- starts(E, X), N = count{Y | path(E, X, Y)}.
    :- pred big(+set(edge), -int).
    big(E, N) :- member(edge(X, _), E), N = X * 1099511627776.
";

/// Closures, one value known or both, a loop, a second set, negation, a count, and numbers that no device holds.
const QUESTIONS: [&str; 8] = [
    "two(X, Y) : path(E, X, Y)",
    "one(Y) : path(E, 1, Y)",
    "one(X) : path(E, X, 0)",
    "one(0) : path(E, 1, 2)",
    "one(X) : path(E, X, X)",
    "one(Y) : ends(E, S, Y)",
    "two(X, N) : count(E, X, N)",
    "one(N) : big(E, N)",
];

fn compiled(src: &str) -> Arc<Code> {
    let mut prog = streamlog_syntax::load_kl1(src).unwrap_or_else(|d| panic!("{d:?}\n{src}"));
    streamlog_check::elaborate(&mut prog).unwrap_or_else(|e| panic!("{e:?}\n{src}"));
    streamlog_pim::load(&prog).unwrap()
}

/// The outputs of a run to its end.
fn outputs(code: &Arc<Code>, config: Config) -> Vec<String> {
    let machine = Machine::start(code.clone(), config);
    let mut found = Vec::new();
    loop {
        match machine.next_event(Duration::from_secs(60)) {
            Some(Event::Label(Label::Out(_, v))) => found.push(v.to_string()),
            Some(Event::Halt(Outcome::Completed)) => return found,
            other => panic!("{other:?} after {found:?}"),
        }
    }
}

/// A program that asks every question in both forms about each of these sets of edges, one after the other.
fn asking(sets: &[Vec<(u64, u64)>]) -> Arc<Code> {
    let mut src = format!("{RELATIONS}    :- proc ask(+set(edge), +set(int)).\n    ask(E, S) :- ");
    let one = |(k, q): (usize, &&str)| {
        format!(
            "A{k} = tabled all({q}), B{k} = @gpu all({q}), out ! answer({k}, A{k}), out ! answer({k}, B{k})"
        )
    };
    src += &QUESTIONS.iter().enumerate().map(one).collect::<Vec<_>>().join(",\n        ");
    let set = |edges: &Vec<(u64, u64)>| {
        let shown: Vec<String> = edges.iter().map(|(x, y)| format!("edge({x}, {y})")).collect();
        format!("ask({{{}}}, {{0, 2, 4, 6, 8, 10}})", shown.join(", "))
    };
    src += &format!(".\n    main :- {}.\n", sets.iter().map(set).collect::<Vec<_>>().join(", "));
    compiled(&src)
}

#[test]
fn who_answers_does_not_show() {
    let mut rng = Rng::new(1);
    let mut rows = 0;
    // Around the size from which the engine answers, and far beyond.
    for size in [0, 1, 7, 8, 9, 10, 15, 16, 17, 40, 200] {
        let nodes = (size / 2).max(3);
        // One set after the other with an edge more, so that the engine follows them from the fifth on.
        let mut edges: Vec<(u64, u64)> =
            (0..size).map(|_| (rng.below(nodes) as u64, rng.below(nodes) as u64)).collect();
        let mut sets = Vec::new();
        for _ in 0..7 {
            sets.push(edges.clone());
            edges.push((rng.below(nodes) as u64, rng.below(nodes) as u64));
        }
        let code = asking(&sets);
        let by_terms = outputs(&code, Config { batch: None, ..Config::default() });
        assert_eq!(by_terms.len(), 2 * QUESTIONS.len() * sets.len());
        for pair in by_terms.chunks(2) {
            assert_eq!(pair[0], pair[1], "{size} edges, by terms");
        }
        for (workers, batch) in [(1, Policy::default()), (3, Policy { size: 1, ..Policy::default() })] {
            let seen = outputs(&code, Config { workers, batch: Some(batch), ..Config::default() });
            assert_eq!(seen, by_terms, "{size} edges, {workers} workers");
        }
        // The batch record of §5.1 names the requests of `@gpu all`, and no others.
        let record = SharedLog::new();
        let recorded = outputs(&code, Config { record: Some(record.clone()), ..Config::default() });
        assert_eq!(recorded, by_terms, "{size} edges, recorded");
        let requests: usize = record.snapshot().batches.iter().map(|b| b.requests.len()).sum();
        assert_eq!(requests, QUESTIONS.len() * sets.len(), "{size} edges: requests in the record");
        rows += by_terms.iter().map(|a| a.matches("one(").count() + a.matches("two(").count()).sum::<usize>();
    }
    assert!(rows > 10_000, "only {rows} rows compared");
}

/// The engine is asked from sixteen elements on, those of all sets of the query together.
#[cfg(not(small_pieces))]
#[test]
fn the_engine_answers_unless_the_sets_are_tiny() {
    for (edges, others, by_engine) in
        [(15, 0, false), (16, 0, true), (9, 6, false), (9, 7, true), (400, 0, true)]
    {
        let edges: Vec<String> = (0..edges).map(|n| format!("edge({n}, {})", n + 1)).collect();
        let others: Vec<String> = (0..others).map(|n| n.to_string()).collect();
        let src = format!(
            "{RELATIONS}    main :- A = tabled all(one(Y) : ends({{{}}}, {{{}}}, Y)), out ! answer(0, A).\n",
            edges.join(", "),
            others.join(", ")
        );
        let code = compiled(&src);
        let engine = code.default_engine();
        outputs(&code, Config { engine: Some(engine.clone()), ..Config::default() });
        let computed = engine.instances_computed();
        assert_eq!(
            computed.on_device + computed.on_cpu > 0,
            by_engine,
            "{} and {}",
            edges.len(),
            others.len()
        );
    }
}

/// The destination of a `tabled all` is unified with the set, whoever computed it: a wrong one fails the task.
#[test]
fn a_wrong_destination_fails_the_task() {
    let edges: Vec<String> = (0..40).map(|n| format!("edge({n}, {})", n + 1)).collect();
    let asked = |wanted: &str| {
        let src = format!(
            "{RELATIONS}    main :- {{{wanted}}} = tabled all(one(Y) : path({{{}}}, 37, Y)), out ! answer(1, {{}}).\n",
            edges.join(", ")
        );
        let machine = Machine::start(compiled(&src), Config::default());
        match machine.next_event(Duration::from_secs(60)) {
            Some(Event::Label(label)) => matches!(label, Label::Out(..)),
            other => panic!("{other:?}"),
        }
    };
    assert!(asked("one(38), one(39), one(40)"), "the right set");
    assert!(!asked("one(38), one(39)"), "a wrong set");
}
