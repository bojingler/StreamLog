//! A search gives back the frames it cannot reach while it runs (`streamlog_pim::frames`): a long
//! deterministic search stays within a bounded memory, and whatever is given back, the answers are
//! those of the search that keeps every frame, in the same order. The latter is compared with the
//! reference traversal in `query.rs`, `negation.rs` and `differential.rs`; here the queries are
//! longer, and a collection comes before every step.
//!
//! The number of generated queries is `STREAMLOG_PROPERTY_RUNS` (default 150), from the seed
//! `STREAMLOG_PROPERTY_FIRST` (default 0) on.

use std::sync::Arc;
use std::time::Duration;
use streamlog_check::elaborate;
use streamlog_core::{Label, Outcome, Term};
use streamlog_gen::Rng;
use streamlog_pim::code::Code;
use streamlog_pim::{Answers, Config, Event, Machine, Next};
use streamlog_syntax::{Syntax, load_kl1, load_query};

const LISTS: &str = r#"
:- include(listkit).
:- data tree = leaf | node(tree, int, tree).

:- pred nrev(+list('a), -list('a)).
nrev([], []).
nrev([H | T], R) :- nrev(T, S), listkit::append(S, [H], R).

% The list N, N - 1, ..., 1.
:- pred down(+int, -list(int)).
down(0, []).
down(N, [N | T]) :- N > 0, down(N - 1, T).

% Counts to N, the last call each time deterministic by its first argument.
:- data sign = more | done.
:- pred sign(+int, -sign).
sign(N, S) :- listkit::nth(0, [N], M), pick({more, done}, M, S).
:- pred pick(+set(sign), +int, -sign).
pick(_, N, more) :- N > 0.
pick(_, N, done) :- N =< 0.

% L, its structure made first and its elements put in later, from the front.
:- pred late(+list(int), -list(int)).
late([], []).
late([X | T], L) :- L = [Y | S], late(T, S), Y = X, L = [Y | S].

% An element of L and a list in which it is replaced by its double.
:- pred twice(+list(int), -int, -list(int)).
twice(L, X, R) :- listkit::split(A, [X | B], L), listkit::append(A, [X + X | B], R).

% The elements of L in a tree of any shape, and back.
:- pred grow(+list(int), -tree).
grow([], leaf).
grow(L, node(S, X, T)) :- listkit::split(A, [X | B], L), grow(A, S), grow(B, T).
:- pred flat(+tree, -list(int)).
flat(leaf, []).
flat(node(S, X, T), L) :- flat(S, A), flat(T, B), listkit::append(A, [X | B], L).

% Negated calls and aggregates over lists: searches within the search.
:- pred lacks(+list(int), -int).
lacks(L, X) :- member(X, {1, 2, 3, 4, 5, 6}), nrev(L, R), not listkit::elem(X, R).
:- pred sorted(+list(int), -list(int)).
sorted(L, S) :- listkit::permutation(L, S), not falls(S).
:- pred falls(+list(int)).
falls(L) :- listkit::split(_, [X, Y | _], L), X > Y.
:- pred ways(+list(int), -int).
ways(L, N) :- nrev(L, R), N = count{A, B | twice(R, A, B)}.

% Adds one N times to an integer that no cell holds: each step makes a value and nothing else.
:- pred spin(+int, +int, -int).
spin(0, X, X).
spin(N, X, R) :- N > 0, spin(N - 1, X + 1, R).

:- pred upto(+int, +int, -int).
upto(L, H, L) :- L =< H.
upto(L, H, X) :- L < H, upto(L + 1, H, X).

:- ext out : ch(set(list(int))).
:- ext one : ch(list(int)).
"#;

/// The program asked the query, compiled.
fn asked(query: &str) -> Arc<Code> {
    let (mut prog, _) =
        load_query(LISTS, Syntax::Kl1, None, query).unwrap_or_else(|d| panic!("{query}: {d:?}"));
    elaborate(&mut prog).unwrap_or_else(|e| panic!("{query}: {e:?}"));
    streamlog_pim::load(&prog).unwrap_or_else(|e| panic!("{query}: {e}"))
}

/// The answers, at most `limit`, of a search that runs `steps` steps at a time, and the largest
/// size it had between two of them.
fn answers(code: &Arc<Code>, collect: Option<usize>, steps: u32, limit: usize) -> (Vec<Vec<Term>>, usize) {
    let mut search = Answers::collecting(code.clone(), collect).unwrap();
    let (mut found, mut largest) = (Vec::new(), 0);
    while found.len() < limit {
        let next = search.next(steps);
        largest = largest.max(search.size());
        match next {
            Next::Answer(values) => found.push(values),
            Next::Exhausted => break,
            Next::Paused => {}
        }
    }
    (found, largest)
}

/// The reversal of `n` elements makes n²/2 calls, each with a frame of two cells, and needs the
/// frames of two lists and of the n calls that wait: the largest size with the usual limit is that
/// limit, however long the list is, while the search that keeps its frames grows with the square.
#[test]
fn a_long_deterministic_search_stays_within_a_bounded_memory() {
    let limit = 4 * Config::default().collect.unwrap();
    let mut kept = Vec::new();
    for n in [300, 600, 1200] {
        let code = asked(&format!("down({n}, L), nrev(L, R), nrev(R, S), L = S, listkit::length(S, N)"));
        let (all, most) = answers(&code, None, 1000, 2);
        let (found, largest) = answers(&code, Config::default().collect, 1000, 2);
        assert!(found == all && found.len() == 1, "{n}: {} answers", found.len());
        assert!(largest < limit + limit / 4, "{n}: grew to {largest}, limit {limit}");
        kept.push(most);
    }
    // The comparison has teeth: the same search without giving back holds millions.
    assert!(kept[2] > 10 * limit && kept[2] > 3 * kept[1], "{kept:?}");
}

#[test]
fn a_choice_point_below_the_search_does_not_keep_its_frames() {
    // The second element stays open below the reversals: what the rest of the query refers to is
    // kept, the frames above are not.
    let code =
        asked("(L : list(int)) = [7], listkit::elem(X, [1, 2]), down(800, D), nrev(D, R), nrev(R, S), S = D");
    let limit = 4 * Config::default().collect.unwrap();
    let (found, largest) = answers(&code, Config::default().collect, 1000, 3);
    assert_eq!(found.len(), 2, "one answer for each element");
    assert!(found[0][1] == Term::int(1) && found[1][1] == Term::int(2), "in their order");
    assert!(largest < limit + limit / 4, "grew to {largest}, limit {limit}");
}

/// Values that no cell holds stand in a table of the store. It counts for the size of a search, so a recursion
/// that makes nothing but values gives them back as well.
#[test]
fn a_search_that_makes_only_values_stays_within_a_bounded_memory() {
    let limit = 4 * Config::default().collect.unwrap();
    let n = 3 * limit;
    let code = asked(&format!("spin({n}, 1000000000000000000000000000000, X)"));
    let (all, most) = answers(&code, None, 1000, 2);
    let (found, largest) = answers(&code, Config::default().collect, 1000, 2);
    assert!(found == all && found.len() == 1, "{} answers", found.len());
    assert!(largest < limit + limit / 4, "grew to {largest}, limit {limit}");
    assert!(most > n, "without giving back it holds every value: {most}");
}

/// What an alternative has made goes with it, without a collection. (A pause at a call leaves its arguments in the store:
/// here three cells in a thousand steps.)
#[test]
fn an_alternative_that_fails_leaves_no_value_behind() {
    let n = 100_000;
    let query = format!("listkit::elem(Y, [1, 2]), upto(1, {n}, X), X + 1000000000000000000000000000000 < Y");
    let (found, largest) = answers(&asked(&query), None, 1000, 1);
    assert!(found.is_empty());
    assert!(largest < n / 50, "{largest}");
}

/// A query made of calls that enumerate, build lists from either end, take them apart, and search
/// within the search. Each call reads a list an earlier one made.
fn query(rng: &mut Rng) -> String {
    let n = 2 + rng.below(3);
    let mut goals = vec![format!("down({n}, L0)")];
    for i in 1..=2 + rng.below(3) {
        let from = format!("L{}", rng.below(i));
        goals.push(match rng.below(8) {
            0 => format!("nrev({from}, L{i})"),
            1 => format!("listkit::permutation({from}, L{i})"),
            2 => format!("late({from}, L{i})"),
            3 => format!("twice({from}, X{i}, L{i})"),
            4 => format!("listkit::split(L{i}, M{i}, {from})"),
            5 => format!("lacks({from}, X{i}), L{i} = [X{i} | {from}]"),
            6 => format!("ways({from}, X{i}), listkit::append({from}, [X{i}], L{i})"),
            _ => format!("listkit::take(4, {from}, K{i}), grow(K{i}, T{i}), flat(T{i}, L{i})"),
        });
    }
    goals.join(", ")
}

#[test]
fn collections_at_every_step_change_no_answer_and_no_order() {
    let knob = |name: &str| std::env::var(name).ok().and_then(|s| s.parse::<u64>().ok());
    let (runs, first) =
        (knob("STREAMLOG_PROPERTY_RUNS").unwrap_or(150), knob("STREAMLOG_PROPERTY_FIRST").unwrap_or(0));
    let (mut compared, mut smaller) = (0, 0);
    for seed in first..first + runs {
        let q = query(&mut Rng::new(seed));
        let code = asked(&q);
        let limit = 100;
        let (kept, most) = answers(&code, None, 1, limit);
        for (collect, steps) in [(Some(0), 7), (Some(0), 1 << 20), (Some(1), 1), (Some(20), 50)] {
            let (found, largest) = answers(&code, collect, steps, limit);
            assert!(found == kept, "seed {seed}, {collect:?}, {steps} steps at a time: {q}");
            smaller += usize::from(largest < most);
        }
        compared += kept.len();
    }
    println!("{compared} answers of {runs} queries; {smaller} searches were smaller");
    assert!(runs < 100 || (compared > 1000 && smaller > runs as usize), "{compared}, {smaller}");
}

/// Near the beginning of the store, a frame of which only later slots are still read has a base below
/// zero once it has moved: here `Z` and `R`, behind twelve variables that nothing reads any more, in
/// terms that are bound, checked for occurrences and compared while both are open.
#[test]
fn a_frame_may_begin_below_the_store() {
    let unused: String = (0..12).map(|i| format!("V{i} = {i}, ")).collect();
    let more = format!(
        "{LISTS}
:- pred low(+int).
low(N) :- N > 0, {unused}W = [Z | R], U = [W, [Z]], U = [[Z | R], [Z]], member([Z | R], {{[1, 2]}}), U = [[1, 2], [1]], W = [1, 2].
"
    );
    let (mut prog, _) = load_query(&more, Syntax::Kl1, None, "low(3)").unwrap_or_else(|d| panic!("{d:?}"));
    elaborate(&mut prog).unwrap_or_else(|e| panic!("{e:?}"));
    let code = streamlog_pim::load(&prog).unwrap();
    for collect in [None, Some(0)] {
        assert_eq!(answers(&code, collect, 1, 2).0.len(), 1, "{collect:?}");
    }
}

/// Terms of the code with many nodes, each of which many cells refer to, in several frames: the
/// walk over them begins to remember where it has been, by term and frame. And a frame of many
/// slots of which a term reads the first and the last, so that all between them must stay.
#[test]
fn large_terms_and_wide_frames_come_through_a_collection() {
    let list = |x: &str, n: usize| vec![x; n].join(", ");
    let unused: String = (0..200).map(|i| format!("V{i} = X, ")).collect();
    let more = format!(
        "{LISTS}
:- pred wide(+int, -list(int)).
wide(X, [{}]).
:- pred copies(+int, +'a, -list('a)).
copies(0, _, []).
copies(N, W, [W | T]) :- N > 0, copies(N - 1, W, T).
:- pred many(+list(int), -list(list(list(int)))).
many([], []).
many([X | T], [L | R]) :- wide(X, W), copies(30, W, L), many(T, R).
:- pred far(+int, -list(int)).
far(X, R) :- Y = X, {unused}Z = X + 1, R = [Y, Z].
:- pred each(+list(int), -list(list(int))).
each([], []).
each([X | T], [R | S]) :- far(X, R), each(T, S).
",
        list("X", 100)
    );
    let query = "down(8, D), each(D, F), many(D, L), nrev(D, E)";
    let (mut prog, _) = load_query(&more, Syntax::Kl1, None, query).unwrap_or_else(|d| panic!("{d:?}"));
    elaborate(&mut prog).unwrap_or_else(|e| panic!("{e:?}"));
    let code = streamlog_pim::load(&prog).unwrap();
    let (kept, _) = answers(&code, None, 1000, 2);
    assert_eq!(kept.len(), 1);
    for collect in [0, 1, 100] {
        assert!(answers(&code, Some(collect), 1000, 2).0 == kept, "collect {collect}");
    }
}

fn load(src: &str) -> Arc<Code> {
    let mut prog = load_kl1(src).unwrap_or_else(|ds| panic!("{ds:?}\n{src}"));
    elaborate(&mut prog).unwrap_or_else(|es| panic!("{es:?}\n{src}"));
    streamlog_pim::load(&prog).unwrap_or_else(|e| panic!("{e}"))
}

/// What a run sends, and the parts of its searches that idle workers took over.
fn sent(code: &Arc<Code>, config: Config) -> (Vec<Term>, u64) {
    let machine = Machine::start(code.clone(), config);
    let mut sent = Vec::new();
    loop {
        match machine.next_event(Duration::from_secs(60)) {
            Some(Event::Label(Label::Out(_, v))) => sent.push(v),
            Some(Event::Halt(Outcome::Completed)) => return (sent, machine.splits()),
            other => panic!("{other:?} after {} values", sent.len()),
        }
    }
}

/// Parts of a search handed to other workers, each of which collects on its own, below and above
/// the cells it was given: the set of `all` and the first answer of `once` are those of the search
/// on one worker that keeps its frames.
#[test]
fn parts_of_a_search_collect_for_themselves() {
    let code = load(&format!(
        "{LISTS}
:- proc first(+list(int)).
first(L) :- once last(L, R), one ! R.
:- pred last(+list(int), -list(int)).
last(L, R) :- listkit::permutation(L, P), nrev(P, R), late(R, S), R = S, sorted(P, P).
main :- once down(5, L), S = all(R : again(L, R)), out ! S, first(L).
:- pred again(+list(int), -list(int)).
again(L, R) :- listkit::permutation(L, P), nrev(P, S), twice(S, X, R), X > 2.
"
    ));
    let (alone, _) = sent(&code, Config { workers: 1, collect: None, ..Config::default() });
    let Some(Term::Set(all)) = alone.first() else { panic!("{alone:?}") };
    assert!(all.len() == 360 && alone.len() == 2, "{}", all.len());
    let mut parts = 0;
    for (workers, quantum, collect) in [(4, 1, 0), (4, 7, 0), (8, 64, 0), (4, 1, 1), (8, 16, 5), (16, 256, 0)]
    {
        for _ in 0..5 {
            let config = Config { workers, quantum, collect: Some(collect), ..Config::default() };
            let (found, splits) = sent(&code, config);
            assert!(found == alone, "{workers} workers, quantum {quantum}, collect {collect}");
            parts += splits;
        }
    }
    println!("{parts} parts handed over");
}
