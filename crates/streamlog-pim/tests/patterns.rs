//! Patterns in the bodies of clauses (`streamlog_pim::code::Pattern`): a variable that occurs for the
//! first time where a term is taken apart takes what stands there without a check. So the compiler
//! must know what is a first occurrence, in the order in which the body runs, and such a binding must
//! be undone like any other when the search goes back.

use std::sync::Arc;
use std::time::Duration;
use streamlog_core::Label;
use streamlog_pim::code::{CGoal, Code, Part, PredBody};
use streamlog_pim::{Config, Event, Machine};

const TERMS: &str = "
    :- data t = empty | leaf(int) | two(int, int) | node(t, t).
    :- ext out : ch(set(t)).
";

fn load(src: &str) -> Arc<Code> {
    let mut prog = streamlog_syntax::load_kl1(src).unwrap_or_else(|d| panic!("{d:?}"));
    streamlog_check::elaborate(&mut prog).unwrap_or_else(|e| panic!("{e:?}"));
    streamlog_pim::load(&prog).unwrap()
}

/// All answers of `p`, with several workers and collections, and after a term was taken apart in
/// the only clause that fits as well as in one of several.
fn answers(preds: &str, what: &str, expected: &str) {
    let code = load(&format!("{TERMS}{preds}\nmain :- S = all(X : p(X)), out ! S."));
    for (workers, quantum, collect) in [(1, 256, None), (1, 1, Some(0)), (4, 1, None), (4, 1, Some(0))] {
        let machine = Machine::start(code.clone(), Config { collect, workers, quantum, ..Config::default() });
        match machine.next_event(Duration::from_secs(20)) {
            Some(Event::Label(Label::Out(_, v))) => {
                assert_eq!(v.to_string(), expected, "{what}, {workers} workers, collect {collect:?}")
            }
            other => panic!("{what}: {other:?}"),
        }
    }
}

#[test]
fn a_variable_that_a_call_has_bound_is_compared() {
    answers(
        "
        :- pred q(-int).
        q(1).
        q(2).
        :- pred same(+t, -int).
        same(T, X) :- q(X), T = two(X, _).
        :- pred p(-t).
        p(leaf(X)) :- same(two(2, 7), X).
        ",
        "bound by a call before",
        "{leaf(2)}",
    );
    answers(
        "
        :- pred q(-int).
        q(1).
        q(2).
        :- pred made(+int, +int, -int).
        made(A, B, X) :- q(X), T = two(A, B), T = two(X, Y), Y > X.
        :- pred p(-t).
        p(leaf(X)) :- made(2, 7, X).
        p(leaf(X)) :- made(1, 0, X).
        ",
        "bound by a call before, a term made here",
        "{leaf(2)}",
    );
}

/// The same with variables that occur in the body only, which are the ones the compiler looks at.
#[test]
fn a_local_variable_that_was_read_before_is_compared() {
    answers(
        "
        :- pred q(-int).
        q(1).
        q(2).
        :- pred has(+t, -int).
        has(T, Y) :- q(X), T = two(X, Y).
        :- pred p(-t).
        p(leaf(Y)) :- has(two(2, 7), Y).
        p(leaf(Y)) :- has(two(3, 8), Y).
        ",
        "read by a call before",
        "{leaf(7)}",
    );
    answers(
        "
        :- pred q(-int).
        q(1).
        q(2).
        :- pred counted(+t, -int).
        counted(T, Y) :- N = count{X | q(X)}, T = two(N, Y).
        :- pred p(-t).
        p(leaf(Y)) :- counted(two(2, 7), Y).
        p(leaf(Y)) :- counted(two(3, 8), Y).
        ",
        "the result of an aggregate",
        "{leaf(7)}",
    );
    answers(
        "
        :- pred apart(+t, +t, -int).
        apart(S, T, Y) :- S = two(X, _), T = two(X, Y).
        :- pred p(-t).
        p(leaf(Y)) :- apart(two(2, 7), two(2, 8), Y).
        p(leaf(Y)) :- apart(two(2, 7), two(3, 9), Y).
        ",
        "read by a pattern before",
        "{leaf(8)}",
    );
}

/// A term that was put together by the same clause at an earlier call is not the one of this call.
#[test]
fn the_same_pattern_of_an_earlier_call_is_taken_apart() {
    answers(
        "
        :- pred step(+int, +t, -int).
        step(0, S, X) :- S = two(X, _).
        step(N, S, X) :- N > 0, S = two(K, L), W = two(K, L), step(N - 1, W, X).
        :- pred p(-t).
        p(leaf(X)) :- step(3, two(4, 9), X).
        ",
        "a term handed down",
        "{leaf(4)}",
    );
}

/// In the head the constructor chooses the clauses; further on in the body the pattern has to see that
/// the term has another one with as many arguments.
#[test]
fn another_constructor_does_not_fit() {
    answers(
        "
        :- data side = left(int) | right(int).
        :- pred q(-side).
        q(left(1)).
        q(right(2)).
        q(left(3)).
        :- pred p(-t).
        p(leaf(X)) :- q(S), S = left(X).
        p(two(X, 0)) :- q(S), q(T), S = left(X), T = right(X).
        ",
        "constructors with one argument each",
        "{leaf(1),leaf(3)}",
    );
}

/// A new variable that takes an unbound one is that variable from then on, whichever of the two is
/// the older. Every variable is ground at the end of a body, by equations that would find the
/// difference too, so what shows it is that a search fails before a call that never ends.
#[test]
fn a_new_variable_shares_the_unbound_one_that_it_takes() {
    for (what, first, second, end) in [
        (
            "the new variable is the younger",
            "T = two(A, B), T = two(C, D)",
            "A = 1, B = 2, C = 5",
            "T = two(A, B), T = two(C, D)",
        ),
        (
            "the unbound one is bound through the new one",
            "T = two(A, B), T = two(C, D)",
            "C = 1, D = 2, A = 5",
            "T = two(C, D), T = two(A, B)",
        ),
        (
            "the new variable is the older",
            "U = two(C, D), T = two(A, B), T = U",
            "A = 1, B = 2, C = 5",
            "T = two(A, B), T = U, U = two(C, D)",
        ),
    ] {
        answers(
            &format!(
                "
                :- pred forever(+int, -int).
                forever(N, X) :- forever(N, X).
                :- pred stuck(-int).
                stuck(X) :- {first}, {second}, forever(1, X), {end}.
                :- pred p(-t).
                p(leaf(X)) :- stuck(X).
                p(leaf(1)).
                "
            ),
            what,
            "{leaf(1)}",
        );
    }
}

/// An output pattern is put together, with a check whether the variable occurs in it, and found to
/// be the same term when its equation comes again at the end of the body.
#[test]
fn an_output_pattern_is_put_together() {
    answers(
        "
        :- pred up(+int, -list(int)).
        up(N, [N]) :- N >= 3.
        up(N, [N | T]) :- N < 3, up(N + 1, T).
        :- pred sum(+list(int), -int).
        sum([], 0).
        sum([H | T], X) :- sum(T, S), X = H + S.
        :- pred p(-t).
        p(leaf(S)) :- up(0, L), sum(L, S).
        p(two(H, S)) :- up(1, L), L = [H | T], sum(T, S), L = [H | T].
        ",
        "output patterns",
        "{leaf(6),two(1,5)}",
    );
}

#[test]
fn a_variable_that_occurs_twice_in_a_pattern_is_compared() {
    answers(
        "
        :- pred twice(+t, -int).
        twice(two(X, X), X).
        twice(node(two(X, Y), two(Y, X)), Y).
        :- pred p(-t).
        p(leaf(X)) :- twice(two(3, 3), X).
        p(leaf(X)) :- twice(two(3, 4), X).
        p(leaf(X)) :- A = 5, B = 6, twice(node(two(A, B), two(B, A)), X).
        p(leaf(X)) :- A = 7, B = 8, twice(node(two(A, B), two(A, B)), X).
        ",
        "twice in a pattern",
        "{leaf(3),leaf(6)}",
    );
}

/// The term is a term of the code in the first alternative, and a value of a set in the others:
/// the parts of the first must be unbound again when the others are taken apart.
#[test]
fn what_a_pattern_has_bound_is_undone_with_its_alternative() {
    answers(
        "
        :- pred source(+int, -t).
        source(N, two(N, M)) :- M = N + 1.
        source(_, T) :- member(T, {two(3, 4), two(5, 6), leaf(9)}).
        :- pred sum(+int, -int).
        sum(N, S) :- source(N, T), T = two(A, B), S = A + B.
        :- pred p(-t).
        p(leaf(S)) :- sum(1, S).
        ",
        "undone with the alternative",
        "{leaf(3),leaf(7),leaf(11)}",
    );
}

/// A part that is still unbound: the variable of the pattern and it are one, whichever is older.
#[test]
fn a_part_that_is_unbound_is_shared() {
    answers(
        "
        :- pred late(-int, -int).
        late(X, Y) :- T = node(C, D), T = node(A, B), C = leaf(4), D = leaf(5),
                      T = node(C, D), T = node(A, B), A = leaf(X), B = leaf(Y).
        :- pred p(-t).
        p(two(X, Y)) :- late(X, Y).
        ",
        "unbound parts",
        "{two(4,5)}",
    );
}

/// The parts of the first equation of the clauses of `p`.
fn parts(preds: &str) -> Vec<Vec<bool>> {
    let code = load(&format!("{TERMS}{preds}\nmain :- S = all(X : p(X)), out ! S."));
    let pred = code.preds.iter().find(|p| p.name.as_str() == "take").expect("`take`");
    let PredBody::Clauses(clauses) = &pred.body else { panic!("clauses") };
    let first = |part: &Part| matches!(part, Part::First(_));
    let of = |goal| match code.goal(goal) {
        CGoal::Unify(_, _, _, Some(pattern)) => pattern.parts.iter().map(first).collect(),
        other => panic!("{other:?}"),
    };
    clauses.iter().map(|c| of(c.body)).collect()
}

/// That the compiler finds the first occurrences at all: the rest would be right without them.
#[test]
fn the_variables_of_a_head_are_first_occurrences() {
    let found = parts(
        "
        :- pred take(+t, -int).
        take(two(X, Y), Z) :- Z = X + Y.
        take(leaf(X), X).
        take(node(leaf(X), _), X).
        take(empty, 0).
        :- pred p(-t).
        p(leaf(X)) :- take(empty, X).
        ",
    );
    assert_eq!(found, [vec![true, true], vec![true], vec![false, true], vec![]]);
}
