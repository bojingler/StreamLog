//! Random data types and values of them (`streamlog_gen::values_program`) on both machines: the
//! parallel runtime sends what the reference machine sends, every third program with each state validated, and
//! the forms `tabled all` and `@gpu all` give what `all` gives wherever the checker takes them.
//!
//! The number of programs is `STREAMLOG_PROPERTY_RUNS` (default 150), from the seed
//! `STREAMLOG_PROPERTY_FIRST` (default 0) on.

use std::time::Duration;
use streamlog_check::elaborate;
use streamlog_core::{Label, Outcome, Program};
use streamlog_gen::{Rng, values_program};
use streamlog_pim::{Config, Event, Machine};
use streamlog_psi::{End, Fired, Machine as Psi, Schedule, Silent, State, run, validate};
use streamlog_syntax::load_kl1;

fn load(src: &str) -> Result<Program, String> {
    let mut prog = load_kl1(src).map_err(|ds| format!("{ds:?}"))?;
    elaborate(&mut prog).map_err(|es| es.iter().map(ToString::to_string).collect::<Vec<_>>().join("; "))?;
    Ok(prog)
}

fn on_pim(prog: &Program, workers: usize) -> Vec<Label> {
    let code = streamlog_pim::load(prog).unwrap_or_else(|e| panic!("{e}"));
    let machine = Machine::start(code, Config { workers, collect: Some(0), ..Config::default() });
    let mut trace = Vec::new();
    loop {
        match machine.next_event(Duration::from_secs(60)) {
            Some(Event::Label(l)) => trace.push(l),
            Some(Event::Halt(Outcome::Completed)) => return trace,
            other => panic!("{other:?} after {trace:?}"),
        }
    }
}

fn on_psi(prog: &Program, validated: bool) -> Vec<Label> {
    let machine = Psi::new(prog).unwrap_or_else(|e| panic!("{e}"));
    let mut state = machine.initial();
    let mut check = |s: &State, _: &Fired| if validated { validate(&machine, s) } else { Ok(()) };
    let (labels, end) = run(&machine, &mut state, &Schedule::RoundRobin, &mut Silent, 1_000_000, &mut check)
        .unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(end, End::Halted(Outcome::Completed));
    labels.into_iter().filter(|l| matches!(l, Label::Out(..) | Label::Err(_))).collect()
}

#[test]
fn programs_over_random_types_agree() {
    let knob = |name: &str| std::env::var(name).ok().and_then(|s| s.parse::<u64>().ok());
    let (runs, first) =
        (knob("STREAMLOG_PROPERTY_RUNS").unwrap_or(150), knob("STREAMLOG_PROPERTY_FIRST").unwrap_or(0));
    let (mut sent, mut bulk, mut recursive) = (0, 0, 0);
    for seed in first..first + runs {
        let src = values_program(&mut Rng::new(seed));
        let plain = src.replace("{all}", "all");
        let prog = load(&plain).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{plain}"));
        let expected = on_psi(&prog, seed % 3 == 0);
        assert_eq!(on_pim(&prog, 1 + (seed % 4) as usize), expected, "seed {seed}\n{plain}");
        // Every send of the program is reached: nothing stands behind a branch or a failure.
        let sends =
            plain.lines().filter(|l| !l.starts_with(":-")).map(|l| l.matches(" ! ").count()).sum::<usize>();
        let received = plain.matches(" ? ").count();
        assert_eq!(expected.len(), sends - received, "seed {seed}\n{plain}");
        sent += expected.len();
        // Each query by itself: one predicate that is no relation refuses the whole program.
        let queries = src.matches("{all}").count();
        for (k, form) in [(seed as usize % queries, "tabled all"), (seed as usize * 7 % queries, "@gpu all")]
        {
            let mut one = String::new();
            for (n, piece) in src.split("{all}").enumerate() {
                one.push_str(if n == 0 {
                    ""
                } else if n == k + 1 {
                    form
                } else {
                    "all"
                });
                one.push_str(piece);
            }
            match load(&one) {
                Ok(prog) => {
                    assert_eq!(on_pim(&prog, 2), expected, "seed {seed}, `{form}`\n{one}");
                    assert_eq!(on_psi(&prog, false), expected, "seed {seed}, `{form}` on PSI\n{one}");
                    bulk += 1;
                }
                Err(e) => {
                    assert!(e.contains("§3.6"), "seed {seed}: {e}\n{one}");
                    recursive += 1;
                }
            }
        }
    }
    println!("{runs} programs sent {sent} values; {bulk} bulk queries agree, {recursive} are refused");
    assert!(runs < 100 || (bulk > 0 && recursive > 0), "{bulk} bulk queries, {recursive} refused");
}

/// An integer in the range of `i64` stands in a cell as itself, and arithmetic and comparisons
/// of two such are made without a term. Here integers at the edges of that range and beyond it
/// come together from every place a value can come from: a term of the code, a list taken apart, an
/// element of a set, a message, and a calculation.
#[test]
fn integers_at_the_edges_of_a_word_agree() {
    let edges = "-9223372036854775809, -9223372036854775808, -9223372036854775807, -3, -1, 0, 1, 2, \
                 9223372036854775807, 9223372036854775808";
    let src = format!(
        ":- ext out : ch(set(pair(pair(int, int), list(int)))).
:- ext eq : ch(set(pair(string, int))).

:- pred pick(+list(int), -int).
pick([X | _], X).
pick([_ | T], X) :- pick(T, X).

:- pred calc(+int, +int, -list(int)).
calc(X, Y, Z) :- Z = [X + Y, X - Y, X * Y].
calc(X, Y, Z) :- Z = [X div Y, X mod Y].
calc(X, Y, [1]) :- X < Y.
calc(X, Y, [2]) :- X =< Y.
calc(X, Y, [3]) :- X == Y.
calc(X, Y, [4]) :- X \\== Y.
calc(X, Y, [5]) :- X = Y.
calc(X, Y, [6]) :- int::add(Y, 1, X).
calc(X, Y, [7]) :- int::add(X, 1, A), int::add(Y, 1, B), A = B.
calc(X, Y, [8]) :- int::add(X, 1, A), B = pair(Y, 0), B = pair(A, _).

:- pred same(+list(int), +set(int), +int, -string, -int).
same(L, _, _, \"list, calculation\", X) :- pick(L, X), X = X + 1 - 1.
same(L, _, _, \"calculation, list\", X) :- pick(L, X), X - 1 + 1 = X.
same(L, S, _, \"list, set\", X) :- pick(L, X), member(X, S).
same(L, S, _, \"set, list\", X) :- member(X, S), pick(L, X).
same(_, S, _, \"set, calculation\", X) :- member(X, S), member(X * 2 - X, S).
same(L, _, M, \"list, message\", M) :- pick(L, M).
same(L, _, M, \"calculation, message\", X) :- pick(L, X), int::sub(X, 1, M).
same(L, _, M, \"message, calculation\", X) :- pick(L, X), int::sub(X, 1, Y), M = Y.
same(_, S, M, \"message, set\", M) :- member(M, S).
same(_, _, M, \"message, code\", M) :- M = 9223372036854775807.
same(_, _, M, \"code, message\", M) :- -9223372036854775808 = M.
same(_, _, M, \"code, beyond\", M) :- 9223372036854775808 = M.

:- proc ask(+int, +list(int), +set(int)).
ask(M, L, S) :- R = all(pair(W, X) : same(L, S, M, W, X)), eq ! R.

:- proc each(+list(int), +list(int), +set(int), +ch(int)).
each([], _, _, _).
each([X | T], L, S, C) :- C ! X, C ? M, ask(M, L, S), each(T, L, S, C).

main :- L = [{edges}], S = {{{edges}}},
    R = all(pair(pair(X, Y), Z) : pick(L, X), pick(L, Y), calc(X, Y, Z)), out ! R,
    new C : ch(int, 1), each(L, L, S, C).
"
    );
    let prog = load(&src).unwrap_or_else(|e| panic!("{e}\n{src}"));
    let expected = on_psi(&prog, false);
    assert_eq!(on_pim(&prog, 1), expected);
    assert_eq!(on_pim(&prog, 3), expected);
    let Some(Label::Out(_, streamlog_core::Term::Set(all))) = expected.first() else {
        panic!("{expected:?}")
    };
    // Of 100 pairs each has its sums; 90 a quotient; 45 are less, 55 at most, 10 equal (told three
    // ways), 90 not; in 6 the first is one more than the second, and in 6 the other way round.
    assert_eq!(all.len(), 100 + 90 + 45 + 55 + 10 + 90 + 10 + 6 + 10 + 6);
}

/// The last call of a task whose output is a pattern with an open place: nobody reads the
/// output any more, but the call must still fail if the pattern does not fit. So the store cannot
/// start afresh for such a call as for others in this position.
#[test]
fn the_pattern_of_a_last_call_is_checked() {
    let program = |pattern: &str| {
        format!(
            ":- ext out : ch(int).
:- proc give(-pair(int, list(int))).
give(P) :- out ! 2, P = pair(2, [3, 4]).
main :- out ! 1, give({pattern}).
"
        )
    };
    for (pattern, fits) in [
        ("_", true),
        ("pair(2, _)", true),
        ("pair(_, [3 | _])", true),
        ("pair(_, [_, 4])", true),
        ("pair(1, _)", false),
        ("pair(_, [_, 5])", false),
        ("pair(_, [_])", false),
    ] {
        let src = program(pattern);
        let prog = load(&src).unwrap_or_else(|e| panic!("{e}\\n{src}"));
        let psi = Psi::new(&prog).unwrap_or_else(|e| panic!("{e}"));
        let (labels, end) =
            run(&psi, &mut psi.initial(), &Schedule::RoundRobin, &mut Silent, 10_000, &mut |s, _| {
                validate(&psi, s)
            })
            .unwrap_or_else(|e| panic!("{e}"));
        let expected: Vec<Label> =
            labels.into_iter().filter(|l| matches!(l, Label::Out(..) | Label::Err(_))).collect();
        assert_eq!(expected.len(), if fits { 2 } else { 3 }, "{pattern}: {expected:?}");
        let machine = Machine::start(streamlog_pim::load(&prog).unwrap(), Config::default());
        let mut trace = Vec::new();
        let outcome = loop {
            match machine.next_event(Duration::from_secs(60)) {
                Some(Event::Label(l)) => trace.push(l),
                Some(Event::Halt(outcome)) => break outcome,
                other => panic!("{pattern}: {other:?} after {trace:?}"),
            }
        };
        assert_eq!((trace, End::Halted(outcome)), (expected, end), "{pattern}");
    }
}
