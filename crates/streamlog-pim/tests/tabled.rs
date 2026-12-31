//! `tabled all` and `@gpu all` with constants in the query: they select the rows by the codes that
//! the evaluation at load gave them, or by the order of an instance's rows, where `all` searches.
//! The three must give the same set (specification §4.3, Theorem 4), whichever arguments are known.

use std::sync::Arc;
use std::time::Duration;
use streamlog_core::{Label, Outcome, Program};
use streamlog_pim::code::Code;
use streamlog_pim::{Config, Event, Machine};

/// A table with a column of rationals, some written as whole numbers, one of numbers and one of a
/// data type; what is derived from it; and a relation given to a predicate.
const RELATIONS: &str = "
    :- data t = a | b | c | nowhere.
    :- data line = line(rat, int, t).
    :- data what = asked(int, set(line)).
    :- ext out : ch(what).
    :- table w(-rat, -int, -t) = {
        (3/2, 1, a), (1, 2, b), (1/2, 3, c), (2, 4, a), (0, 5, b), (-1, 6, c), (5/4, 2, a),
        (1, 9, a), (1, 2, a), (1, 2, c), (3/2, 2, b), (-7/3, 2, c), (1, -4, b), (2, 2, c)}.
    :- pred d(-rat, -int, -t).
    d(X, N, T) :- w(X, N, T).
    d(X, N, c) :- w(X, N, a), w(X, _, b).
    :- pred g(+set(line), -rat, -int, -t).
    g(S, X, N, T) :- member(line(X, N, T), S).
    g(S, X, N, c) :- member(line(X, N, a), S), member(line(X, _, b), S).
";

/// What may stand in each place: nothing known, constants that occur, one that occurs elsewhere
/// only, and one that no row has.
const PLACES: [&[&str]; 3] = [
    &["X", "1", "3/2", "-7/3", "0", "7/9"],
    &["N", "2", "9", "-4", "77", "5000000000"],
    &["T", "a", "c", "nowhere"],
];

fn program() -> (Program, usize) {
    let mut src = String::from(RELATIONS);
    let mut main = Vec::new();
    for x in PLACES[0] {
        for n in PLACES[1] {
            for t in PLACES[2] {
                let k = main.len();
                let args = format!("{x}, {n}, {t}");
                src += &format!(
                    "    :- proc ask{k}(+set(line)).
    ask{k}(R) :-
        A = all(line({args}) : d({args})), B = tabled all(line({args}) : d({args})),
        C = @gpu all(line({args}) : d({args})), D = tabled all(line({args}) : g(R, {args})),
        E = @gpu all(line({args}) : g(R, {args})),
        out ! asked(1, A), out ! asked(2, B), out ! asked(3, C), out ! asked(4, D), out ! asked(5, E).\n"
                );
                main.push(format!("ask{k}(R)"));
            }
        }
    }
    src += &format!("    main :- R = all(line(X, N, T) : w(X, N, T)), {}.\n", main.join(", "));
    let mut prog = streamlog_syntax::load_kl1(&src).unwrap_or_else(|d| panic!("{d:?}"));
    streamlog_check::elaborate(&mut prog).unwrap_or_else(|e| panic!("{e:?}"));
    (prog, main.len())
}

/// Every question is answered five times, by `all` first; the answers must be the same.
fn compared(code: Arc<Code>, questions: usize, what: &str) {
    let machine = Machine::start(code, Config { workers: 2, ..Config::default() });
    let mut answers = Vec::new();
    loop {
        match machine.next_event(Duration::from_secs(60)) {
            Some(Event::Label(Label::Out(_, v))) => answers.push(v.to_string()),
            Some(Event::Halt(Outcome::Completed)) => break,
            other => panic!("{what}: {other:?} after {} answers", answers.len()),
        }
    }
    assert_eq!(answers.len(), 5 * questions, "{what}");
    let (mut full, mut empty) = (0, 0);
    for (question, five) in answers.chunks(5).enumerate() {
        let rows = |k: usize| five[k].strip_prefix(&format!("asked({},", k + 1)).expect("in order");
        for k in 1..5 {
            assert_eq!(rows(k), rows(0), "{what}, question {question}, way {}", k + 1);
        }
        if rows(0).contains("line") { full += 1 } else { empty += 1 }
    }
    assert!(full > 20 && empty > 20, "{full} questions with rows and {empty} without");
}

#[test]
fn constants_in_a_question_select_the_rows_that_have_them() {
    let (prog, questions) = program();
    compared(streamlog_pim::load(&prog).unwrap(), questions, "codes");
    // The extensions as rows of terms, as the CPU computes them for rules that no device takes.
    let rows = |rules: &streamlog_delta::datalog::Rules| {
        let terms = |rows: Vec<_>| streamlog_delta::Tuples::from_rows(rows);
        Ok(streamlog_delta::datalog::Evaluation {
            ext: streamlog_delta::datalog::naive(rules)?.into_iter().map(|(p, r)| (p, terms(r))).collect(),
            tables: rules.tables.iter().map(|(p, r)| (p.clone(), terms(r.to_rows()))).collect(),
            ..Default::default()
        })
    };
    compared(streamlog_pim::load_with(&prog, &rows).unwrap(), questions, "terms");
}
