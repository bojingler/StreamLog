//! Queries asked of a program (`streamlog query`): the answers of the pure engine, one at a
//! time, are those of the reference traversal (§3.4, Lemma 6), in the same order and with the
//! same multiplicity.

use std::sync::Arc;
use streamlog_core::{Action, Proc, Program, Supply, Term, Var};
use streamlog_pim::{Answers, Next};
use streamlog_psi::search::Traversal;
use streamlog_syntax::{Syntax, load_query};

const KL1: &str = r#"
:- include(listkit).
:- include(numkit).
:- include(mapkit).
:- data person = ann | bob | cid | dot.
:- table parent(-person, -person) = {(ann, bob), (bob, cid), (bob, dot)}.
:- pred ancestor(-person, -person).
ancestor(X, Y) :- parent(X, Y).
ancestor(X, Y) :- parent(X, Z), ancestor(Z, Y).
:- ext out : ch(int).
main :- out ! 1.
"#;

const FORMAL: &str = r#"
include listkit
data person = ann | bob | cid | dot
table parent : −person × −person rows (ann, bob), (bob, cid), (bob, dot)
pred ancestor : −person × −person
ancestor(x, y) :- parent(x, y) . 0
ancestor(x, y) :- (∃z:person) parent(x, z) . ancestor(z, y) . 0
"#;

/// The program asked the query, elaborated, and the names of the query's variables.
fn asked(src: &str, syntax: Syntax, query: &str) -> (Program, Vec<String>) {
    let (mut prog, vars) = load_query(src, syntax, None, query).unwrap_or_else(|d| panic!("{query}: {d:?}"));
    streamlog_check::elaborate(&mut prog).unwrap_or_else(|e| panic!("{query}: {e:?}"));
    (prog, vars)
}

/// The answers of the pure engine, at most `limit` of them, which are the same when it gives back
/// the frames it cannot reach before every step.
fn engine(prog: &Program, limit: usize) -> Vec<Vec<Term>> {
    let code = streamlog_pim::load(prog).unwrap();
    let answers = up_to(limit, Answers::new(Arc::clone(&code)).unwrap());
    assert_eq!(answers, up_to(limit, Answers::collecting(code, Some(0)).unwrap()));
    answers
}

fn up_to(limit: usize, mut answers: Answers) -> Vec<Vec<Term>> {
    let mut out = Vec::new();
    while out.len() < limit {
        match answers.next(1 << 20) {
            Next::Answer(values) => out.push(values),
            Next::Exhausted => break,
            Next::Paused => {}
        }
    }
    out
}

/// The answers of the reference traversal of the query that the initial process asks.
fn reference(prog: &Program, limit: usize) -> Vec<Vec<Term>> {
    let mut vars: Vec<Var> = Vec::new();
    let mut p = &prog.main;
    let q = loop {
        match p {
            Proc::Exists(x, _, rest) => {
                vars.push(x.clone());
                p = rest;
            }
            Proc::Act(Action::Once(q), _) => break q.clone(),
            other => panic!("not a query: {other:?}"),
        }
    };
    let mut t = Traversal::start(&q, Supply(prog.next_id));
    while t.yielded.len() < limit && t.advance(prog).unwrap() {}
    t.yielded
        .iter()
        .map(|eta| {
            vars.iter().map(|x| eta.iter().find(|(y, _)| y == x).expect("a value").1.clone()).collect()
        })
        .collect()
}

#[test]
fn the_answers_are_those_of_the_reference_traversal_in_order() {
    let cases: &[(&str, Syntax, &str)] = &[
        (KL1, Syntax::Kl1, "ancestor(ann, Y)"),
        (KL1, Syntax::Kl1, "ancestor(X, Y)"),
        (KL1, Syntax::Kl1, "listkit::split(X, Y, [1, 2, 3, 4])"),
        (KL1, Syntax::Kl1, "listkit::permutation([1, 2, 3], P)"),
        (KL1, Syntax::Kl1, "listkit::select(X, [3, 1, 2, 1], R)"),
        (KL1, Syntax::Kl1, "listkit::elem(X, [2, 1, 2])"),
        (KL1, Syntax::Kl1, "listkit::elem(2, [1, 2, 2])"),
        (KL1, Syntax::Kl1, "numkit::between(1, 9, X), numkit::odd(X), X * X > 10"),
        (KL1, Syntax::Kl1, "mapkit::get(1, {pair(1, \"a\"), pair(1, \"b\"), pair(2, \"c\")}, V)"),
        (KL1, Syntax::Kl1, "listkit::msort([cid, ann, bob, ann], S), listkit::length(S, N)"),
        (KL1, Syntax::Kl1, "ancestor(X, X)"),
        (FORMAL, Syntax::Formal, "ancestor(x, dot)"),
        (FORMAL, Syntax::Formal, "listkit::split(xs, ys, [1, 2]) . listkit::length(xs, n)"),
    ];
    for (src, syntax, query) in cases {
        let (prog, _) = asked(src, *syntax, query);
        let mine = engine(&prog, 1000);
        let theirs = reference(&prog, 1000);
        assert_eq!(mine, theirs, "{query}");
    }
}

#[test]
fn an_enumeration_without_end_gives_its_answers_one_at_a_time() {
    let (prog, vars) = asked(KL1, Syntax::Kl1, "numkit::between(1, 1000000000000, X), numkit::even(X)");
    assert_eq!(vars, ["X"]);
    let first: Vec<Vec<Term>> = engine(&prog, 3);
    assert_eq!(first, reference(&prog, 3));
    assert_eq!(first.len(), 3);
}

#[test]
fn a_deterministic_query_leaves_no_alternative_after_its_answer() {
    let (prog, vars) = asked(KL1, Syntax::Kl1, "listkit::append([1], [2, 3], X).");
    assert_eq!(vars, ["X"]);
    let code = streamlog_pim::load(&prog).unwrap();
    let mut answers = Answers::new(code).unwrap();
    assert!(matches!(answers.next(1 << 20), Next::Answer(_)));
    assert!(!answers.more(), "a search deterministic by its first equations leaves no choice point");
    assert_eq!(answers.next(1 << 20), Next::Exhausted);
    // A query with alternatives says so.
    let (prog, _) = asked(KL1, Syntax::Kl1, "ancestor(ann, Y)");
    let mut answers = Answers::new(streamlog_pim::load(&prog).unwrap()).unwrap();
    assert!(matches!(answers.next(1 << 20), Next::Answer(_)));
    assert!(answers.more());
}

#[test]
fn a_query_without_variables_answers_yes_as_often_as_it_succeeds() {
    let (prog, vars) = asked(KL1, Syntax::Kl1, "listkit::elem(2, [2, 1, 2])");
    assert!(vars.is_empty());
    assert_eq!(engine(&prog, 10).len(), 2);
    let (prog, _) = asked(KL1, Syntax::Kl1, "ancestor(cid, ann)");
    assert!(engine(&prog, 10).is_empty());
}

#[test]
fn a_query_is_checked_as_a_clause_is() {
    let refused = |src: &str, syntax: Syntax, query: &str, why: &str| {
        let error = match load_query(src, syntax, None, query) {
            Err(d) => format!("{d:?}"),
            Ok((mut prog, _)) => match streamlog_check::elaborate(&mut prog) {
                Err(e) => format!("{e:?}"),
                Ok(()) => panic!("{query} was accepted"),
            },
        };
        assert!(error.contains(why), "{query}: {error}");
    };
    // Not well-moded: an input of `append` is not ground.
    refused(KL1, Syntax::Kl1, "listkit::append(X, [1], [1, 2])", "not known to be ground");
    // A predicate of a module the program does not include.
    refused(FORMAL, Syntax::Formal, "numkit::between(1, 3, x)", "include numkit");
    // A procedure is no predicate.
    refused(":- proc p(+int). p(_) :- true.", Syntax::Kl1, "p(1)", "is a procedure");
    // An open type, and an open instance.
    refused(KL1, Syntax::Kl1, "listkit::append(X, Y, Z)", "as in `(X : list(int))`");
    refused(KL1, Syntax::Kl1, "listkit::length([], N)", "open instance");
    // Text after the query.
    refused(KL1, Syntax::Kl1, "ancestor(X, Y) ancestor", "expected the end of the query");
    refused(KL1, Syntax::Kl1, "  ", "the query is empty");
    // A diagnostic about the query names it.
    let d = load_query(KL1, Syntax::Kl1, None, "ancestor(X,").unwrap_err();
    assert_eq!(d[0].file.as_deref(), Some(streamlog_syntax::QUERY_FILE), "{d:?}");
}

#[test]
fn the_generated_predicate_takes_a_name_the_program_leaves_free() {
    let src = "
        :- pred query(-int).
        query(1).
        :- pred query_1(-int).
        query_1(2).
    ";
    let (prog, _) = asked(src, Syntax::Kl1, "query(X), query_1(Y)");
    assert!(
        prog.preds.keys().any(|p| p.as_str() == "query_2"),
        "{:?}",
        prog.preds.keys().collect::<Vec<_>>()
    );
    assert_eq!(engine(&prog, 10), vec![vec![Term::int(1), Term::int(2)]]);
}
