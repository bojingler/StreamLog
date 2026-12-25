//! Queries asked of a program.

use streamlog_host::{Error, Found, Program, Syntax, Value};

const FAMILY: &str =
    ":- table parent(-string, -string) = {(\"ann\", \"bob\"), (\"bob\", \"cid\"), (\"cid\", \"dan\")}.
    :- pred ancestor(-string, -string).
    ancestor(X, Y) :- parent(X, Y).
    ancestor(X, Y) :- parent(X, Z), ancestor(Z, Y).
    :- pred count(-int).
    count(0).
    count(N) :- count(M), N = M + 1.
    :- pred parental(-string).
    parental(X) :- parent(X, _).
    :- pred last(+string, -string).
    last(X, Y) :- ancestor(X, Y), not parental(Y).
    :- pred below(+string, -int).
    below(X, N) :- N = count{Y | ancestor(X, Y)}.";

fn family() -> Program {
    Program::from_text(FAMILY, Syntax::Kl1).unwrap_or_else(|e| panic!("{e}"))
}

fn all(program: &Program, query: &str) -> Vec<String> {
    program.ask(query).unwrap_or_else(|e| panic!("{query}: {e}")).map(|a| a.to_string()).collect()
}

#[test]
fn answers_come_in_their_order() {
    let p = family();
    assert_eq!(all(&p, "ancestor(\"bob\", X)"), ["X = \"cid\"", "X = \"dan\""]);
    assert_eq!(all(&p, "parent(X, Y), X = \"ann\""), ["X = \"ann\", Y = \"bob\""]);
    assert_eq!(all(&p, "parent(\"ann\", \"bob\")"), ["yes"]);
    assert!(all(&p, "parent(\"bob\", \"ann\")").is_empty());
    let answer = p.ask("parent(X, Y)").unwrap().nth(1).unwrap();
    assert_eq!(answer.get("Y"), Some(&Value::from("cid")));
    assert_eq!(answer.get("Z"), None);
    assert_eq!(answer.iter().map(|(name, _)| name).collect::<Vec<_>>(), ["X", "Y"]);
}

/// Conditions, negation and aggregates in a query.
#[test]
fn a_query_may_be_more_than_a_call() {
    let p = family();
    assert_eq!(all(&p, "last(\"ann\", X)"), ["X = \"dan\""]);
    assert_eq!(all(&p, "below(\"ann\", N), M = N * 2, M > 5"), ["N = 3, M = 6"]);
    // An all form is an action, and the refusal says where it stands.
    let Err(Error::Rejected(messages)) = p.ask("S = tabled all(Y : ancestor(\"ann\", Y))") else { panic!() };
    assert_eq!((messages[0].file.as_str(), messages[0].line), ("<query>", Some(1)));
}

/// Facts and rules alone are enough to be asked, in either syntax; there is nothing to start.
#[test]
fn a_program_without_an_initial_process_can_be_asked() {
    let why = family().start(Default::default()).unwrap_err();
    assert!(matches!(&why, Error::Unready(text) if text.contains("no initial process")), "{why}");
    let formal = "pred one : −int\none(x) :- (x = 1) . 0 % the end, and no line after it";
    let formal = Program::from_text(formal, Syntax::Formal);
    assert_eq!(all(&formal.unwrap_or_else(|e| panic!("{e}")), "one(x)"), ["x = 1"]);
    // What is wrong with it is told as ever, and nothing about `main`.
    let Err(Error::Rejected(messages)) = Program::from_text("p(1).", Syntax::Kl1) else { panic!() };
    assert!(messages.iter().all(|m| m.line == Some(1)), "{messages:?}");
}

#[test]
fn a_search_without_end_is_bounded_by_its_steps() {
    let p = family();
    let mut numbers = p.ask("count(N), N > 1000000000").unwrap();
    assert_eq!(numbers.search(10_000), Found::Paused);
    assert_eq!(numbers.steps(), 10_000);
    assert!(numbers.more());
    let mut numbers = p.ask("count(N)").unwrap();
    let first: Vec<i64> =
        numbers.by_ref().take(5).map(|a| i64::try_from(a.get("N").unwrap()).unwrap()).collect();
    assert_eq!(first, [0, 1, 2, 3, 4]);
    let mut one = p.ask("parent(\"ann\", X)").unwrap();
    assert!(matches!(one.search(u64::MAX), Found::Answer(_)));
    assert_eq!((one.search(u64::MAX), one.search(1), one.more()), (Found::End, Found::End, false));
}

#[test]
fn a_query_that_is_none_is_refused_with_its_place() {
    let p = family();
    for (query, what) in [
        ("parent(X", "<query>:1:"),
        ("uncle(X, Y)", "<query>:1:1: "),
        ("", "<query>:"),
        ("count(\"a\")", "<query>:1:1: "),
    ] {
        let Err(Error::Rejected(messages)) = p.ask(query) else { panic!("{query}") };
        assert!(messages[0].to_string().starts_with(what), "{query}: {}", messages[0]);
    }
}

/// A program is what it was when it was read, whatever becomes of its files.
#[test]
fn a_query_is_asked_of_the_program_that_was_read() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("asked");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("part.kl1"), ":- pred three(-int). three(3).").unwrap();
    std::fs::write(dir.join("rows.tsv"), "1\ta\n2\tb\n").unwrap();
    let text = ":- include(\"part.kl1\"). :- include(listkit).
        :- table line(-int, -string) from \"rows.tsv\".
        main :- true.";
    std::fs::write(dir.join("root.kl1"), text).unwrap();
    let p = Program::from_file(dir.join("root.kl1")).unwrap_or_else(|e| panic!("{e}"));
    std::fs::remove_dir_all(&dir).unwrap();
    assert_eq!(all(&p, "three(X), line(N, S)"), ["X = 3, N = 1, S = \"a\"", "X = 3, N = 2, S = \"b\""]);
}
