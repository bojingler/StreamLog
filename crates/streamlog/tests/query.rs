//! `streamlog query` (docs/reference/queries.md, *Queries*): the answers of a query on the command line,
//! the prompt with `;`, and the statuses.

use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

const BIN: &str = env!("CARGO_BIN_EXE_streamlog");

const FAMILY: &str = r#"
:- include(listkit).
:- data person = ann | bob | cid | dot.
:- table parent(-person, -person) = {(ann, bob), (bob, cid), (bob, dot)}.
:- pred ancestor(-person, -person).
ancestor(X, Y) :- parent(X, Y).
ancestor(X, Y) :- parent(X, Z), ancestor(Z, Y).
:- pred loop(-int).
loop(X) :- loop(X).
:- ext out : ch(int).
main :- out ! 1.
"#;

/// The program written to a file of its own, with the extension of its syntax.
fn file(name: &str, src: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("streamlog-query-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(name);
    std::fs::write(&path, src).unwrap();
    path
}

/// The status, the standard output and the standard error of `streamlog query`.
fn query(args: &[&str], input: Option<&str>) -> (Option<i32>, String, String) {
    let mut child = Command::new(BIN)
        .arg("query")
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        let mut stdin = child.stdin.take().unwrap();
        stdin.write_all(input.unwrap_or("").as_bytes()).unwrap();
    }
    let out = child.wait_with_output().unwrap();
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).to_string(),
        String::from_utf8_lossy(&out.stderr).to_string(),
    )
}

#[test]
fn the_answers_of_a_query_are_printed_one_per_line() {
    let path = file("family.kl1", FAMILY);
    let p = path.to_str().unwrap();
    assert_eq!(
        query(&[p, "ancestor(ann, Y)"], None),
        (Some(0), "Y = bob\nY = cid\nY = dot\n".into(), String::new())
    );
    let (status, out, _) = query(&[p, "listkit::split(X, Y, [1, 2])."], None);
    assert_eq!(status, Some(0));
    assert_eq!(
        out,
        "X = nil, Y = cons(1,cons(2,nil))\nX = cons(1,nil), Y = cons(2,nil)\nX = cons(1,cons(2,nil)), Y = nil\n"
    );
    // At most as many answers as asked for: the rest of the search is not done.
    assert_eq!(
        query(&[p, "ancestor(X, Y)", "--answers", "2"], None).1,
        "X = ann, Y = bob\nX = bob, Y = cid\n"
    );
    // A query without variables, and one without answers.
    assert_eq!(query(&[p, "ancestor(ann, dot)"], None), (Some(0), "yes\n".into(), String::new()));
    assert_eq!(query(&[p, "ancestor(cid, _)"], None), (Some(1), "no\n".into(), String::new()));
}

#[test]
fn a_query_is_written_in_the_syntax_of_its_program() {
    let path = file(
        "family.sl",
        "data person = ann | bob | cid
         table parent : −person × −person rows (ann, bob), (bob, cid)
         pred ancestor : −person × −person
         ancestor(x, y) :- parent(x, y) . 0
         ancestor(x, y) :- (∃z:person) parent(x, z) . ancestor(z, y) . 0",
    );
    let p = path.to_str().unwrap();
    assert_eq!(query(&[p, "ancestor(x, cid) . x ≠ bob"], None).1, "x = ann\n");
}

#[test]
fn a_query_that_is_refused_says_why_and_where() {
    let path = file("refused.kl1", FAMILY);
    let p = path.to_str().unwrap();
    let (status, out, err) = query(&[p, "ancestor(X, Y"], None);
    assert_eq!(status, Some(65), "{err}");
    assert!(out.is_empty());
    assert!(err.starts_with("<query>:1:14: "), "{err}");
    let (status, _, err) = query(&[p, "listkit::append(X, [1], [1, 2])"], None);
    assert_eq!(status, Some(65));
    // A message of the checker stands at the atom it is about, here the first of the query.
    assert!(err.starts_with("<query>:1:1: clause 1 of query: "), "{err}");
    assert!(err.contains("not known to be ground"), "{err}");
    assert!(err.contains("\n  1 | listkit::append(X, [1], [1, 2])\n    | ^"), "{err}");
}

#[test]
fn a_message_shows_the_line_of_the_source_it_is_about() {
    // A message of the reader, at its column; a warning of `check`; a message of the
    // checker, at the action it is about (a tab counts as one column, and the mark keeps
    // it, so that it stands under the action whatever the tab width).
    let path = file(
        "lines.kl1",
        ":- data person = ann | bob.\n:- pred likes(-person, -person).\nlikes(ann, bob).\nlikes(X, Y) :- likes(Y, X), Z = 1.\n:- proc greet(+person).\ngreet(P) :-\n\tout ! P.\n:- ext out : ch(int).\nmain :- greet(ann).\n",
    );
    let out = Command::new(BIN).arg("check").arg(&path).output().unwrap();
    let err = String::from_utf8_lossy(&out.stderr);
    let p = path.to_str().unwrap();
    assert_eq!(out.status.code(), Some(65), "{err}");
    assert!(err.contains(&format!("{p}:4:29: warning: `Z` occurs only once")), "{err}");
    assert!(
        err.contains("\n  4 | likes(X, Y) :- likes(Y, X), Z = 1.\n    |                             ^\n"),
        "{err}"
    );
    assert!(err.contains(&format!("{p}:7:2: clause of greet: `P` has type person, expected int")), "{err}");
    assert!(err.contains("\n  7 | \tout ! P.\n    | \t^"), "{err}");
    let path = file(
        "syntax.sl",
        "data person = ann | bob\npred likes : −person × −person\nlikes(x, y) :- (∃z:person) likes(y, z . 0\n",
    );
    let out = Command::new(BIN).arg("check").arg(&path).output().unwrap();
    let err = String::from_utf8_lossy(&out.stderr);
    // The column counts characters, `∃` and `−` one each.
    assert!(err.contains(":3:39: expected `)`, found `.`\n  3 | likes(x, y) :- (∃z:person) likes(y, z . 0\n    |                                       ^"), "{err}");
}

#[test]
fn a_search_without_end_stops_at_the_limit_of_steps() {
    let path = file("loop.kl1", FAMILY);
    let p = path.to_str().unwrap();
    let (status, out, err) = query(&[p, "loop(X)", "--max-steps", "10000"], None);
    assert_eq!(status, Some(5), "{err}");
    assert!(out.is_empty(), "{out}");
    assert!(err.contains("resource stop") && err.contains("--max-steps"), "{err}");
}

#[test]
fn at_the_prompt_a_semicolon_asks_for_the_next_answer() {
    let path = file("prompt.kl1", FAMILY);
    let p = path.to_str().unwrap();
    // Two answers asked for, then stopped; a deterministic answer; none; an error that the
    // prompt survives; the alternatives exhausted.
    let input = "ancestor(ann, Y)\n;\n\nlistkit::append([1], [2], X)\nancestor(cid, X)\nancestor(X,\nancestor(bob, Y)\n;\n;\n";
    let (status, out, err) = query(&[p], Some(input));
    assert_eq!(status, Some(0), "{err}");
    assert_eq!(out, "Y = bob\nY = cid\nyes\nX = cons(1,cons(2,nil))\nyes\nno\nY = cid\nY = dot\nno\n");
    assert!(err.starts_with("<query>:1:"), "{err}");
    // `--answers` goes with a query on the command line.
    assert!(query(&[p, "--answers", "1"], None).2.contains("--answers goes with a query"));
}
