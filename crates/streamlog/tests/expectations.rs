//! `streamlog test` fails a file with an expectation that it would not read (owner, 2026-12-23): a
//! test that passes because its expectation is misspelt, empty or out of place is a false pass.

use std::path::PathBuf;
use std::process::Command;

const PROGRAM: &str = "Ext: out : ch(int)\nmain = out⟨1⟩ . 0\n";

/// The status and the output of `streamlog test` on a file with this text.
fn test(name: &str, text: &str) -> (Option<i32>, String) {
    test_with(name, text, &["--runs", "1"])
}

fn test_with(name: &str, text: &str, options: &[&str]) -> (Option<i32>, String) {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("expectations");
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join(name);
    std::fs::write(&file, text).unwrap();
    let out =
        Command::new(env!("CARGO_BIN_EXE_streamlog")).arg("test").arg(&file).args(options).output().unwrap();
    (out.status.code(), String::from_utf8(out.stdout).unwrap())
}

#[test]
fn an_expectation_that_is_not_read_fails_the_file() {
    for (i, (line, says)) in [
        ("% event: out!2 ✓", "did you mean `% events:`?"),
        ("% Events: out!2 ✓", "did you mean `% events:`?"),
        ("% evnets: out!2 ✓", "did you mean `% events:`?"),
        ("% expect-eror: x", "did you mean `% expect-error:`?"),
        ("% expected-error: x", "did you mean `% expect-error:`?"),
        ("% expect error: x", "did you mean `% expect-error:`?"),
        ("% expect: 2", "did you mean `% events:` or `% expect-error:`?"),
        ("% inputs: inp?1", "did you mean `% input:`?"),
        ("% max_steps: 10", "did you mean `% max-steps:`?"),
        ("% validat: off", "did you mean `% validate:`?"),
        ("%events: out!2 ✓", "write `% events:` at its beginning"),
        ("  % events: out!2 ✓", "write `% events:` at its beginning"),
        ("% events : out!2 ✓", "write `% events:` at its beginning"),
        ("%% events: out!2 ✓", "write `% events:` at its beginning"),
        ("% events:", "write `% events: none`"),
        ("% expect-error:", "`% expect-error:` says nothing"),
        ("% input:  ", "`% input:` says nothing"),
        ("% events: out!1 ✓\n% expect-error: x", "does not run"),
    ]
    .into_iter()
    .enumerate()
    {
        let (status, out) = test(&format!("unread-{i}.sl"), &format!("% A program.\n{line}\n{PROGRAM}"));
        assert_eq!(status, Some(1), "{line}: {out}");
        assert!(out.contains(&format!("unread-{i}.sl:2: ")) && out.contains(says), "{line}: {out}");
    }
    let (status, out) = test("after-code.sl", "Ext: out : ch(int)\nmain = out⟨1⟩ . 0 % events: out!2 ✓\n");
    assert!(status == Some(1) && out.contains("after-code.sl:2: "), "{out}");
    // Without an initial process a file is skipped, and its expectation with it.
    for line in ["% events: ✓", "% expect-error: x"] {
        let (status, out) = test("no-main.sl", &format!("{line}\npred p : −int\np(x) :- x = 1 . 0\n"));
        assert!(status == Some(1) && out.contains("no initial process"), "{line}: {out}");
    }
    // Everything that is wrong is said at once.
    let (_, out) = test("two.sl", &format!("% event: out!1 ✓\n% inptu: c?1\n{PROGRAM}"));
    assert!(
        out.contains("two.sl:1: ") && out.contains("two.sl:2: ") && out.contains("0 of 1 files"),
        "{out}"
    );
}

#[test]
fn a_remark_with_a_colon_is_a_remark() {
    for (i, line) in [
        "% output: the numbers",
        "% host: the services of the host",
        "% One event: a send",
        "% The events: what the program shows",
        "% An error is expected here: no",
        "% note: this program sends one number",
        "% events are what a run shows",
        "% result: 1",
    ]
    .into_iter()
    .enumerate()
    {
        let (status, out) = test(&format!("remark-{i}.sl"), &format!("{line}\n% events: out!1 ✓\n{PROGRAM}"));
        assert_eq!(status, Some(0), "{line}: {out}");
    }
    // The cases of the conformance suite say `% expect: accept`, for `streamlog conform`.
    let (status, out) = test("case.sl", &format!("% case: X\n% expect: accept\n{PROGRAM}"));
    assert_eq!(status, Some(0), "{out}");
    // A `%` in a string begins no comment.
    let text = "% events: out!\"% event: 1\" ✓\nExt: out : ch(string)\nmain = out⟨\"% event: 1\"⟩ . 0\n";
    let (status, out) = test("string.sl", text);
    assert_eq!(status, Some(0), "{out}");
}

#[test]
fn a_run_without_an_event_is_expected_in_words() {
    let waits = "% events: none\nExt: i : ch(int)\nmain = i(x) . 0\n";
    let (status, out) = test("none.sl", waits);
    assert_eq!(status, Some(0), "{out}");
    let (status, out) = test("not-none.sl", &format!("% events: none\n{PROGRAM}"));
    assert_eq!(status, Some(1), "{out}");
    assert!(out.contains("got:      out!1 ✓") && out.contains("allowed:  none"), "{out}");
    let (status, out) = test("got-none.sl", &waits.replace("none", "i?1 ✓"));
    assert_eq!(status, Some(1), "{out}");
    assert!(out.contains("got:      none"), "{out}");
}

/// Two tasks take two keys in opposite order, the second one late: few runs deadlock.
const RARE: &str = r#"% events: out!1 out!2 ✓
% events: out!2 out!1 ✓
:- ext out : ch(int).

:- proc user(+int, +snd(int), +rcv(int), +snd(int), +rcv(int), +snd(int)).
user(N, P, V, Q, W, End) :- V ? X, W ? Y, out ! N, Q ! Y, P ! X, End ! N.

:- proc late(+int, +snd(int), +rcv(int), +snd(int), +rcv(int), +snd(int)).
late(N, P, V, Q, W, End) :-
    if N > 0 then late(N - 1, P, V, Q, W, End) else user(2, P, V, Q, W, End).

main :-
    new A : ch(int, 1), new B : ch(int, 1), new E : ch(int, 2), A⁺ ! 0, B⁺ ! 0,
    spawn user(1, A⁺, A⁻, B⁺, B⁻, E⁺), spawn late(9, B⁺, B⁻, A⁺, A⁻, E⁺),
    E⁻ ? _, E⁻ ? _, A⁻ ? _, B⁻ ? _.
"#;

/// It ends, unless the late message overtakes the early one.
const ENDLESS: &str = r#"% events: out!1 ✓
:- ext out : ch(int).
:- proc put(+int, +int, +snd(int)).
put(N, X, C) :- if N > 0 then put(N - 1, X, C) else C ! X.
:- proc serve(+int).
serve(X) :- if X == 1 then out ! 1 else serve(X).
main :- new C : ch(int, 2), spawn put(0, 1, C⁺), spawn put(9, 2, C⁺), C⁻ ? X, serve(X), C⁻ ? _.
"#;

/// The runs that `streamlog test` makes may all pass although others would not: the exploration
/// finds these (since 1.0.0-beta.2). With `--runs 0` the round-robin run is the only one.
#[test]
fn a_rare_deadlock_is_found_by_exploring() {
    let (status, out) = test_with("rare.kl1", RARE, &["--runs", "0"]);
    assert_eq!(status, Some(1), "{out}");
    assert!(out.contains("1 runs passed, but the exploration of the others found one"), "{out}");
    assert!(out.contains("  got:      δ\n  a shortest way to this deadlock:\n"), "{out}");
    assert!(out.contains("deadlock: 3 tasks remain, and none can move"), "{out}");
    // Without it, or with too few states, nothing is found, and the second says so.
    let (status, out) = test_with("rare.kl1", RARE, &["--runs", "0", "--explore", "0"]);
    assert!(status == Some(0) && out.contains("rare.kl1 (1 runs)\n"), "{out}");
    let (status, out) = test_with("rare.kl1", RARE, &["--runs", "0", "--explore", "9"]);
    assert!(
        status == Some(0) && out.contains("rare.kl1 (1 runs; 9 states explored, not every run)"),
        "{out}"
    );
    // A deadlock that the file allows is none to complain of.
    let allowed = format!("% events: δ\n% events: out!1 δ\n% events: out!2 δ\n{RARE}");
    let (status, out) = test_with("rare-allowed.kl1", &allowed, &["--runs", "0"]);
    assert!(status == Some(0) && out.contains("every run explored"), "{out}");
}

#[test]
fn a_rare_trace_and_a_run_that_never_ends_are_found_by_exploring() {
    let one_order = RARE.replace("% events: out!2 out!1 ✓\n", "% events: δ\n");
    let (status, out) = test_with("order.kl1", &one_order, &["--runs", "0"]);
    assert!(status == Some(1) && out.contains("  got:      out!2 out!1 ✓\n"), "{out}");
    let (status, out) = test_with("endless.kl1", ENDLESS, &["--runs", "0"]);
    assert!(status == Some(1) && out.contains("a run that never ends: after "), "{out}");
    assert!(out.contains("R-PROC"), "{out}");
}

/// A program that never ends would run for ever on the parallel runtime: it is not started there.
#[test]
fn a_run_that_takes_all_its_steps_is_the_only_one() {
    let text = "% events: none\n% max-steps: 500\n:- proc go(+int).\ngo(N) :- go(N).\nmain :- go(1).\n";
    let (status, out) = test("for-ever.kl1", text);
    assert_eq!(status, Some(1), "{out}");
    assert!(out.contains("1 of 1 runs of") && out.contains("they might never end"), "{out}");
}

/// Files, arguments, variables, random numbers and servers, as `% host-…:` lines give them.
const HOST: &str = r#"% host-clock: 1000
% host-args: "a b" "c"
% host-env: "WHO" "world"
% host-file: "in/one.txt" "1"
% host-file: "./in/two.txt" failed "not UTF-8"
% host-file-after: "out.txt" "ab"
% host-file-after: "gone.txt" none
% host-server: "example.org:80" "hello" "GET"
% host-server: "example.org:81" failed "unreachable"
% host-server: "example.org:82" late
% events: l!cons("a b",cons("c",nil)) r!host::text("world") r!host::unset r!host::strings(cons("one.txt",cons("two.txt",nil))) r!host::text("1") r!host::failed("not UTF-8") r!host::failed("not found") r!host::failed("a directory") r!host::done r!host::done r!host::text("hello") r!host::ended r!host::failed("unreachable") r!host::late r!host::failed("refused") at!1700 ✓
:- include(host).
:- ext l : ch(list(string)), r : ch(host::reply), at : ch(int).
:- proc fetch(+host::link).
fetch(host::no_link(Y)) :- r ! Y.
fetch(host::link(C, _)) :-
    host::send(C, "GET", 0, _), host::finish(C, _),
    host::receive(C, 0, A), r ! A, host::receive(C, 0, B), r ! B.
main :-
    host::start(K), host::args(K, L), l ! L,
    host::env(K, "WHO", A), r ! A, host::env(K, "NO", B), r ! B,
    host::list_dir(K, "in", C), r ! C,
    host::read_file(K, "in/one.txt", D), r ! D, host::read_file(K, "in/../in/two.txt", E), r ! E,
    host::read_file(K, "none", F), r ! F, host::read_file(K, "in", G), r ! G,
    host::write_file(K, "out.txt", "a", H), r ! H, host::append_file(K, "out.txt", "b", I), r ! I,
    host::connect(K, "example.org:80", 0, N), fetch(N),
    host::connect(K, "example.org:81", 0, O), fetch(O),
    host::connect(K, "example.org:82", 700, P), fetch(P),
    host::connect(K, "example.org:83", 700, Q), fetch(Q),
    host::now(K, T), at ! T.
"#;

/// A line echoed for every client, and half a second of patience for the next one.
const ECHO: &str = r#"% host-client: "127.0.0.1:0" "one\ntwo" "one\ntwo\n"
% host-client: "127.0.0.1:0" "" ""
% events: out!"127.0.0.1:49152" out!"127.0.0.1:50001" out!"127.0.0.1:50002" out!"nobody" ✓
:- include(host).
:- ext out : ch(string).
:- proc begin(+host::link).
begin(host::no_link(_)) :- out ! "no listener".
begin(host::link(L, A)) :- out ! A, host::accept(L, 500, X), take(X, L).
:- proc take(+host::link, +snd(host::order)).
take(host::no_link(_), _) :- out ! "nobody".
take(host::link(C, Peer), L) :- out ! Peer, talk(C), host::accept(L, 500, X), take(X, L).
:- proc talk(+snd(host::order)).
talk(C) :- host::receive_line(C, 1000, Y), answer(Y, C).
:- proc answer(+host::reply, +snd(host::order)).
answer(Y, C) :- if host::text(T) = Y then host::send_line(C, T, 0, _), talk(C) else true.
main :- host::start(K), host::listen(K, "127.0.0.1:0", X), begin(X).
"#;

/// The time of each second.
const TICK: &str = r#"% host-clock: 0 to 3000
% events: at!1000 at!2000 at!3000
:- include(host).
:- ext at : ch(int).
:- proc tick(+snd(host::message)).
tick(K) :- new T : fut(int), host::after(K, 1000, T!), wait(T, X), at ! X, tick(K).
main :- host::start(K), tick(K).
"#;

#[test]
fn a_test_says_what_the_host_of_its_program_is() {
    for (name, text) in [("host.kl1", HOST), ("echo-host.kl1", ECHO), ("tick.kl1", TICK)] {
        let (status, out) = test_with(name, text, &["--runs", "1", "--explore", "1000"]);
        assert!(status == Some(0) && out.contains("(6 runs; "), "{name}: {out}");
    }
}

#[test]
fn what_the_host_of_a_test_finds_wrong_fails_the_file() {
    let of = |text: &str, from: &str, to: &str| {
        assert!(text.contains(from), "{from}");
        text.replace(from, to)
    };
    for (i, (text, says)) in [
        (
            of(HOST, "after: \"out.txt\" \"ab\"", "after: \"out.txt\" \"a\""),
            "the file \"out.txt\" holds \"ab\", not \"a\"",
        ),
        (of(HOST, "\"gone.txt\" none", "\"in/one.txt\" none"), "there is a file \"in/one.txt\""),
        (of(HOST, "\"gone.txt\" none", "\"gone.txt\" \"x\""), "there is no file \"gone.txt\""),
        (of(HOST, "\"hello\" \"GET\"", "\"hello\" \"POST\""), "has received \"GET\", not \"POST\""),
        (
            of(HOST, "org:82\" late", "org:82\" late\n% host-server: \"example.org:9\" \"\""),
            "nobody has connected to the server of line 11",
        ),
        (
            of(ECHO, "\"one\\ntwo\\n\"", "\"one\""),
            "the client of line 1 has received \"one\\ntwo\\n\", not \"one\"",
        ),
        (
            of(ECHO, "\"\" \"\"", "\"\"\n% host-client: \"127.0.0.1:7000\" \"\""),
            "nobody has accepted the client of line 3",
        ),
        (
            of(HOST, "in/one.txt\" \"1\"", "in/one.txt\" 1"),
            ":4: `% host-file:` is written `% host-file: \"path\" \"its text\"`",
        ),
        (of(HOST, "\"in/one.txt\" \"1\"", "\"in/one.txt"), ":4: a string has no end"),
        (of(HOST, "clock: 1000", "clock: soon"), ":1: `% host-clock:` is written"),
        (of(ECHO, "client: \"127.0.0.1:0\" \"\"", "client: \"nowhere\" \"\""), ":2: "),
        (of(HOST, "host-args", "host-arg"), "did you mean `% host-args:`?"),
        (of(TICK, "% events: at!1000 at!2000 at!3000\n", ""), "without `% events:` the program does not run"),
        (
            "% host-clock: 1\n% events: out!1 ✓\n:- ext out : ch(int).\nmain :- out ! 1.\n".to_string(),
            "does not include the module `host`",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let (status, out) = test_with(&format!("host-wrong-{i}.kl1"), &text, &["--runs", "0"]);
        assert!(status == Some(1) && out.contains(says), "{i}: {says}\n{out}");
    }
}

/// Two tasks write one file, the second one late: the file is wrong only if it overtakes the first.
#[test]
fn a_rare_fault_of_the_host_is_found_by_exploring() {
    let text = r#"% host-file-after: "last" "2"
% events: ✓
:- include(host).
:- proc put(+int, +string, +snd(host::message), +snd(int)).
put(N, T, K, D) :- if N > 0 then put(N - 1, T, K, D) else host::write_file(K, "last", T, _), D ! 1.
main :-
    host::start(K), new D : ch(int, 2),
    spawn put(0, "1", K, D⁺), spawn put(9, "2", K, D⁺), D⁻ ? _, D⁻ ? _.
"#;
    let (status, out) = test_with("rare-file.kl1", text, &["--runs", "0", "--explore", "50000"]);
    assert_eq!(status, Some(1), "{out}");
    assert!(out.contains("1 runs passed, but the exploration of the others found one"), "{out}");
    assert!(
        out.contains("  at its end the file \"last\" holds \"1\", not \"2\"\n  a shortest way to it:"),
        "{out}"
    );
}

/// The exploration gives the lines of input as the runs do, and knows a run that waits.
#[test]
fn the_exploration_takes_the_input_lines() {
    let program = ":- ext inp : ch(int), out : ch(int).\n\
                   :- proc echo(+int).\necho(N) :- inp ? X, out ! X, echo(N).\nmain :- echo(0).\n";
    for (events, inputs) in [("none", ""), ("inp?1 out!1 inp?2 out!2", "% input: inp?1\n% input: inp?2\n")] {
        let (status, out) = test("echo.kl1", &format!("% events: {events}\n{inputs}{program}"));
        assert!(status == Some(0) && out.contains("; every run explored, "), "{out}");
    }
}
