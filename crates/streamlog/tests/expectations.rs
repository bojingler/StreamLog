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
