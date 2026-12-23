//! `streamlog test` fails a file with an expectation that it would not read (owner, 2026-12-23): a
//! test that passes because its expectation is misspelt, empty or out of place is a false pass.

use std::path::PathBuf;
use std::process::Command;

const PROGRAM: &str = "Ext: out : ch(int)\nmain = out⟨1⟩ . 0\n";

/// The status and the output of `streamlog test` on a file with this text.
fn test(name: &str, text: &str) -> (Option<i32>, String) {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("expectations");
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join(name);
    std::fs::write(&file, text).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_streamlog"))
        .arg("test")
        .arg(&file)
        .args(["--runs", "1"])
        .output()
        .unwrap();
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
