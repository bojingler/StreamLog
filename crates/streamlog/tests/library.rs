//! The standard library (`lib/`, docs/reference/standard-library.md, *The standard library*): its modules held
//! to the tests in `lib/tests` on both machines, with the reference machine validating every
//! state, and the command line on programs that include files.

use std::path::PathBuf;
use std::process::Command;

const BIN: &str = env!("CARGO_BIN_EXE_streamlog");

fn repo() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

#[test]
fn every_module_passes_its_tests_on_both_machines() {
    let tests = repo().join("lib/tests");
    // Every file with a trace is a test; `check.kl1`, which they include, has none.
    let files = std::fs::read_dir(&tests)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| std::fs::read_to_string(path).unwrap().contains("% events:"))
        .count();
    assert!(files >= 3, "only {files} tests in {}", tests.display());
    let out = Command::new(BIN).arg("test").arg(&tests).output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "streamlog test failed (status {:?}):\n{stdout}", out.status.code());
    assert!(stdout.contains(&format!("{files} of {files} files passed")), "{stdout}");
    assert!(stdout.contains("skip") && stdout.contains("check.kl1 (no initial process"), "{stdout}");
}

#[test]
fn fmt_prints_the_root_file_and_the_whole_program_on_request() {
    let file = repo().join("conformance/notation/O38.sl");
    let run = |args: &[&str]| {
        let out = Command::new(BIN).arg("fmt").arg(&file).args(args).output().unwrap();
        assert!(out.status.success(), "{args:?}: {}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8_lossy(&out.stdout).to_string()
    };
    // The program after the file's comments, which `fmt` keeps (C27).
    let code = |text: String| {
        text.lines().filter(|l| !l.starts_with('%')).map(|l| format!("{l}\n")).collect::<String>()
    };
    let root = code(run(&[]));
    assert!(
        root.starts_with("include \"include/O38-shapes.kl1\"\ninclude \"include/O38-shapes.kl1\"\n"),
        "{root}"
    );
    assert!(!root.contains("pred area"), "{root}");
    let kl1 = code(run(&["--kl1"]));
    assert!(kl1.starts_with(":- include(\"include/O38-shapes.kl1\").\n"), "{kl1}");
    // The whole program: every file's items, each once, kind by kind in the order the
    // files were read.
    let all = run(&["--expand"]);
    assert!(!all.contains("include"), "{all}");
    assert_eq!(all.matches("data shape").count(), 1, "{all}");
    assert_eq!(all.matches("pred area").count(), 1, "{all}");
}

#[test]
fn a_message_about_an_included_file_names_it() {
    let file = repo().join("conformance/notation/O39.sl");
    let out = Command::new(BIN).arg("check").arg(&file).output().unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(65), "{stderr}");
    assert!(
        stderr.contains("O38-area.sl:3:1: `area` is declared in two files: in the root file at 7:1"),
        "{stderr}"
    );
}

/// `streamlog fmt` keeps the comments of the file it prints (C27, 0.3.16): each before the
/// item that followed it in the source, the header first and those after the last item at
/// the end, in both syntaxes, so that a test converted between them keeps its `% events:`
/// and `% input:` lines. A comment inside an item goes before the next item.
#[test]
fn fmt_keeps_the_comments_in_both_syntaxes() {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("fmt-comments");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let src = "% header: what the program does\n\
               % events: out!3 ✓\n\
               \n\
               % before the include\n\
               :- include(numkit).\n\
               % before the data type\n\
               :- data colour = red | green.\n\
               % before the channel\n\
               :- ext out : ch(int).\n\
               % before the signature\n\
               :- pred twice(+int, -int).\n\
               % before the clause\n\
               twice(X, Y) :-\n\
               \x20   % inside the clause\n\
               \x20   Y = X + X.\n\
               % before main\n\
               main :- once twice(1, Y), out ! Y + 1.\n\
               % at the end\n";
    let fmt = |file: &PathBuf, option: &str| {
        let out = Command::new(BIN).arg("fmt").arg(file).arg(option).output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap()
    };
    let kl1 = dir.join("p.kl1");
    std::fs::write(&kl1, src).unwrap();
    let formal = fmt(&kl1, "--formal");
    let comments =
        |text: &str| text.lines().filter(|l| l.starts_with('%')).map(str::to_string).collect::<Vec<_>>();
    let expected = [
        "% header: what the program does",
        "% events: out!3 ✓",
        "% before the include",
        "% before the data type",
        "% before the channel",
        "% before the signature",
        "% before the clause",
        "% inside the clause",
        "% before main",
        "% at the end",
    ];
    assert_eq!(comments(&formal), expected, "{formal}");
    // Each before its item.
    for (comment, item) in [
        ("% before the include", "include numkit"),
        ("% before the data type", "data colour"),
        ("% before the channel", "ext out"),
        ("% before the signature", "pred twice"),
        ("% before the clause", "twice("),
        ("% before main", "main ="),
    ] {
        let at = formal.find(comment).unwrap();
        let next = formal[at..].lines().nth(1).unwrap_or("");
        assert!(
            next.starts_with(item) || next.starts_with('%'),
            "{comment} is followed by {next:?}:\n{formal}"
        );
    }
    assert!(formal.trim_end().ends_with("% at the end"), "{formal}");
    // Back to KL1, and again: the same comments, and the same text the second time.
    let sl = dir.join("p.sl");
    std::fs::write(&sl, &formal).unwrap();
    let back = fmt(&sl, "--kl1");
    assert_eq!(comments(&back), expected, "{back}");
    let again = dir.join("q.kl1");
    std::fs::write(&again, &back).unwrap();
    assert_eq!(fmt(&again, "--kl1"), back);
    // The converted file is still a test that passes.
    let out = Command::new(BIN).arg("test").arg(&sl).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stdout));
}
