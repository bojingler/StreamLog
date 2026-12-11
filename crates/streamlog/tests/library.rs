//! The standard library (`lib/`, docs/syntax.md, *The standard library*): its modules held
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
    let root = run(&[]);
    assert!(
        root.starts_with("include \"include/O38-shapes.kl1\"\ninclude \"include/O38-shapes.kl1\"\n"),
        "{root}"
    );
    assert!(!root.contains("pred area"), "{root}");
    let kl1 = run(&["--kl1"]);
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
