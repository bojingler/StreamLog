//! The programs of `examples/`, the classics that release 0.2 names, held to the traces
//! written in them on both machines (`streamlog test`), and run at the sizes that only the
//! parallel runtime reaches.

use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

const BIN: &str = env!("CARGO_BIN_EXE_streamlog");

fn examples() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples")
}

/// Runs an example on the parallel runtime with the given standard input; its status and
/// standard output.
fn run(file: &str, input: &str, options: &[&str]) -> (Option<i32>, String) {
    let mut child = Command::new(BIN)
        .arg("run")
        .arg(examples().join(file))
        .args(options)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(input.as_bytes()).unwrap();
    let out = child.wait_with_output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.code().is_some_and(|c| c <= 4),
        "{file}: status {:?}\n{stdout}\n{stderr}",
        out.status.code()
    );
    (out.status.code(), stdout)
}

#[test]
fn every_example_shows_its_events_on_both_machines() {
    // The programs of a directory and its subdirectories, as `streamlog test` finds them: a
    // file without an initial process is one to include, and is skipped.
    fn programs(dir: &std::path::Path) -> usize {
        std::fs::read_dir(dir)
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .map(|p| {
                if p.is_dir() {
                    programs(&p)
                } else if p.extension().is_some_and(|e| e == "sl" || e == "kl1") {
                    let src = std::fs::read_to_string(&p).unwrap();
                    let syntax = streamlog_syntax::Syntax::of_path(&p.to_string_lossy());
                    usize::from(streamlog_syntax::has_initial_process(&src, syntax))
                } else {
                    0
                }
            })
            .sum()
    }
    let files = programs(&examples());
    // The fourteen programs of release 0.2, the five of `knowledge/`, and any added since.
    assert!(files >= 19, "only {files} programs in {}", examples().display());
    // The reference machine checks the typing of the state after every transition, which
    // takes most of its time on the searches here: the traces are held to without it.
    let out = Command::new(BIN)
        .arg("test")
        .arg(examples())
        .args(["--runs", "1", "--no-validate"])
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "streamlog test failed (status {:?}):\n{stdout}", out.status.code());
    assert!(stdout.contains(&format!("{files} of {files} files passed")), "{stdout}");
}

#[test]
fn the_chart_parser_explains_its_parse_tree() {
    let out = Command::new(BIN)
        .current_dir(examples().join("knowledge"))
        .args(["explain", "chart.kl1", "span(s, 0, 5)"])
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "{stdout}");
    assert!(stdout.starts_with("span(s, 0, 5) "), "{stdout}");
    // The leaves are the five words, each at its line of the sentence's file.
    for (i, word) in ["the", "dog", "saw", "a", "cat"].iter().enumerate() {
        let leaf = format!("word({i}, {}, \"{word}\")", i + 1);
        let line = stdout.lines().find(|l| l.contains(&leaf)).unwrap_or_else(|| panic!("{leaf}\n{stdout}"));
        assert!(line.ends_with(&format!("table word, data/sentence.tsv:{}", i + 2)), "{line}");
    }
}

#[test]
fn a_tree_of_a_million_tasks_sums_its_leaves() {
    // 500,000 leaves: 999,999 tasks for the ranges, and the initial one.
    let (status, stdout) = run("tree.kl1", "leaves 500000\n", &[]);
    assert_eq!(status, Some(0));
    assert_eq!(stdout, "total!125000250000\n");
}

#[test]
fn the_queens_of_eight_and_ten_and_a_ring_of_ten_thousand() {
    let (_, stdout) = run("queens.kl1", "size 8\nsize 10\n", &[]);
    assert_eq!(stdout, "solutions!92\nsolutions!724\n");
    let (status, stdout) = run("ring.kl1", "size 10000\nrounds 20\n", &[]);
    assert_eq!(status, Some(0));
    assert_eq!(stdout, "hops!200000\n");
}

#[test]
fn the_sieve_and_hamming_at_larger_sizes() {
    let (status, stdout) = run("sieve.kl1", "limit 2000\n", &[]);
    assert_eq!(status, Some(0));
    // There are 303 primes up to 2000, the last of them 1999.
    assert_eq!(stdout.lines().count(), 303);
    assert_eq!(stdout.lines().last(), Some("primes!1999"));
    let (status, stdout) = run("hamming.kl1", "count 1000\n", &[]);
    assert_eq!(status, Some(0));
    // The thousandth Hamming number is 51,200,000.
    assert_eq!(stdout.lines().count(), 1000);
    assert_eq!(stdout.lines().last(), Some("hamming!51200000"));
}

#[test]
fn the_classic_sudoku_with_51_empty_cells() {
    let rows = [
        "530070000",
        "600195000",
        "098000060",
        "800060003",
        "400803001",
        "700020006",
        "060000280",
        "000419005",
        "000080079",
    ];
    let input: String = rows.iter().map(|row| format!("given \"{row}\"\n")).collect();
    let (status, stdout) = run("sudoku.kl1", &input, &[]);
    assert_eq!(status, Some(0));
    let solution = [
        "534678912",
        "672195348",
        "198342567",
        "859761423",
        "426853791",
        "713924856",
        "961537284",
        "287419635",
        "345286179",
    ];
    let expected: String = solution.iter().map(|row| format!("line!{row}\n")).collect();
    assert_eq!(stdout, expected);
}
