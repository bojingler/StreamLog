//! The Claude Code skills of this repository (`.claude/skills/`), which teach StreamLog
//! to application developers, and the guides for programmers of related languages
//! (`docs/guides/`), held against the implementation they describe.
//!
//! - Every fenced block marked `sl` or `kl1` in a skill is a complete program. Fragments
//!   are marked `text`.
//! - A block with a line `% expect-error: <text>` must be rejected with a message that
//!   contains `<text>`.
//! - Every other block must be accepted, and if it has `% events:` lines, every run on
//!   both machines must show one of those traces.
//!
//!   `streamlog test`, which the skill streamlog-run-and-test teaches, checks both, so the
//!   command is tested along with the programs.
//! - Every skill has a `name` that is its directory's name and a `description`.
//!
//! The host program of the skill streamlog-embedding is built and linted with the
//! workspace as the example `embedding` of this crate.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const BIN: &str = env!("CARGO_BIN_EXE_streamlog");

fn skills() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../.claude/skills")
}

/// A scratch directory of its own for each test.
fn scratch(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn markdown_files(dir: &Path, found: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            markdown_files(&path, found);
        } else if path.extension().is_some_and(|e| e == "md") {
            found.push(path);
        }
    }
}

/// A program in a skill: where it is, its syntax (`sl` or `kl1`) and its text.
struct Block {
    origin: String,
    syntax: &'static str,
    src: String,
}

/// Where the reading of a Markdown file stands.
enum Reading {
    /// Outside fenced blocks.
    Text,
    /// Inside a block marked `sl` or `kl1`.
    Program(Block),
    /// Inside a fenced block of another kind.
    Other,
}

/// The fenced blocks marked `sl` or `kl1` of a Markdown file.
fn blocks(path: &Path) -> Vec<Block> {
    let text = fs::read_to_string(path).unwrap();
    let relative = path.strip_prefix(skills()).unwrap_or(path).display().to_string();
    let mut found = Vec::new();
    let mut reading = Reading::Text;
    for (index, line) in text.lines().enumerate() {
        let fence = line.trim_start().strip_prefix("```").map(str::trim);
        reading = match (reading, fence) {
            (Reading::Text, Some(tag)) => {
                let origin = format!("{relative}:{}", index + 1);
                match tag {
                    "sl" => Reading::Program(Block { origin, syntax: "sl", src: String::new() }),
                    "kl1" => Reading::Program(Block { origin, syntax: "kl1", src: String::new() }),
                    _ => Reading::Other,
                }
            }
            (Reading::Text, None) => Reading::Text,
            (Reading::Program(block), Some(_)) => {
                found.push(block);
                Reading::Text
            }
            (Reading::Program(mut block), None) => {
                block.src.push_str(line);
                block.src.push('\n');
                Reading::Program(block)
            }
            (Reading::Other, Some(_)) => Reading::Text,
            (Reading::Other, None) => Reading::Other,
        };
    }
    assert!(matches!(reading, Reading::Text), "{relative}: a fenced block is not closed");
    found
}

#[test]
fn every_program_in_the_skills_passes_the_checker_and_shows_its_events() {
    let mut files = Vec::new();
    markdown_files(&skills(), &mut files);
    files.sort();
    let dir = scratch("skills");
    let mut programs = 0;
    for file in &files {
        for block in blocks(file) {
            programs += 1;
            // The file name says where the program comes from, for the messages of the test.
            let name = block.origin.replace(['/', '\\', ':'], "_");
            fs::write(dir.join(format!("{name}.{}", block.syntax)), &block.src).unwrap();
        }
    }
    // The skills hold more programs than this; fewer means the blocks were not found.
    assert!(programs >= 15, "only {programs} programs found in {}", skills().display());
    let out = Command::new(BIN).arg("test").arg(&dir).args(["--runs", "2"]).output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "streamlog test failed (status {:?}):\n{stdout}", out.status.code());
    assert!(stdout.contains(&format!("{programs} of {programs} files passed")), "{stdout}");
}

#[test]
fn every_program_in_the_guides_passes_the_checker_and_shows_its_events() {
    // The guides for programmers of related languages (`docs/guides/`) hold their programs
    // to the same rules as the skills.
    let guides = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/guides");
    let mut files = Vec::new();
    markdown_files(&guides, &mut files);
    files.sort();
    let dir = scratch("guides");
    let mut programs = 0;
    for file in &files {
        for block in blocks(file) {
            programs += 1;
            let name = format!("{}_{programs}", file.file_stem().unwrap().to_string_lossy());
            fs::write(dir.join(format!("{name}.{}", block.syntax)), &block.src).unwrap();
        }
    }
    assert!(programs >= 16, "only {programs} programs found in {}", guides.display());
    let out = Command::new(BIN).arg("test").arg(&dir).args(["--runs", "2"]).output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "streamlog test failed (status {:?}):\n{stdout}", out.status.code());
    assert!(stdout.contains(&format!("{programs} of {programs} files passed")), "{stdout}");
}

#[test]
fn streamlog_test_fails_on_a_wrong_expectation_and_on_a_rejected_program() {
    let dir = scratch("streamlog-test");
    let program = "\
:- ext out : ch(int).
main :- out ! 1, out ! 2.
";
    let right = dir.join("right.kl1");
    let wrong = dir.join("wrong.kl1");
    let either = dir.join("either.kl1");
    let rejected = dir.join("rejected.kl1");
    let refused = dir.join("refused.kl1");
    let mistaken = dir.join("mistaken.kl1");
    let input = dir.join("input.kl1");
    fs::write(&right, format!("% events: out!1 out!2 ✓\n{program}")).unwrap();
    fs::write(&wrong, format!("% events: out!2 out!1 ✓\n{program}")).unwrap();
    fs::write(&either, format!("% events: out!2 out!1 ✓\n% events: out!1 out!2 ✓\n{program}")).unwrap();
    fs::write(&rejected, ":- ext out : ch(int).\nmain :- out ! X.\n").unwrap();
    fs::write(
        &refused,
        "% expect-error: is not known to be ground\n:- ext out : ch(int).\nmain :- out ! X.\n",
    )
    .unwrap();
    fs::write(&mistaken, "% expect-error: is never used\n:- ext out : ch(int).\nmain :- out ! X.\n").unwrap();
    fs::write(
        &input,
        "% input: inp?5\n% input: inp 6\n% events: inp?5 out!5 inp?6 out!6\n\
         :- ext inp : ch(int).\n:- ext out : ch(int).\n:- proc loop(+int).\n\
         loop(N) :- inp ? X, out ! X, loop(N).\nmain :- loop(0).\n",
    )
    .unwrap();
    let run = |args: &[&Path]| {
        let out = Command::new(BIN).arg("test").args(args).args(["--runs", "1"]).output().unwrap();
        (out.status.code(), String::from_utf8_lossy(&out.stdout).to_string())
    };
    let (status, stdout) = run(&[&right, &either, &refused, &input]);
    assert_eq!(status, Some(0), "{stdout}");
    assert!(stdout.contains("4 of 4 files passed"), "{stdout}");
    let (status, stdout) = run(&[&right, &wrong]);
    assert_eq!(status, Some(1), "{stdout}");
    assert!(stdout.contains("FAIL") && stdout.contains("wrong.kl1"), "{stdout}");
    let (status, stdout) = run(&[&rejected]);
    assert_eq!(status, Some(1), "{stdout}");
    assert!(stdout.contains("not accepted"), "{stdout}");
    let (status, stdout) = run(&[&mistaken]);
    assert_eq!(status, Some(1), "{stdout}");
    assert!(stdout.contains("no message contains `is never used`"), "{stdout}");
    let (status, _) = run(&[]);
    assert_eq!(status, Some(64));
    let (status, _) = run(&[&dir.join("missing.kl1")]);
    assert_eq!(status, Some(66));
}

#[test]
fn every_skill_has_its_name_and_a_description() {
    let mut names = Vec::new();
    for entry in fs::read_dir(skills()).unwrap() {
        let dir = entry.unwrap().path();
        if !dir.is_dir() {
            continue;
        }
        let dir_name = dir.file_name().unwrap().to_string_lossy().to_string();
        let text =
            fs::read_to_string(dir.join("SKILL.md")).unwrap_or_else(|_| panic!("{dir_name}: no SKILL.md"));
        // A checkout on Windows may end its lines with CR LF.
        let text = text.replace("\r\n", "\n");
        let front = text
            .strip_prefix("---\n")
            .and_then(|rest| rest.split_once("\n---\n"))
            .map(|(front, _)| front)
            .unwrap_or_else(|| panic!("{dir_name}: SKILL.md does not start with a frontmatter block"));
        let field = |key: &str| front.lines().find_map(|l| l.strip_prefix(&format!("{key}:")).map(str::trim));
        assert_eq!(field("name"), Some(dir_name.as_str()), "{dir_name}: `name` differs from the directory");
        let description = field("description").unwrap_or_default();
        assert!(!description.is_empty(), "{dir_name}: no description");
        assert!(description.len() <= 1024, "{dir_name}: the description has {} bytes", description.len());
        names.push(dir_name);
    }
    names.sort();
    assert_eq!(
        names,
        ["streamlog-bulk-queries", "streamlog-embedding", "streamlog-programming", "streamlog-run-and-test"]
    );
}
