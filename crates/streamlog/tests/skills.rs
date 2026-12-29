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
//! - The guide for newcomers (`docs/guides/first-steps*.md`) is followed as its reader would:
//!   a block whose mark names a file (`kl1 desk.kl1`, `text ports.tsv`) is saved under that
//!   name, a program among them has to pass `streamlog test`, and in a block marked `console`
//!   each line `$ …` is run and has to print the lines that follow it. A line `…` stands for
//!   lines left out. Its server is called over TCP as the guide shows.
//!
//! The host program of the skill streamlog-embedding is built and linted with the
//! workspace as the example `embedding` of `streamlog-host`.

mod sockets;

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use sockets::Server;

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
    files.push(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../README.md"));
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

/// The parts of the guide for newcomers, in the order in which they are read: a later one uses
/// the files of those before it.
const FIRST_STEPS: [&str; 4] =
    ["first-steps.md", "first-steps-tasks.md", "first-steps-knowledge.md", "first-steps-systems.md"];

/// A fenced block of any kind: where it is, the words after its fence, and its lines.
struct Fence {
    origin: String,
    mark: Vec<String>,
    lines: Vec<String>,
}

/// Every fenced block of a guide, in order.
fn fences(guide: &str) -> Vec<Fence> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/guides").join(guide);
    let text = fs::read_to_string(path).unwrap();
    let mut found = Vec::new();
    let mut open: Option<Fence> = None;
    for (index, line) in text.lines().enumerate() {
        match (line.strip_prefix("```"), &mut open) {
            (Some(mark), None) => {
                let mark = mark.split_whitespace().map(str::to_string).collect();
                open = Some(Fence { origin: format!("{guide}:{}", index + 1), mark, lines: Vec::new() });
            }
            (Some(_), Some(_)) => found.extend(open.take()),
            (None, Some(fence)) => fence.lines.push(line.to_string()),
            (None, None) => {}
        }
    }
    assert!(open.is_none(), "{guide}: a fenced block is not closed");
    found
}

/// Saves a block whose mark names a file, and returns the name.
fn saved<'a>(fence: &'a Fence, dir: &Path) -> Option<&'a str> {
    let [_, name] = fence.mark.as_slice() else { return None };
    fs::write(dir.join(name), fence.lines.join("\n") + "\n").unwrap();
    Some(name)
}

/// The words of a command line; single quotes keep spaces and signs together.
fn words(line: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut word: Option<String> = None;
    let mut quoted = false;
    for c in line.chars() {
        match c {
            '\'' => {
                quoted = !quoted;
                word.get_or_insert_default();
            }
            ' ' if !quoted => found.extend(word.take()),
            _ => word.get_or_insert_default().push(c),
        }
    }
    assert!(!quoted, "a quote is not closed: {line}");
    found.extend(word);
    found
}

/// Runs a command line of the guide and returns the lines that it prints, on both outputs in
/// the order in which they come. It is `streamlog …`, perhaps with `printf '…' |` or
/// `echo '…' |` before it; no shell takes part, so that Windows runs it as well.
fn typed(line: &str, dir: &Path) -> Vec<String> {
    let mut words = words(line);
    let mut input = String::new();
    if let Some(pipe) = words.iter().position(|w| w == "|") {
        let sender: Vec<String> = words.drain(..=pipe).collect();
        input = match [sender[0].as_str(), sender[1].as_str()] {
            ["printf", text] => text.replace("\\n", "\n"),
            ["echo", text] => format!("{text}\n"),
            _ => panic!("the test does not know this command: {line}"),
        };
    }
    assert_eq!(words.remove(0), "streamlog", "the test does not know this command: {line}");
    // The examples are run in a clone, from its top directory.
    let in_clone = words.iter().any(|w| w.starts_with("examples/"));
    let place =
        if in_clone { PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..") } else { dir.to_path_buf() };
    let (given, printed) = (dir.join("given.txt"), dir.join("printed.txt"));
    fs::write(&given, input).unwrap();
    fs::write(&printed, "").unwrap();
    let both = fs::OpenOptions::new().append(true).open(&printed).unwrap();
    Command::new(BIN)
        .args(&words)
        .current_dir(place)
        .stdin(fs::File::open(&given).unwrap())
        .stdout(both.try_clone().unwrap())
        .stderr(both)
        .status()
        .unwrap();
    fs::read_to_string(&printed).unwrap().lines().map(str::to_string).collect()
}

/// Whether the lines printed are the lines shown, where a line `…` stands for any lines.
fn shows(shown: &[String], printed: &[String]) -> bool {
    match shown.split_first() {
        None => printed.is_empty(),
        Some((line, rest)) if line == "…" => (0..=printed.len()).any(|n| shows(rest, &printed[n..])),
        Some((line, rest)) => {
            // A path of the examples has the other separator on Windows.
            let same = |a: &str, b: &str| a == b || cfg!(windows) && a == b.replace('\\', "/");
            printed.first().is_some_and(|p| same(line, p)) && shows(rest, &printed[1..])
        }
    }
}

/// Whether a run printed what the guide shows. A `caught(…)` tells of a failure inside a group, and
/// often of one that runs beside the program, such as the host's own server: it may come between any
/// other lines, or after them. All others stand in the order shown.
fn agrees(shown: &[String], printed: &[String]) -> bool {
    let parts = |lines: &[String]| {
        let (mut caught, rest): (Vec<String>, Vec<String>) =
            lines.iter().cloned().partition(|l| l.starts_with("caught("));
        caught.sort_unstable();
        (caught, rest)
    };
    let ((shown_caught, shown_rest), (caught, rest)) = (parts(shown), parts(printed));
    shows(shown, printed) || shown_caught == caught && shows(&shown_rest, &rest)
}

#[test]
fn a_caught_failure_may_come_at_another_place() {
    let lines = |text: &str| text.split(' ').map(str::to_string).collect::<Vec<_>>();
    let shown = lines("a caught(fail) caught(x) b");
    for (printed, same) in [
        ("a caught(fail) caught(x) b", true),
        ("a caught(fail) b caught(x)", true),
        ("caught(x) a b caught(fail)", true),
        ("b caught(fail) caught(x) a", false),
        ("a caught(fail) b", false),
        ("a caught(fail) caught(x) caught(x) b", false),
        ("a caught(fail) caught(y) b", false),
    ] {
        assert_eq!(agrees(&shown, &lines(printed)), same, "{printed}");
    }
}

#[test]
fn the_first_steps_print_what_the_guide_shows() {
    let dir = scratch("first-steps");
    let (mut programs, mut commands) = (0, 0);
    for fence in FIRST_STEPS.iter().flat_map(|part| fences(part)) {
        let origin = &fence.origin;
        if let Some(name) = saved(&fence, &dir) {
            if fence.mark[0] != "text" {
                programs += 1;
                let out =
                    Command::new(BIN).args(["test", name, "--runs", "2"]).current_dir(&dir).output().unwrap();
                assert!(out.status.success(), "{origin}:\n{}", String::from_utf8_lossy(&out.stdout));
            }
        } else if fence.mark == ["console"] {
            let mut lines = fence.lines.as_slice();
            while let Some((line, rest)) = lines.split_first() {
                let command =
                    line.strip_prefix("$ ").unwrap_or_else(|| panic!("{origin}: no command: {line}"));
                let end = rest.iter().position(|l| l.starts_with("$ ")).unwrap_or(rest.len());
                let printed = typed(command, &dir);
                assert!(
                    agrees(&rest[..end], &printed),
                    "{origin}: $ {command}\nthe guide shows:\n{}\nit prints:\n{}",
                    rest[..end].join("\n"),
                    printed.join("\n")
                );
                commands += 1;
                lines = &rest[end..];
            }
        }
    }
    // The guide has more than these; fewer means that its blocks were not found.
    assert!(programs >= 20 && commands >= 40, "only {programs} programs and {commands} commands");
}

#[test]
fn the_harbour_of_the_first_steps_answers_its_callers() {
    let dir = scratch("first-steps-harbour");
    let mut log = Vec::new();
    for fence in FIRST_STEPS.iter().flat_map(|part| fences(part)) {
        if saved(&fence, &dir).is_none()
            && fence.lines.first().is_some_and(|l| l.starts_with("log!listening"))
        {
            log = fence.lines;
        }
    }
    // The system chooses the port: the one of the guide may be taken.
    let harbour = dir.join("harbour.kl1");
    let program = fs::read_to_string(&harbour).unwrap();
    assert!(program.contains("\"127.0.0.1:7000\""));
    fs::write(&harbour, program.replace("127.0.0.1:7000", "127.0.0.1:0")).unwrap();
    let mut server =
        Server::start_with(&["run", "--inputs", "eager"], harbour.to_str().unwrap(), &[], Stdio::piped());
    let mut said = vec!["log!listening(\"127.0.0.1:7000\")".to_string()];

    let everywhere = "alva brim cray dunn eday\n";
    let mut first = server.client();
    assert_eq!(first.ask("dunn\n"), everywhere);
    let mut master = server.child.stdin.take().unwrap();
    master.write_all(b"cancel?pair(\"dunn\",\"cray\")\n").unwrap();
    // The line of the harbour master and the caller's come by different ways.
    let start = Instant::now();
    while first.ask("dunn\n") != "nowhere\n" {
        assert!(start.elapsed() < Duration::from_secs(20), "the ferry is still not cancelled");
    }
    assert_eq!(first.ask("brim\n"), everywhere);
    assert_eq!(first.try_ask("atlantis\n"), None);
    // The harbour says that the first caller is gone, and serves the second.
    said.extend((0..2).map(|_| server.line()));
    let mut second = server.client();
    assert_eq!(second.ask("fara\n"), everywhere);
    drop(second);
    said.extend((0..2).map(|_| server.line()));

    // What was caught stands on standard error; a terminal shows both, as the guide does.
    server.child.kill().unwrap();
    let (_, rest, caught) = server.end();
    assert_eq!(rest, "");
    let (noted, logged): (Vec<String>, Vec<String>) = log.into_iter().partition(|l| l.starts_with("caught"));
    assert_eq!(said, logged);
    assert_eq!(caught.lines().collect::<Vec<_>>(), noted);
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
