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
//! - What the skill streamlog-bulk-queries says about the choice of a form
//!   (`references/choosing-a-form.md`) is held against the engine: a program there prints the
//!   line `% prints:`, and is evaluated as its line `% plan: <predicate>: <way>` or
//!   `% counters: <way>` says. Every way of evaluation has an example.
//! - The manifests of the plugin and of the editor's extension have the version of the
//!   workspace, and every install line names a version that is out.
//! - Every skill has a `name` that is its directory's name and a `description`.
//! - The guide for newcomers (`docs/guides/first-steps*.md`) is followed as its reader would:
//!   a block whose mark names a file (`kl1 desk.kl1`, `text ports.tsv`) is saved under that
//!   name, a program among them has to pass `streamlog test`, and in a block marked `console`
//!   each line `$ …` is run and has to print the lines that follow it. A line `…` stands for
//!   lines left out. Its server is called over TCP as the guide shows. The pages on the language
//!   (`docs/language/`) are followed in the same way.
//!
//! The host program of the skill streamlog-embedding is built and linted with the
//! workspace as the example `embedding` of `streamlog-host`.

mod sockets;
// The names that the command gives the ways of evaluation. One that no example below uses is a warning here.
#[path = "../src/ways.rs"]
mod ways;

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
const FIRST_STEPS: [&str; 4] = [
    "guides/first-steps.md",
    "guides/first-steps-tasks.md",
    "guides/first-steps-knowledge.md",
    "guides/first-steps-systems.md",
];

/// A fenced block of any kind: where it is, the words after its fence, and its lines.
struct Fence {
    origin: String,
    mark: Vec<String>,
    lines: Vec<String>,
}

/// Every fenced block of a page of `docs/`, in order.
fn fences(guide: &str) -> Vec<Fence> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs").join(guide);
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

/// Follows pages as their reader would, all in one directory, and returns how many programs passed
/// their tests and how many commands printed what the page shows.
fn followed(pages: &[&str], dir: &Path) -> (usize, usize) {
    let (mut programs, mut commands) = (0, 0);
    for fence in pages.iter().flat_map(|page| fences(page)) {
        let origin = &fence.origin;
        if let Some(name) = saved(&fence, dir) {
            if fence.mark[0] != "text" {
                programs += 1;
                let out =
                    Command::new(BIN).args(["test", name, "--runs", "2"]).current_dir(dir).output().unwrap();
                assert!(out.status.success(), "{origin}:\n{}", String::from_utf8_lossy(&out.stdout));
            }
        } else if fence.mark == ["console"] {
            let mut lines = fence.lines.as_slice();
            while let Some((line, rest)) = lines.split_first() {
                let command =
                    line.strip_prefix("$ ").unwrap_or_else(|| panic!("{origin}: no command: {line}"));
                let end = rest.iter().position(|l| l.starts_with("$ ")).unwrap_or(rest.len());
                let printed = typed(command, dir);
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
    (programs, commands)
}

#[test]
fn the_first_steps_print_what_the_guide_shows() {
    let (programs, commands) = followed(&FIRST_STEPS, &scratch("first-steps"));
    // The guide has more than these; fewer means that its blocks were not found.
    assert!(programs >= 20 && commands >= 40, "only {programs} programs and {commands} commands");
}

#[test]
fn the_pages_on_the_language_print_what_they_show() {
    let (mut programs, mut commands) = (0, 0);
    for entry in fs::read_dir(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/language")).unwrap()
    {
        let name = entry.unwrap().file_name().to_string_lossy().to_string();
        // The files on the page about the syntax are parts of programs (`documents.rs`).
        if name != "syntax.md" {
            let page = format!("language/{name}");
            let (p, c) = followed(&[page.as_str()], &scratch(&format!("language-{name}")));
            (programs, commands) = (programs + p, commands + c);
        }
    }
    assert!(programs >= 3 && commands >= 1, "only {programs} programs and {commands} commands");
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

/// The value of a line `% <key>: <value>` of a program.
fn told<'a>(src: &'a str, key: &str) -> Option<&'a str> {
    src.lines().find_map(|l| l.strip_prefix("% ")?.strip_prefix(key)?.strip_prefix(':').map(str::trim))
}

/// The ways of the component of `pred` in a report of `run --bulk-report`: the lines between the one
/// that names the component and its first clause that begin with the name of a way.
fn ways_of(report: &str, pred: &str) -> Vec<&'static str> {
    let of_it = |l: &&str| {
        l.starts_with("component ")
            && l.split_once(": ").is_some_and(|(_, names)| names.split(", ").any(|n| n == pred))
    };
    let mut lines = report.lines().skip_while(|l| !of_it(l));
    assert!(lines.next().is_some(), "no component of `{pred}`:\n{report}");
    let own = lines.take_while(|l| !l.starts_with("component "));
    let named = |l: &str| {
        [ways::DENSE, ways::EACH_VALUE, ways::BY_ROWS, ways::BY_INDEX].into_iter().find(|way| {
            l.strip_prefix("  ")
                .and_then(|l| l.strip_prefix(way))
                .is_some_and(|rest| rest.starts_with([':', ',']))
        })
    };
    own.filter_map(named).collect()
}

/// How many relation instances were computed in a way, by the report of `run --counters`.
fn instances(report: &str, way: &str) -> u64 {
    let line = report.lines().find(|l| l.contains("relation instances:")).expect("a line on instances");
    let before = line.split_once(way).unwrap_or_else(|| panic!("no `{way}` in {line}")).0;
    before.trim_end().rsplit([' ', '(']).next().unwrap().parse().unwrap()
}

#[test]
fn the_forms_to_choose_from_are_evaluated_as_the_skill_says() {
    let page = skills().join("streamlog-bulk-queries/references/choosing-a-form.md");
    let dir = scratch("forms");
    let mut shown = Vec::new();
    for block in blocks(&page) {
        let origin = &block.origin;
        let file = dir.join(format!("{}.{}", origin.replace(['/', '\\', ':'], "_"), block.syntax));
        fs::write(&file, &block.src).unwrap();
        let out = Command::new(BIN)
            .arg("run")
            .arg(&file)
            .args(["--bulk-report", "--counters"])
            .stdin(Stdio::null())
            .output()
            .unwrap();
        let (printed, report) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "{origin}: status {:?}\n{report}", out.status.code());
        assert_eq!(Some(printed.trim()), told(&block.src, "prints"), "{origin}");
        match (told(&block.src, "plan"), told(&block.src, "counters")) {
            (Some(plan), None) => {
                let (pred, way) =
                    plan.split_once(": ").unwrap_or_else(|| panic!("{origin}: `% plan: {plan}`"));
                let ways = ways_of(&report, pred);
                let expected = if way == "joins" { Vec::new() } else { vec![way] };
                assert_eq!(ways, expected, "{origin}: the ways of `{pred}`\n{report}");
                shown.push(way.to_string());
            }
            (None, Some(way)) => {
                assert!(instances(&report, way) > 0, "{origin}: nothing computed `{way}`\n{report}");
                shown.push(way.to_string());
            }
            _ => panic!("{origin}: a program there needs one line `% plan:` or `% counters:`"),
        }
    }
    for way in [
        "joins",
        ways::DENSE,
        ways::EACH_VALUE,
        ways::BY_ROWS,
        ways::BY_INDEX,
        ways::IN_PART,
        ways::THROUGH,
        ways::FOLLOWED,
    ] {
        assert!(shown.iter().any(|s| s == way), "{}: no example for `{way}`", page.display());
    }
}

/// The version that follows `before` wherever it stands in a text.
fn versions_after<'a>(text: &'a str, before: &str) -> Vec<&'a str> {
    let end = |c: char| !(c.is_ascii_alphanumeric() || c == '.' || c == '-');
    text.split(before).skip(1).map(|rest| rest.split(end).next().unwrap()).collect()
}

#[test]
fn the_plugin_and_the_install_lines_name_a_version_that_is_there() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let version = env!("CARGO_PKG_VERSION");
    let read = |path: &Path| fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    for manifest in [
        ".claude/.claude-plugin/plugin.json",
        ".claude-plugin/marketplace.json",
        "editors/vscode/package.json",
    ] {
        let text = read(&root.join(manifest));
        assert_eq!(versions_after(&text, "\"version\": \""), [version], "{manifest}");
    }
    // Between two releases the workspace is ahead of what can be installed: the last one with a date.
    let changelog = read(&root.join("CHANGELOG.md"));
    let released = versions_after(&changelog, "\n## [").into_iter().find(|v| *v != "Unreleased").unwrap();
    let mut files = vec![root.join("README.md"), root.join("SECURITY.md")];
    for folder in ["docs", ".claude/skills"] {
        markdown_files(&root.join(folder), &mut files);
    }
    for package in ["streamlog", "streamlog-host"] {
        files.push(root.join(format!("crates/{package}/README.md")));
    }
    let mut lines = 0;
    for file in files {
        let text = read(&file);
        for before in
            ["cargo install streamlog --version ", "streamlog-host = \"=", "cargo add streamlog-host@="]
        {
            for named in versions_after(&text, before) {
                lines += 1;
                assert!(named == released || named == version, "{}: `{before}{named}`", file.display());
            }
        }
    }
    assert!(lines >= 9, "only {lines} install lines found");
}
