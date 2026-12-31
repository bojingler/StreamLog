//! The compatibility corpus (`corpus/`): programs that were accepted when it was recorded, each with
//! the traces it may show, and this version held to them. `corpus/README.md` says what is recorded,
//! why, and what these tests cannot find.
//!
//! - The files of the corpus are those of its index, unchanged, and those that `1.0.0-beta.1` was made
//!   with are all there.
//! - Every program is accepted, by the checker and by both machines.
//! - The reference machine shows, of a program whose runs were all recorded, those traces and no
//!   others; of any other program it still admits each recorded trace.
//! - What the parallel runtime shows, under three configurations, is in the record, or else, where the
//!   record does not have every run, admitted by the reference machine.
//! - The same for the command `streamlog run <file> --trace`, with the exit status that goes with the
//!   trace: the way of running a program that `docs/language/syntax.md` promises.
//!
//! Programs that are new are added with
//!
//! ```text
//! cargo test --release -p streamlog --test corpus -- --ignored record_what_is_new --nocapture
//! ```

mod format;
mod machines;
mod recorder;

use format::{
    GROUPS, INDEX, Record, SEAL, Traces, broken, corpus, indexed, labels, listed, record_file, records,
};
use machines::{
    Subject, TESTING, WATCHDOG, configurations, ending, judge_reference, judge_run, most_events, status,
};
use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::process::{Child, Command, Output, Stdio};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};
use streamlog_core::Include;

/// What to do when a test here fails.
const WHAT_NOW: &str = "\
A program that was accepted has changed its meaning, or is refused. That breaks the promise of\n\
docs/language/syntax.md (What Beta promises): mend the version, not the record. corpus/README.md says when a\n\
record may change.";

/// Applies `judge` to the records of a group that fall to this part of `parts`, and fails with
/// every record that it does not pass.
fn hold(group: &str, part: usize, parts: usize, judge: impl Fn(&Record) -> Result<(), String> + Sync) {
    let records = records(&corpus(), Some(group)).unwrap_or_else(|why| panic!("{why}"));
    assert!(!records.is_empty(), "the corpus has no records of the group `{group}`");
    let started = Instant::now();
    let mut failures: Vec<String> = Vec::new();
    for record in records.iter().skip(part).step_by(parts) {
        // A version with a grave fault may take its time with every program.
        if !failures.is_empty() && started.elapsed() > WATCHDOG {
            failures.push(format!("(the records from {} on were not tried)", record_file(&record.name)));
            break;
        }
        if let Err(why) = judge(record) {
            failures.push(format!("{} (from {}): {why}", record_file(&record.name), record.origin));
        }
    }
    assert!(
        failures.is_empty(),
        "records of `{group}` that do not hold:\n\n{}\n\n{WHAT_NOW}",
        failures.join("\n")
    );
}

fn subject(record: &Record) -> Result<Subject, String> {
    Subject::new(&record.path(&corpus()), &record.inputs)
}

fn reference(record: &Record) -> Result<(), String> {
    let subject = subject(record)?;
    streamlog_core::deep(|| judge_reference(record, &subject, &TESTING))
}

fn runtime(record: &Record) -> Result<(), String> {
    let subject = subject(record)?;
    if matches!(record.traces, Traces::None { .. }) {
        return Ok(());
    }
    streamlog_core::deep(|| {
        for (what, config) in configurations() {
            let shown =
                subject.runtime(config, most_events(record)).map_err(|why| format!("{what}: {why}"))?;
            judge_run(record, &subject, shown, &TESTING).map_err(|why| format!("{what}: {why}"))?;
        }
        Ok(())
    })
}

/// `streamlog run <file> --trace` with the inputs of the record on standard input. Left out are the
/// programs whose runs do not end, and those that include the module `host`: this command answers
/// their requests from the clock and the files of the machine it runs on.
fn command(record: &Record) -> Result<(), String> {
    let ends = match &record.traces {
        Traces::Every(_) => true,
        Traces::Some { begins, .. } => begins.is_empty(),
        Traces::None { .. } => false,
    };
    let subject = subject(record)?;
    let host = |i: &Include| matches!(i, Include::Module(m) if m.as_str() == "host");
    if !ends || subject.prog.sources.includes.iter().any(host) {
        return Ok(());
    }
    let mut child = Command::new(env!("CARGO_BIN_EXE_streamlog"))
        .arg("run")
        .arg(record.path(&corpus()))
        .arg("--trace")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("`streamlog run` does not start: {e}"))?;
    let input: String = record.inputs.iter().map(|line| format!("{line}\n")).collect();
    // A run that needs none of them may have ended by now: its trace says whether that is right.
    let _ = child.stdin.take().expect("its standard input").write_all(input.as_bytes());
    let out = output(child)?;
    let shown = String::from_utf8_lossy(&out.stdout).lines().collect::<Vec<_>>().join(" ");
    let told = || String::from_utf8_lossy(&out.stderr).lines().take(5).collect::<Vec<_>>().join(" / ");
    let trace = labels(&subject.prog, &shown)
        .map_err(|why| format!("`streamlog run --trace` shows `{shown}`: {why}; it says: {}", told()))?;
    if out.status.code() != Some(status(&trace)) {
        return Err(format!(
            "`streamlog run --trace` shows `{shown}` and ends with {}, not with status {}; it says: {}",
            out.status,
            status(&trace),
            told()
        ));
    }
    let ending = ending(&trace);
    streamlog_core::deep(|| judge_run(record, &subject, (trace, ending), &TESTING))
        .map_err(|why| format!("`streamlog run --trace`: {why}"))
}

/// What a process writes until it ends; one that has not ended after a while is stopped.
fn output(mut child: Child) -> Result<Output, String> {
    fn read(from: Option<impl Read + Send + 'static>) -> JoinHandle<Vec<u8>> {
        let mut from = from.expect("a pipe");
        std::thread::spawn(move || {
            let mut bytes = Vec::new();
            let _ = from.read_to_end(&mut bytes);
            bytes
        })
    }
    let (stdout, stderr) = (read(child.stdout.take()), read(child.stderr.take()));
    let started = Instant::now();
    let mut pause = Duration::from_millis(1);
    let status = loop {
        match child.try_wait().map_err(|e| e.to_string())? {
            Some(status) => break status,
            None if started.elapsed() > WATCHDOG => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(format!("`streamlog run --trace` has not ended after {WATCHDOG:?}"));
            }
            None => std::thread::sleep(pause),
        }
        pause = (pause * 2).min(Duration::from_millis(50));
    };
    let bytes = |thread: JoinHandle<Vec<u8>>| thread.join().expect("the thread that reads a pipe");
    Ok(Output { status, stdout: bytes(stdout), stderr: bytes(stderr) })
}

/// One test for each group and way of running, some in parts, so that they share the cores.
macro_rules! tests {
    ($($way:ident { $($name:ident: $group:literal, $part:literal of $parts:literal;)* })*) => {
        /// The groups that the tests of each way of running cover, with their parts.
        const COVERED: &[(&str, &str, usize, usize)] =
            &[$($((stringify!($way), $group, $part, $parts),)*)*];
        $(mod $way {
            $(#[test]
            fn $name() {
                super::hold($group, $part - 1, $parts, super::$way);
            })*
        })*
    };
}

tests! {
    reference {
        conformance: "conformance", 1 of 1;
        examples_1: "examples", 1 of 4;
        examples_2: "examples", 2 of 4;
        examples_3: "examples", 3 of 4;
        examples_4: "examples", 4 of 4;
        library: "library", 1 of 1;
        skills: "skills", 1 of 1;
        guides: "guides", 1 of 1;
        syntax: "syntax", 1 of 1;
        edits: "edits", 1 of 1;
    }
    runtime {
        conformance: "conformance", 1 of 1;
        examples: "examples", 1 of 1;
        library: "library", 1 of 1;
        skills: "skills", 1 of 1;
        guides: "guides", 1 of 1;
        syntax: "syntax", 1 of 1;
        edits: "edits", 1 of 1;
    }
    command {
        conformance: "conformance", 1 of 1;
        examples: "examples", 1 of 1;
        library: "library", 1 of 1;
        skills: "skills", 1 of 1;
        guides: "guides", 1 of 1;
        syntax: "syntax", 1 of 1;
        edits: "edits", 1 of 1;
    }
}

/// The tests above leave out no group and no part of one.
#[test]
fn every_group_is_held_in_every_way() {
    let mut parts: BTreeMap<(&str, &str), Vec<(usize, usize)>> = BTreeMap::new();
    for (way, group, part, of) in COVERED {
        parts.entry((way, group)).or_default().push((*part, *of));
    }
    for way in ["reference", "runtime", "command"] {
        for group in GROUPS {
            let have = parts.get(&(way, group)).unwrap_or_else(|| panic!("no test holds `{group}` ({way})"));
            let all: Vec<(usize, usize)> = (1..=have.len()).map(|part| (part, have.len())).collect();
            assert_eq!(have, &all, "the parts of `{group}` ({way})");
        }
    }
}

/// The files are those of the index. A trace dropped from a record that does not have every run would
/// go unseen without this, and so would a program that is taken out with its record.
#[test]
fn the_corpus_is_as_it_was_recorded() {
    let corpus = corpus();
    let index = fs::read_to_string(corpus.join(INDEX)).expect("the index of the corpus");
    let listed = listed(&index);
    let mut wrong = broken(&corpus, &listed);
    let new = indexed(&corpus).into_iter().filter(|f| !listed.contains_key(f.as_str()));
    wrong.extend(new.map(|f| format!("{f} is not in the index")));
    assert!(
        wrong.is_empty(),
        "the corpus is not what was recorded:\n{}\n\nIf only line ends differ, the checkout has changed \
         them (.gitattributes keeps them). corpus/README.md says when a record may change.",
        wrong.join("\n")
    );
    // Every record is read in full, and names a program that is there.
    let records = records(&corpus, None).unwrap_or_else(|why| panic!("{why}"));
    for record in &records {
        let text = fs::read_to_string(corpus.join(record_file(&record.name))).unwrap();
        assert_eq!(record.to_text(), text, "{}", record.name);
        assert!(record.path(&corpus).is_file(), "{}: no program `{}`", record.name, record.program);
        assert!(GROUPS.contains(&record.group()), "{}: no group of the corpus", record.name);
    }
}

/// What Beta was made with is there and unchanged, whatever was added since. The index alone would not
/// tell: whoever changes a record can write the index anew.
#[test]
fn the_records_of_beta_are_kept() {
    let corpus = corpus();
    let seal = fs::read_to_string(corpus.join(SEAL)).expect("the seal of the corpus");
    let sealed = listed(&seal);
    assert!(sealed.len() > 1000, "the seal lists {} files", sealed.len());
    let wrong = broken(&corpus, &sealed);
    assert!(wrong.is_empty(), "records that Beta promised:\n{}\n\n{WHAT_NOW}", wrong.join("\n"));
}

/// The recorder adds and never replaces: a program that has changed keeps its record, a new one comes
/// with all its files, and the sample of edits stays as it is.
#[test]
fn the_recorder_only_adds() {
    let dir = std::env::temp_dir().join(format!("streamlog-only-adds-{}", std::process::id()));
    let write = |file: &str, text: &str| {
        let path = dir.join(file);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    };
    let record = |origin: &str, program: &str, trace: &str| {
        format!("origin: {origin}\nprogram: {program}\nruns: every\ntrace: {trace}\n")
    };
    write("old/examples/a.kl1", "one");
    write("old/examples/a.traces", &record("line 1", "a.kl1", "out!1 ✓"));
    write("old/examples/b.kl1", "same");
    write("old/examples/b.traces", &record("line 2", "b.kl1", "out!2 ✓"));
    write("old/edits/e1.kl1", "edit");
    write("old/edits/e1.traces", &record("seed 1", "e1.kl1", "out!3 ✓"));
    write("new/examples/a.kl1", "another");
    write("new/examples/a.traces", &record("line 1", "a.kl1", "out!9 ✓"));
    write("new/examples/b.kl1", "same");
    write("new/examples/b.traces", &record("line 7", "b.kl1", "out!2 ✓"));
    write("new/examples/c/c.kl1", "with a file");
    write("new/examples/c/part/rows.tsv", "1");
    write("new/examples/c.traces", &record("line 3", "c/c.kl1", "out!4 ✓"));
    write("new/edits/e2.kl1", "edit");
    write("new/edits/e2.traces", &record("seed 2", "e2.kl1", "out!5 ✓"));
    let before: BTreeMap<String, Vec<u8>> = format::files_below(&dir.join("old"))
        .into_iter()
        .map(|f| (f.clone(), fs::read(dir.join("old").join(f)).unwrap()))
        .collect();
    let (added, kept) = recorder::add(&dir.join("new"), &dir.join("old"));
    assert_eq!((added, kept), (vec!["examples/c".to_string()], vec!["examples/a".to_string()]));
    let after = format::files_below(&dir.join("old"));
    for (file, bytes) in &before {
        assert_eq!(&fs::read(dir.join("old").join(file)).unwrap(), bytes, "{file}");
    }
    let new: Vec<&String> = after.iter().filter(|f| !before.contains_key(*f)).collect();
    assert_eq!(new, ["examples/c.traces", "examples/c/c.kl1", "examples/c/part/rows.tsv"]);
    fs::remove_dir_all(&dir).unwrap();
}

/// Adds to `corpus/` the programs of the repository that it does not have yet (corpus/README.md,
/// *Recording*). What is recorded there stays as it is.
#[test]
#[ignore = "adds to corpus/"]
fn record_what_is_new() {
    recorder::record_new(&corpus());
}
