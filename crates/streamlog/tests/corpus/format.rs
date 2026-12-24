//! The records of the corpus as text, and its index. `corpus/README.md` describes both.

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use streamlog_core::{ErrorValue, Label, Outcome, Program, Symbol, Term};
use streamlog_syntax::parse_written_value;

/// The directory of the corpus in the repository.
pub fn corpus() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../corpus")
}

/// The groups of the corpus, by where their programs come from: a directory each.
pub const GROUPS: [&str; 7] = ["conformance", "examples", "library", "skills", "guides", "syntax", "edits"];

/// The name of the index, which lists every other file of the corpus but the document.
pub const INDEX: &str = "index.txt";

/// The name of the seal: the files of the corpus with their checksums as `1.0.0-beta.1` was made with
/// them. Beta promised these programs and traces, so no line of it is ever untrue.
pub const SEAL: &str = "beta.txt";

/// The extension of a record.
const EXTENSION: &str = "traces";

/// One accepted program with the traces it may show.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Record {
    /// `conformance/B1`: its group and its name, which is that of its file.
    pub name: String,
    /// Where the program came from when it was recorded.
    pub origin: String,
    /// The file of the program, relative to the directory of the group.
    pub program: String,
    /// The lines of standard input.
    pub inputs: Vec<String>,
    pub traces: Traces,
}

/// What a record says of the traces of its program, each written as [`show`] writes it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Traces {
    /// Every run ends, and these are the traces of all runs.
    Every(BTreeSet<String>),
    /// The program has more runs than were explored, or runs that never end.
    Some {
        /// Whole traces: some run shows this and then ends, or waits for ever.
        whole: BTreeSet<String>,
        /// Beginnings: some run shows this and then goes on.
        begins: BTreeSet<String>,
        /// Why not every run was explored.
        because: String,
    },
    /// Nothing but that the program is accepted.
    None {
        /// Why no run can be recorded.
        because: String,
    },
}

impl Record {
    pub fn group(&self) -> &str {
        self.name.split('/').next().expect("the part before the slash")
    }

    /// The program in the corpus: its file, or its directory if other files belong to it.
    pub fn program_entry(&self) -> String {
        format!("{}/{}", self.group(), self.program.split('/').next().expect("the part before the slash"))
    }

    /// The file of the program.
    pub fn path(&self, corpus: &Path) -> PathBuf {
        corpus.join(self.group()).join(&self.program)
    }

    pub fn to_text(&self) -> String {
        let mut out = format!("origin: {}\nprogram: {}\n", self.origin, self.program);
        for line in &self.inputs {
            out.push_str(&format!("input: {line}\n"));
        }
        match &self.traces {
            Traces::Every(traces) => {
                out.push_str("runs: every\n");
                for t in traces {
                    out.push_str(&format!("trace: {}\n", written(t)));
                }
            }
            Traces::Some { whole, begins, because } => {
                out.push_str(&format!("runs: some\nbecause: {because}\n"));
                for t in whole {
                    out.push_str(&format!("trace: {}\n", written(t)));
                }
                for t in begins {
                    out.push_str(&format!("begins: {}\n", written(t)));
                }
            }
            Traces::None { because } => out.push_str(&format!("runs: none\nbecause: {because}\n")),
        }
        out
    }

    /// Reads a record. A line that is none of a record is an error: what is not read would be
    /// a promise that nobody checks.
    pub fn parse(name: &str, text: &str) -> Result<Record, String> {
        let (mut origin, mut program, mut runs, mut because) = (None, None, None, None);
        let (mut inputs, mut whole, mut begins) = (Vec::new(), BTreeSet::new(), BTreeSet::new());
        for (n, line) in text.lines().enumerate() {
            let bad = |why: &str| format!("{name}, line {}: {why}: `{line}`", n + 1);
            let (key, value) = line.split_once(": ").ok_or_else(|| bad("not `key: value`"))?;
            let value = value.to_string();
            let trace = |v: String| if v == "none" { String::new() } else { v };
            let once = |slot: &mut Option<String>, value: String| match slot.replace(value) {
                None => Ok(()),
                Some(_) => Err(bad("said twice")),
            };
            match key {
                "origin" => once(&mut origin, value)?,
                "program" => once(&mut program, value)?,
                "runs" => once(&mut runs, value)?,
                "because" => once(&mut because, value)?,
                "input" => inputs.push(value),
                "trace" if whole.insert(trace(value.clone())) => {}
                "begins" if begins.insert(trace(value.clone())) => {}
                "trace" | "begins" => return Err(bad("said twice")),
                _ => return Err(bad("no line of a record")),
            }
        }
        let need = |what: &str, v: Option<String>| v.ok_or_else(|| format!("{name}: no `{what}:` line"));
        let traces = match (need("runs", runs)?.as_str(), because) {
            ("every", None) if begins.is_empty() && !whole.is_empty() => Traces::Every(whole),
            ("some", Some(because)) if !(whole.is_empty() && begins.is_empty()) => {
                Traces::Some { whole, begins, because }
            }
            ("none", Some(because)) if whole.is_empty() && begins.is_empty() => Traces::None { because },
            (runs, _) => return Err(format!("{name}: its lines do not go with `runs: {runs}`")),
        };
        Ok(Record {
            name: name.to_string(),
            origin: need("origin", origin)?,
            program: need("program", program)?,
            inputs,
            traces,
        })
    }
}

/// A trace on its line: that of a run that shows nothing, and waits, is `none`.
fn written(trace: &str) -> &str {
    if trace.is_empty() { "none" } else { trace }
}

/// A trace as `streamlog run --trace` shows it, its lines joined by spaces.
pub fn show(trace: &[Label]) -> String {
    trace.iter().map(ToString::to_string).collect::<Vec<_>>().join(" ")
}

/// The events of a trace written by [`show`]. A space inside a string is no end of an event.
pub fn events(trace: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let (mut start, mut quoted, mut escaped) = (0, false, false);
    for (i, c) in trace.char_indices() {
        match c {
            _ if escaped => escaped = false,
            '\\' if quoted => escaped = true,
            '"' => quoted = !quoted,
            ' ' if !quoted => {
                out.push(&trace[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    if start < trace.len() {
        out.push(&trace[start..]);
    }
    out
}

/// The labels of a trace written by [`show`]. Its values are read as a later version reads a
/// written value.
pub fn labels(prog: &Program, trace: &str) -> Result<Vec<Label>, String> {
    events(trace).into_iter().map(|e| label(prog, e)).collect()
}

fn label(prog: &Program, event: &str) -> Result<Label, String> {
    let error = |inner: &str| error_value(inner).ok_or_else(|| format!("`{event}` names no error value"));
    let inside = |open: &str| event.strip_prefix(open).and_then(|rest| rest.strip_suffix(')'));
    match event {
        "✓" => return Ok(Label::Halt(Outcome::Completed)),
        "δ" => return Ok(Label::Halt(Outcome::Deadlocked)),
        _ => {}
    }
    if let Some(inner) = inside("err(") {
        return Ok(Label::Err(error(inner)?));
    }
    if let Some(inner) = inside("caught(") {
        return Ok(Label::Caught(error(inner)?));
    }
    // The name of a channel holds neither sign; the value may hold both.
    let at = event.find(['!', '?']).ok_or_else(|| format!("`{event}` is no event"))?;
    let (channel, value) = (Symbol::new(&event[..at]), &event[at + 1..]);
    let value: Term = parse_written_value(prog, value).map_err(|d| format!("`{event}`: {d}"))?.strip();
    Ok(if event[at..].starts_with('!') { Label::Out(channel, value) } else { Label::In(channel, value) })
}

fn error_value(s: &str) -> Option<ErrorValue> {
    Some(match s {
        "fail" => ErrorValue::Fail,
        "closed" => ErrorValue::Closed,
        "dropped" => ErrorValue::Dropped,
        "aborted" => ErrorValue::Aborted,
        _ => {
            let inner = s.strip_prefix("poisoned(")?.strip_suffix(')')?;
            ErrorValue::Poisoned(Box::new(error_value(inner)?))
        }
    })
}

/// The files below a directory, as paths relative to it with `/` between their parts, sorted.
pub fn files_below(dir: &Path) -> Vec<String> {
    fn walk(dir: &Path, before: &str, out: &mut Vec<String>) {
        for entry in fs::read_dir(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display())) {
            let entry = entry.expect("an entry of a directory");
            let name = entry.file_name().to_string_lossy().to_string();
            // What a file manager or an editor leaves is no file of the corpus.
            if name.starts_with('.') {
                continue;
            }
            let path = format!("{before}{name}");
            if entry.path().is_dir() {
                walk(&entry.path(), &format!("{path}/"), out);
            } else {
                out.push(path);
            }
        }
    }
    let mut out = Vec::new();
    walk(dir, "", &mut out);
    out.sort();
    out
}

/// The files that the index lists: all but itself, the seal and the document.
pub fn indexed(corpus: &Path) -> Vec<String> {
    files_below(corpus).into_iter().filter(|f| f != INDEX && f != SEAL && f != "README.md").collect()
}

/// The files that the index or the seal lists, with their checksums.
pub fn listed(text: &str) -> BTreeMap<&str, &str> {
    text.lines()
        .filter(|l| !l.starts_with('%'))
        .map(|l| l.split_once(' ').unwrap_or_else(|| panic!("a list of files has the line `{l}`")))
        .map(|(sum, file)| (file, sum))
        .collect()
}

/// What of the files in `list` is gone from the corpus or has changed.
pub fn broken(corpus: &Path, list: &BTreeMap<&str, &str>) -> Vec<String> {
    let mut out = Vec::new();
    for (file, sum) in list {
        match fs::read(corpus.join(file)) {
            Err(_) => out.push(format!("{file} is gone")),
            Ok(bytes) if checksum(&bytes) != *sum => out.push(format!("{file} has changed")),
            Ok(_) => {}
        }
    }
    out
}

/// The checksum of a file in the index: FNV-1a with 64 bits. It finds what changed by mistake;
/// it is no protection against intent.
pub fn checksum(bytes: &[u8]) -> String {
    let hash = bytes
        .iter()
        .fold(0xcbf2_9ce4_8422_2325_u64, |h, b| (h ^ u64::from(*b)).wrapping_mul(0x0000_0100_0000_01b3));
    format!("{hash:016x}")
}

/// The records of a group, or of the whole corpus without one, sorted by name.
pub fn records(corpus: &Path, group: Option<&str>) -> Result<Vec<Record>, String> {
    let suffix = format!(".{EXTENSION}");
    let mut out = Vec::new();
    for file in files_below(corpus) {
        let Some(name) = file.strip_suffix(&suffix) else { continue };
        if group.is_some_and(|g| name.split('/').next() != Some(g)) {
            continue;
        }
        let text = fs::read_to_string(corpus.join(&file)).map_err(|e| format!("{file}: {e}"))?;
        out.push(Record::parse(name, &text)?);
    }
    Ok(out)
}

/// The file of a record, relative to the corpus.
pub fn record_file(name: &str) -> String {
    format!("{name}.{EXTENSION}")
}
