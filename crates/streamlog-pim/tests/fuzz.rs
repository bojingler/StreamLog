//! Random edits of the conformance programs, of the programs in the skills for
//! application developers, and of programs over random data types
//! (`streamlog_gen::values_program`): a fuzz test of the front ends, the checker and
//! both machines, without dependencies.
//!
//! An edited program must be refused with a diagnostic or accepted; it must never crash a
//! front end or the checker. A program the checker accepts must keep the promises of §4
//! when it runs: on the reference machine the validator checks every state of a run
//! (typing, ownership, coherent statuses) and no task gets stuck; on the parallel runtime
//! no task reaches a state without a rule, and the run must be an execution of the model
//! (the per-run criterion of `differential.rs`, decided by the reference machine).
//!
//! The number of edited programs is 4 × `STREAMLOG_PROPERTY_RUNS` (default 150), from the seed
//! `STREAMLOG_PROPERTY_FIRST` (default 0) on. A test below checks that the programs edited are
//! accepted as they are written.

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};
use streamlog_check::elaborate;
use streamlog_core::{Label, Program};
use streamlog_pim::{Config, Event, Machine as Pim, Stop};
use streamlog_psi::{Ending, Fired, Machine as Psi, Schedule, Silent, State, admits, run, validate};
use streamlog_syntax::Syntax;

/// The memory of this test is limited, as the command line limits its own: an accepted
/// edit may spawn or build without end, and its runs then stop with a resource stop.
#[global_allocator]
static MEMORY: streamlog_memory::Counting = streamlog_memory::Counting;

/// The runs of one edit stop once the memory in use passes 1 GiB, at their next safe point.
/// A step may double the memory in use, so the limit where allocations fail, and the test
/// would abort, is far above. (The system allocator keeps some of what is freed, so the
/// process grows to about twice what is in use.)
fn limit_memory() {
    streamlog_memory::set_limit(Some(16 << 30));
    streamlog_memory::set_soft_limit(1 << 30);
}

/// One test at a time: the memory in use is that of the whole process.
static ALONE: std::sync::Mutex<()> = std::sync::Mutex::new(());

fn edits() -> u64 {
    4 * std::env::var("STREAMLOG_PROPERTY_RUNS").ok().and_then(|s| s.parse().ok()).unwrap_or(150)
}

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Rng {
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n.max(1) as u64) as usize
    }
}

/// The query operators that `OP` stands for in a case of the conformance suite.
const OPS: [&str; 3] = ["all", "tabled all", "@gpu all"];

/// The local variables that the bulk cases of a case table use (as in `batching.rs`).
const BULK_PREFIX: &str = "(∃s:set(node)) (∃sb:set(boxed)) (∃bset:set(node)) (∃sp:set(pair(node, node))) (∃ss:set(string)) (∃w:string) (∃x:node) (∃y:node) (∃z:node)";

/// The further local variables of the bulk cases of v0.12 (`bulk/cases-v012.txt`).
const BULK_PREFIX_V012: &str = "(∃sn:set(pair(node, int))) (∃si:set(int)) (∃n:int) (∃m:node) (∃k:int)";

/// The fixture of the v0.12 or v0.13 cases of a suite (`fixtures/<suite>-v012.sl`,
/// `-v013.sl`), after a line break.
fn fixture_of(root: &Path, suite: &str, version: &str) -> String {
    let text = std::fs::read_to_string(root.join("fixtures").join(format!("{suite}-{version}.sl"))).unwrap();
    format!("\n{text}")
}

/// A program, once for each operator if it has `OP`.
fn push(out: &mut Vec<(String, String)>, name: String, src: String) {
    if src.contains("OP") {
        for op in OPS {
            out.push((format!("{name} with {op}"), src.replace("OP", op)));
        }
    } else {
        out.push((name, src));
    }
}

fn files(dir: &Path) -> Vec<PathBuf> {
    let mut entries: Vec<PathBuf> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    entries.sort();
    entries
}

/// The programs of the conformance suite, assembled as its suites assemble them: a case
/// is the fixture of its suite followed by its initial process.
fn conformance(root: &Path, out: &mut Vec<(String, String)>) {
    let fixture = |name: &str| std::fs::read_to_string(root.join("fixtures").join(format!("{name}.sl"))).ok();
    for dir in files(root) {
        if !dir.is_dir() || dir.ends_with("fixtures") {
            continue;
        }
        let suite = dir.file_name().unwrap().to_string_lossy().to_string();
        // Files that cases include (`notation/include/`) are parts of programs, not programs.
        for path in files(&dir).into_iter().filter(|p| p.is_file()) {
            let file = format!("{suite}/{}", path.file_name().unwrap().to_string_lossy());
            let text = std::fs::read_to_string(&path).unwrap();
            // A case that includes files is read from its file; the edits work on text
            // alone. (Including a module of the library needs no file.)
            if text.contains("include \"") || text.contains("include(\"") {
                continue;
            }
            match path.extension().and_then(|e| e.to_str()) {
                Some("sl" | "kl1") => {
                    // The fixtures its first line names (`over fixtures/bulk.sl and
                    // fixtures/bulk-v012.sl`), in order.
                    let head = text.lines().next().unwrap_or_default();
                    let over: Vec<String> = head
                        .split("fixtures/")
                        .skip(1)
                        .filter_map(|rest| rest.split(".sl").next())
                        .filter_map(fixture)
                        .collect();
                    push(out, file, format!("{}\n{text}", over.join("\n")));
                }
                Some("txt") => {
                    let Some(mut fixture) = fixture(&suite) else { continue };
                    // The cases of v0.12 and v0.13 have a fixture of their own besides the
                    // suite's.
                    let v012 = file.ends_with("-v012.txt");
                    if v012 {
                        fixture.push_str(&fixture_of(root, &suite, "v012"));
                    }
                    if file.ends_with("-v013.txt") {
                        fixture.push_str(&fixture_of(root, &suite, "v013"));
                    }
                    for line in text.lines().filter(|l| !l.starts_with('%') && !l.trim().is_empty()) {
                        // Name, what it tests, the process (which may hold ` | `), the script.
                        let mut head = line.splitn(3, " | ");
                        let (Some(name), Some(_), Some(rest)) = (head.next(), head.next(), head.next())
                        else {
                            continue;
                        };
                        let Some((p0, _)) = rest.rsplit_once(" | ") else { continue };
                        let fields = [name, "", p0];
                        let prefix = match (suite.as_str(), v012) {
                            ("bulk", false) => BULK_PREFIX.to_string(),
                            ("bulk", true) => format!("{BULK_PREFIX} {BULK_PREFIX_V012}"),
                            _ => String::new(),
                        };
                        let src = format!("{fixture}\nmain = {prefix} {}\n", fields[2]);
                        push(out, format!("{file}, case {}", fields[0]), src);
                    }
                }
                _ => {}
            }
        }
    }
}

/// The complete programs in the pages of the skills: fenced blocks marked `sl` or `kl1`.
fn skills(dir: &Path, out: &mut Vec<(String, String)>) {
    for path in files(dir) {
        if path.is_dir() {
            skills(&path, out);
            continue;
        }
        if path.extension().and_then(|e| e.to_str()) != Some("md") {
            continue;
        }
        let text = std::fs::read_to_string(&path).unwrap();
        let mut block: Option<(&str, String)> = None;
        for (n, line) in text.lines().enumerate() {
            match &mut block {
                None => {
                    if let Some(kind @ ("sl" | "kl1")) = line.strip_prefix("```") {
                        block = Some((kind, String::new()));
                    }
                }
                Some((kind, src)) => {
                    if line.starts_with("```") {
                        let name = format!("{}, block before line {}.{kind}", path.display(), n + 1);
                        out.push((name, std::mem::take(src)));
                        block = None;
                    } else {
                        src.push_str(line);
                        src.push('\n');
                    }
                }
            }
        }
    }
}

/// The programs to edit, each with a name that ends in its syntax's extension or names it.
fn programs() -> Vec<(String, String)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut out = Vec::new();
    conformance(&root.join("conformance"), &mut out);
    skills(&root.join(".claude/skills"), &mut out);
    assert!(out.len() > 100, "the programs are missing: {} found", out.len());
    out
}

/// A program over random data types. One of its queries is in one of the bulk forms, where the
/// checker takes the predicate for a relation (§3.6).
fn over_random_types(seed: u64) -> (String, String) {
    let text = streamlog_gen::values_program(&mut streamlog_gen::Rng::new(seed));
    let chosen = seed as usize % text.matches("{all}").count().max(1);
    let form = OPS[seed as usize / 7 % OPS.len()];
    let mut out = String::new();
    for (n, piece) in text.split("{all}").enumerate() {
        if n > 0 {
            out.push_str(if n == chosen + 1 { form } else { "all" });
        }
        out.push_str(piece);
    }
    if !accepted(&out, Syntax::of_path("x.kl1")) {
        out = text.replace("{all}", "all");
    }
    (format!("the program over random types {seed}.kl1"), out)
}

fn accepted(src: &str, syntax: Syntax) -> bool {
    streamlog_syntax::load(src, syntax).is_ok_and(|mut prog| elaborate(&mut prog).is_ok())
}

/// The tokens of a source text, roughly: words, and single other characters. Comments are
/// left out, since an edit there changes nothing.
fn tokens(src: &str) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut chars = src.char_indices().peekable();
    while let Some((i, c)) = chars.next() {
        if c == '%' {
            while chars.peek().is_some_and(|(_, c)| *c != '\n') {
                chars.next();
            }
        } else if c.is_alphanumeric() || c == '_' {
            let mut end = i + c.len_utf8();
            while let Some(&(j, d)) = chars.peek() {
                if !(d.is_alphanumeric() || d == '_') {
                    break;
                }
                end = j + d.len_utf8();
                chars.next();
            }
            out.push((i, end));
        } else if !c.is_whitespace() {
            out.push((i, i + c.len_utf8()));
        }
    }
    out
}

const INSERTS: &[&str] = &[
    "(",
    ")",
    "⟨",
    "⟩",
    "{",
    "}",
    ".",
    ",",
    ":",
    "|",
    "=",
    "!",
    "?",
    "+",
    "−",
    "×",
    "0",
    "1",
    "-7",
    "∃",
    "ν",
    "@gpu",
    "all",
    "tabled",
    "once",
    "if",
    "then",
    "else",
    "spawn",
    "wait",
    "member",
    "pred",
    "proc",
    "table",
    "data",
    "Ext:",
    "x",
    "nil",
    "true",
    ":=",
    "(∃v:int)",
    "(νc:int, 1)",
    "\"s\"",
    "set(int)",
    "ch(int)",
    "fut(int)",
];

/// The places of the separators of a source text: `" . "` between actions (and `", "` in
/// KL1), and line ends.
fn separators(src: &str, sep: &str) -> Vec<usize> {
    src.match_indices(sep).map(|(i, _)| i).collect()
}

/// The types of the input that [`with_argument`] adds, each with a value. All of them hold a
/// type that holds itself: no program of the suites had such an input until 0.4.9, and the
/// question whether its predicate is a relation (§3.6) did not end.
const ADDED: [(&str, &str); 6] = [
    ("set(list(int))", "{[1, 2], []}"),
    ("set(list(string))", "{[\"a\"], [\"a\", \"b\"]}"),
    ("set(option(list(int)))", "{some([1]), none}"),
    ("set(pair(int, list(int)))", "{pair(1, [1])}"),
    ("list(set(int))", "[{1}, {}, {1}]"),
    ("option(list(rat))", "some([1/2, 1/2])"),
];

/// A program in which one predicate has a further input, the first: at its declaration, in its
/// clauses, which ignore it, and in its calls. `None` if the program declares no predicate.
fn with_argument(src: &str, rng: &mut Rng) -> Option<String> {
    let toks = tokens(src);
    let word = |k: usize| toks.get(k).map_or("", |&(a, b)| &src[a..b]);
    // The declarations `pred p : …`, and in KL1 `:- pred p(…)`: the word, and the token after
    // which the type goes.
    let declared: Vec<(usize, usize)> = (0..toks.len())
        .filter(|&k| word(k) == "pred")
        .filter_map(|k| match word(k + 2) {
            "(" if k > 0 && word(k - 1) == "-" => Some((k + 1, k + 2)),
            ":" if word(k + 3) != ":" => Some((k + 1, k + 2)),
            _ => None,
        })
        .collect();
    if declared.is_empty() {
        return None;
    }
    let (name, after) = declared[rng.below(declared.len())];
    let (ty, value) = ADDED[rng.below(ADDED.len())];
    let kl1 = word(after) == "(";
    let mut out = String::new();
    let mut from = 0;
    for k in 0..toks.len() {
        let added = if k == after {
            if kl1 { format!("+{ty}, ") } else { format!(" +{ty} ×") }
        } else if k > 0 && k != name + 1 && word(k) == "(" && word(k - 1) == word(name) {
            let line = src[..toks[k - 1].0].rsplit('\n').next().unwrap_or("");
            let head = line.trim().is_empty() && (k < 2 || !matches!(word(k - 2), "," | "(" | "|"));
            if head { "_, ".into() } else { format!("{value}, ") }
        } else {
            continue;
        };
        out.push_str(&src[from..toks[k].1]);
        out.push_str(&added);
        from = toks[k].1;
    }
    out.push_str(&src[from..]);
    Some(out)
}

/// One random edit of a program, and what kind of edit it was. Token edits test the front
/// ends; edits of whole actions, clauses and literals keep many programs well typed, so
/// that the machines run them.
fn edit(src: &str, rng: &mut Rng) -> (String, &'static str) {
    let toks = tokens(src);
    if toks.is_empty() {
        return (src.to_string(), "none");
    }
    let words: Vec<&str> = toks
        .iter()
        .map(|&(a, b)| &src[a..b])
        .filter(|w| w.chars().next().is_some_and(char::is_alphabetic))
        .collect();
    let (a, b) = toks[rng.below(toks.len())];
    let replace = |a: usize, b: usize, with: &str| format!("{}{with}{}", &src[..a], &src[b..]);
    // The pieces between two separators: actions of a sequence, or lines.
    let piece = |rng: &mut Rng, sep: &str| -> Option<(usize, usize, usize)> {
        let at = separators(src, sep);
        if at.len() < 2 {
            return None;
        }
        let k = rng.below(at.len() - 1);
        let next = at.get(k + 2).copied();
        Some((
            at[k] + sep.len(),
            at[k + 1] + sep.len(),
            next.map_or(at[k + 1] + sep.len(), |n| n + sep.len()),
        ))
    };
    let sep = if src.contains(" . ") { " . " } else { ", " };
    match rng.below(27) {
        // An action of a sequence repeated, left out, or exchanged with the next one.
        0..=2 => match piece(rng, sep) {
            Some((from, to, _)) => {
                (format!("{}{}{}", &src[..to], &src[from..to], &src[to..]), "action repeated")
            }
            None => (src.to_string(), "none"),
        },
        3..=5 => match piece(rng, sep) {
            Some((from, to, _)) => (format!("{}{}", &src[..from], &src[to..]), "action left out"),
            None => (src.to_string(), "none"),
        },
        6 | 7 => match piece(rng, sep) {
            Some((from, to, after)) if after > to => (
                format!("{}{}{}{}", &src[..from], &src[to..after], &src[from..to], &src[after..]),
                "actions exchanged",
            ),
            _ => (src.to_string(), "none"),
        },
        // A line (a clause, a declaration) repeated, left out, or exchanged with the next.
        8 => match piece(rng, "\n") {
            Some((from, to, _)) => {
                (format!("{}{}{}", &src[..to], &src[from..to], &src[to..]), "line repeated")
            }
            None => (src.to_string(), "none"),
        },
        9 | 10 => match piece(rng, "\n") {
            Some((from, to, _)) => (format!("{}{}", &src[..from], &src[to..]), "line left out"),
            None => (src.to_string(), "none"),
        },
        11 => match piece(rng, "\n") {
            Some((from, to, after)) if after > to => (
                format!("{}{}{}{}", &src[..from], &src[to..after], &src[from..to], &src[after..]),
                "lines exchanged",
            ),
            _ => (src.to_string(), "none"),
        },
        // An integer literal changed.
        12 | 13 => {
            let ints: Vec<&(usize, usize)> =
                toks.iter().filter(|&&(a, b)| src[a..b].chars().all(|c| c.is_ascii_digit())).collect();
            if ints.is_empty() {
                return (src.to_string(), "none");
            }
            let &(a, b) = ints[rng.below(ints.len())];
            let n =
                ["0", "1", "2", "3", "7", "42", "9223372036854775807", "99999999999999999999"][rng.below(8)];
            (replace(a, b, n), "integer changed")
        }
        // Another word of the program in place of a word.
        14..=16 => {
            let at: Vec<&(usize, usize)> = toks
                .iter()
                .filter(|&&(a, _)| src[a..].chars().next().is_some_and(char::is_alphabetic))
                .collect();
            let &(a, b) = at[rng.below(at.len().max(1)).min(at.len().saturating_sub(1))];
            (replace(a, b, words[rng.below(words.len())]), "word replaced")
        }
        // Some tokens left out.
        17 => {
            let k = rng.below(toks.len());
            let end = toks[(k + rng.below(3)).min(toks.len() - 1)].1;
            (format!("{}{}", &src[..toks[k].0], &src[end..]), "tokens left out")
        }
        // Some tokens repeated.
        18 => {
            let k = rng.below(toks.len());
            let end = toks[(k + rng.below(8)).min(toks.len() - 1)].1;
            let span = &src[toks[k].0..end];
            (format!("{}{span} {}", &src[..end], &src[end..]), "tokens repeated")
        }
        // Two tokens exchanged.
        19 => {
            let (c, d) = toks[rng.below(toks.len())];
            let swapped = if c < a && d <= a {
                format!("{}{}{}{}{}", &src[..c], &src[a..b], &src[d..a], &src[c..d], &src[b..])
            } else if b <= c {
                format!("{}{}{}{}{}", &src[..a], &src[c..d], &src[b..c], &src[a..b], &src[d..])
            } else {
                src.to_string()
            };
            (swapped, "tokens exchanged")
        }
        // A token inserted.
        20 | 21 => {
            (format!("{} {} {}", &src[..a], INSERTS[rng.below(INSERTS.len())], &src[a..]), "token inserted")
        }
        // A predicate with one input more.
        22..=24 => match with_argument(src, rng) {
            Some(text) => (text, "argument added"),
            None => (src.to_string(), "none"),
        },
        // Bytes that make no token.
        _ => {
            (replace(a, b, ["\u{0}", "\u{fffd}", "⟦", "`", "\\", "#", "€", "\u{301}"][rng.below(8)]), "bytes")
        }
    }
}

/// What happened to one accepted program at run time, if it broke a promise of §4.
fn run_accepted(prog: &Program, seed: u64) -> Result<Option<bool>, String> {
    let code = match streamlog_pim::load(prog) {
        Ok(code) => code,
        Err(e) => return Err(format!("accepted, but the runtime refuses it: {e}")),
    };
    streamlog_core::deep(|| {
        let reference = Psi::new(prog).map_err(|e| format!("accepted, but the reference refuses it: {e}"))?;
        // The reference machine, with the validator after every transition.
        let mut state = reference.initial();
        let mut observe = |s: &State, _: &Fired| validate(&reference, s);
        run(&reference, &mut state, &Schedule::Random(seed), &mut Silent, 3_000, &mut observe)
            .map_err(|e| format!("the reference machine: {e}"))?;
        // The runtime, for a short while, with a silent environment.
        let config = Config {
            collect: Some(1),
            workers: 1 + (seed % 4) as usize,
            quantum: 1 + (seed % 50) as u32,
            jitter: Some(seed),
            max_tasks: 10_000,
            ..Config::traced()
        };
        let mut machine = Pim::start(code, config);
        let deadline = Instant::now() + Duration::from_millis(300);
        let mut labels = 0;
        let ending = loop {
            let left = deadline.saturating_duration_since(Instant::now());
            match machine.next_event(left) {
                Some(Event::Label(_)) => {
                    labels += 1;
                    if labels < 200 {
                        continue;
                    }
                    let _ = machine.interrupt();
                    break Ending::Open;
                }
                Some(Event::Quiescent) => break Ending::Waiting,
                Some(Event::Halt(outcome)) => break Ending::Halted(outcome),
                Some(Event::Stopped(Stop::Resource(_))) => break Ending::Open,
                Some(Event::Stopped(Stop::Fault(why))) => {
                    return Err(format!("the runtime reached a state without a rule: {why}"));
                }
                Some(Event::Paused) => return Err("a run without a budget paused".into()),
                None => {
                    let _ = machine.interrupt();
                    break Ending::Open;
                }
            }
        };
        let trace: Vec<Label> = machine.trace();
        drop(machine);
        match admits(&reference, reference.initial(), &trace, ending, 100_000) {
            Ok(Some(false)) => {
                let shown: Vec<String> = trace.iter().map(ToString::to_string).collect();
                Err(format!(
                    "the runtime produced `{}` ({ending:?}), which is not an execution of the model",
                    shown.join(" ")
                ))
            }
            Ok(verdict) => Ok(verdict),
            Err(why) => Err(format!("the search for an execution failed: {why}")),
        }
    })
}

#[test]
fn edited_programs_are_refused_or_keep_the_promises_of_section_4() {
    let _alone = ALONE.lock().unwrap();
    limit_memory();
    let programs = programs();
    let (mut refused, mut accepted, mut conclusive, mut open) = (0, 0, 0, 0);
    let mut kinds: std::collections::BTreeMap<&str, (usize, usize)> = std::collections::BTreeMap::new();
    let mut failures = Vec::new();
    let first = std::env::var("STREAMLOG_PROPERTY_FIRST").ok().and_then(|s| s.parse().ok()).unwrap_or(0);
    let traced = std::env::var_os("STREAMLOG_FUZZ_TRACE").is_some();
    for seed in first..first + edits() {
        let mut rng = Rng::new(seed);
        // Every fourth program is one over random data types.
        let made = (rng.below(4) == 0).then(|| over_random_types(rng.next() % 1_000_000));
        let (name, text) = made.as_ref().unwrap_or_else(|| &programs[rng.below(programs.len())]);
        let (mut src, mut kind) = edit(text, &mut rng);
        if rng.below(4) == 0 {
            (src, kind) = edit(&src, &mut rng);
        }
        let syntax = if name.contains(".kl1") { Syntax::of_path("x.kl1") } else { Syntax::of_path("x.sl") };
        let what = format!("seed {seed}, an edit of {name}");
        if traced {
            eprintln!("{what} ({kind})");
        }
        let before = streamlog_memory::in_use();
        let outcome = catch_unwind(AssertUnwindSafe(|| {
            let mut prog = match streamlog_syntax::load(&src, syntax) {
                Ok(prog) => prog,
                Err(why) => {
                    if traced {
                        eprintln!("  refused: {why:?}");
                    }
                    return Ok(None);
                }
            };
            if let Err(why) = elaborate(&mut prog) {
                if traced {
                    eprintln!("  refused: {}", why[0]);
                }
                return Ok(None);
            }
            run_accepted(&prog, seed).map(Some)
        }));
        // Both machines are gone, and what they held with them. (The first runs fill what the
        // process keeps for good, and the count is off by some 60 kB.)
        let kept = streamlog_memory::in_use().saturating_sub(before) >> 20;
        if kept > 4 {
            failures.push(format!("{what}: {kept} MiB are still in use after its run\n{src}"));
        }
        match outcome {
            Err(_) => failures.push(format!("{what}: a panic (above)\n{src}")),
            Ok(Err(why)) => failures.push(format!("{what}: {why}\n{src}")),
            Ok(Ok(None)) => {
                refused += 1;
                kinds.entry(kind).or_default().0 += 1;
            }
            Ok(Ok(Some(verdict))) => {
                accepted += 1;
                kinds.entry(kind).or_default().1 += 1;
                match verdict {
                    Some(true) => conclusive += 1,
                    _ => open += 1,
                }
            }
        }
    }
    println!(
        "{refused} edited programs refused, {accepted} accepted; of their runtime runs {conclusive} are executions of the model, {open} without conclusion"
    );
    for (kind, (no, yes)) in &kinds {
        println!("  {kind}: {yes} of {} accepted", no + yes);
    }
    assert!(failures.is_empty(), "{} failures:\n\n{}", failures.len(), failures.join("\n\n"));
    assert!(
        accepted * 20 >= edits() as usize,
        "too few edited programs are accepted to test much: {accepted}"
    );
}

/// The programs that are edited are the right ones: every one that is not marked as a
/// rejection (`% expect: reject`, `% expect-error:`) is accepted as it is.
#[test]
fn the_programs_edited_are_assembled_as_the_suites_assemble_them() {
    let _alone = ALONE.lock().unwrap();
    let programs = programs();
    let marked = |src: &str| src.contains("% expect: reject") || src.contains("% expect-error:");
    let meant = programs.iter().filter(|(_, src)| !marked(src)).count();
    let taken = programs
        .iter()
        .filter(|(name, src)| {
            let syntax =
                if name.contains(".kl1") { Syntax::of_path("x.kl1") } else { Syntax::of_path("x.sl") };
            !marked(src) && accepted(src, syntax)
        })
        .count();
    println!(
        "{taken} of the {meant} programs not marked as rejections, of {}, accepted as written",
        programs.len()
    );
    assert_eq!(taken, meant, "every program not marked as a rejection is accepted as written");
    for seed in 0..50 {
        let (name, src) = over_random_types(seed);
        assert!(accepted(&src, Syntax::of_path("x.kl1")), "{name} is refused\n{src}");
    }
}
