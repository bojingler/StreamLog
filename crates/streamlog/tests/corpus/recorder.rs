//! The recorder: it takes the accepted programs of the repository as they are now, explores or
//! runs each on the reference machine, and adds to `corpus/` those that are new (`corpus/README.md`,
//! *Recording*). What is recorded there was promised, and is never replaced.

use crate::format::{
    GROUPS, INDEX, Record, Traces, checksum, events, files_below, indexed, record_file, records, show,
};
use crate::machines::{Bounds, RECORDING, Subject, accepted, configurations, input, judge_run};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use streamlog_core::{BUILTINS, Program, canonical_to_string};
use streamlog_gen::edits::{EditRng, edit, over_random_types};
use streamlog_gen::sources::{Source, conformance, fenced};
use streamlog_gen::{Rng, concurrent_program, concurrent_twin, concurrent_v013};
use streamlog_harness::{Item, parse_script};
use streamlog_psi::{Ending, Schedule};
use streamlog_syntax::{Disk, Files, PUBLIC, Syntax, has_initial_process, load};

/// The events of a run that never ends that a record keeps.
const BEGINNING: usize = 20;

/// The steps of a run that never ends that the recorder looks at.
const BEGINNING_STEPS: usize = 5_000;

/// The schedules of the runs that are recorded where not every run is.
fn schedules() -> impl Iterator<Item = Schedule> {
    std::iter::once(Schedule::RoundRobin).chain((1..=9).map(Schedule::Random))
}

/// How many edits the sample has, how many of them have more than one trace at least, and how many
/// seeds are tried for it. Most programs of the repository are made to show one trace, and so do
/// most edits of them.
const EDITS: usize = 200;
const RACES: usize = 40;
const TRIED: u64 = 60_000;

/// The bounds of an edit of the sample: they are chosen for what they have in them, and small.
const EDIT_BOUNDS: Bounds = Bounds { states: 2_000, traces: 24, steps: 0 };
const EDIT_BYTES: usize = 5_000;

/// A program on its way into the corpus.
struct Candidate {
    group: &'static str,
    /// Its name in the group.
    name: String,
    origin: String,
    kl1: bool,
    text: String,
    /// Where it stands, if it is a file as it is: what it includes and reads is relative to it.
    file: Option<PathBuf>,
    script: Option<String>,
    /// Its other files, if it is a block of a page that gives them.
    beside: Vec<(String, String)>,
}

/// The repository.
fn repo() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// A name for a file: letters, digits, `-` and `.`.
fn plain(name: &str) -> String {
    let mapped: String =
        name.chars().map(|c| if c.is_ascii_alphanumeric() || c == '.' { c } else { '-' }).collect();
    mapped.split('-').filter(|part| !part.is_empty()).collect::<Vec<_>>().join("-")
}

fn stem(path: &str) -> &str {
    let file = path.rsplit('/').next().unwrap_or(path);
    file.strip_suffix(".sl").or_else(|| file.strip_suffix(".kl1")).unwrap_or(file)
}

/// The accepted programs of the repository, without the edits. A program that is refused and does
/// not say that it must be is a mistake.
fn candidates() -> Vec<Candidate> {
    let root = repo();
    let mut out = Vec::new();
    let mut add = |group, name: String, origin: String, source: Source| {
        if !source.is_rejection() {
            let Source { kl1, text, file, script, beside, .. } = source;
            out.push(Candidate { group, name, origin, kl1, text, file, script, beside });
        }
    };
    for source in conformance(&root.join("conformance")) {
        // `bulk/cases.txt, case G1 with tabled all` is `G1-tabled-all`, `static/N01.sl` is `N01`.
        let (what, operator) = source.name.split_once(" with ").unwrap_or((&source.name, ""));
        let case = what.split_once(", case ").map_or_else(|| stem(what), |(_, case)| case);
        // Each example of the specification stands in both syntaxes, under one name.
        let syntax = if what.starts_with("examples/") { if source.kl1 { " kl1" } else { " sl" } } else { "" };
        let name = plain(&format!("{case} {operator}{syntax}"));
        add("conformance", name, format!("conformance/{}", source.name), source.clone());
    }
    for (group, dir) in [("examples", "examples"), ("library", "lib/tests")] {
        for path in crate::format::files_below(&root.join(dir)) {
            let kl1 = path.ends_with(".kl1");
            if !kl1 && !path.ends_with(".sl") {
                continue;
            }
            let file = root.join(dir).join(&path);
            let text = fs::read_to_string(&file).unwrap().replace("\r\n", "\n");
            let origin = format!("{dir}/{path}");
            let source = Source { name: origin.clone(), kl1, text, file: Some(file), ..Source::default() };
            // A file for others to include is no program.
            if has_initial_process(&source.text, if kl1 { Syntax::Kl1 } else { Syntax::Formal }) {
                add(group, plain(stem(&path)), origin, source);
            }
        }
    }
    let pages =
        [("skills", ".claude/skills"), ("guides", "docs/guides"), ("syntax", "docs/language/syntax.md")];
    for (group, dir) in pages {
        let mut count: BTreeMap<String, usize> = BTreeMap::new();
        for source in fenced(&root.join(dir)) {
            let within = source.name.split_once('/').map_or(source.name.as_str(), |(_, rest)| rest);
            let page = within.split(".md").next().unwrap_or(within).to_string();
            let syntax = if source.kl1 { Syntax::Kl1 } else { Syntax::Formal };
            // A block with the name of a file may be one for others to include.
            if source.is_rejection() || source.named.is_some() && !has_initial_process(&source.text, syntax) {
                continue;
            }
            // A block that is a file has its name. Any other has its number among the accepted ones,
            // and not its line: the lines move.
            let what = source.named.as_deref().map_or(page.clone(), |file| format!("{page} {}", stem(file)));
            let n = *count.entry(what.clone()).and_modify(|n| *n += 1).or_insert(1);
            let number = if n > 1 || source.named.is_none() { format!(" {n}") } else { String::new() };
            let name = plain(&format!("{what}{number}").replace("SKILL", ""));
            let place = within.strip_prefix(&format!("{page}.md")).unwrap_or_default();
            let origin =
                if dir.ends_with(".md") { format!("{dir}{place}") } else { format!("{dir}/{within}") };
            add(group, name, origin, source);
        }
    }
    out
}

/// The path `file` relative to `dir`, if it lies below it.
fn below(dir: &Path, file: &Path) -> Option<String> {
    let relative = file.strip_prefix(dir).ok()?;
    let parts: Option<Vec<String>> = relative
        .components()
        .map(|c| match c {
            Component::Normal(part) => Some(part.to_string_lossy().to_string()),
            _ => None,
        })
        .collect();
    Some(parts?.join("/"))
}

/// Reads from the disk and notes the sources: the files that a program includes.
struct Noting(Vec<PathBuf>);

impl Files for Noting {
    fn source(&mut self, path: &Path) -> std::io::Result<String> {
        self.0.push(path.to_path_buf());
        Disk.source(path)
    }

    fn table(&mut self, path: &Path) -> std::io::Result<Vec<u8>> {
        Disk.table(path)
    }
}

/// The files that the program in `root` includes and reads its tables from, itself not among
/// them: as they are named relative to its directory, with what is in them.
fn companions(root: &Path, prog: &Program) -> BTreeMap<String, Vec<u8>> {
    let dir = root.parent().expect("a file has a directory");
    let mut found = BTreeMap::new();
    let mut keep = |path: &Path| {
        let name = below(dir, path)
            .unwrap_or_else(|| panic!("{}: a file outside the directory of its program", path.display()));
        let bytes = fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        // Text goes into the corpus with LF, whatever this checkout has.
        let bytes = match String::from_utf8(bytes) {
            Ok(text) => text.replace("\r\n", "\n").into_bytes(),
            Err(e) => e.into_bytes(),
        };
        found.insert(name, bytes);
    };
    let src = fs::read_to_string(root).unwrap();
    let syntax = Syntax::of_path(&root.to_string_lossy());
    let mut read = Noting(Vec::new());
    let loaded = streamlog_syntax::load_with(&src, syntax, Some(root), None, &mut read);
    loaded.unwrap_or_else(|d| panic!("{}: {d:?}", root.display()));
    read.0.iter().for_each(|path| keep(path));
    for (table, file) in &prog.table_files {
        // The file is relative to that of the declaration.
        let declaring = prog.sources.included.get(table).map_or(root, |f| Path::new(f.as_str()));
        keep(&declaring.parent().expect("a file has a directory").join(&file.path));
    }
    found
}

/// The lines of input of a program: its `% input:` lines, or the inputs of the script of its case.
fn inputs(candidate: &Candidate, prog: &Program) -> Vec<String> {
    let mut lines: Vec<String> = candidate
        .text
        .lines()
        .filter_map(|l| l.strip_prefix("% input:"))
        .map(|l| l.trim().to_string())
        .collect();
    // The scripts of the controlled harness (§5.1) have no inputs, and are not read here.
    let items = candidate.script.as_ref().and_then(|s| parse_script(prog, s).ok()).unwrap_or_default();
    lines.extend(items.iter().filter_map(|item| match item {
        Item::In(c, v) => Some(format!("{c}?{v}")),
        _ => None,
    }));
    lines
}

/// Whether the script of a case ends in `stop`: the harness stops a run that does not end.
fn is_stopped(candidate: &Candidate) -> bool {
    candidate.script.as_ref().is_some_and(|s| s.trim_end().ends_with(" stop"))
}

/// The traces of a program: of every run, if they end within the bounds, or of some.
fn traces(candidate: &Candidate, subject: &Subject) -> Result<Traces, String> {
    let because = if is_stopped(candidate) {
        "its runs never end".to_string()
    } else {
        match subject.every(&RECORDING, true)? {
            Ok(traces) => return Ok(Traces::Every(traces)),
            Err(why) => why,
        }
    };
    // A program that says what its runs show in full is run to its end, however long that takes.
    // Any other whose runs are long may have no end.
    let ends = candidate.text.lines().any(|l| l.starts_with("% events:"));
    let steps = if ends { RECORDING.steps } else { BEGINNING_STEPS };
    let bounds = Bounds { steps, ..RECORDING };
    let mut runs = Vec::new();
    for schedule in schedules() {
        runs.push(subject.reference(&schedule, &bounds, usize::MAX, false)?);
    }
    // A record holds beginnings of one length, so that a later run knows how far to go.
    if runs.iter().any(|(_, ending)| *ending == Ending::Open) {
        if ends {
            return Err(format!("a run has not ended after {steps} steps"));
        }
        runs.clear();
        for schedule in schedules() {
            runs.push(subject.reference(&schedule, &bounds, BEGINNING, false)?);
        }
    }
    let (mut whole, mut begins) = (BTreeSet::new(), BTreeSet::new());
    for (trace, ending) in runs {
        match ending {
            Ending::Open if trace.is_empty() => {}
            Ending::Open => drop(begins.insert(show(&trace))),
            _ => drop(whole.insert(show(&trace))),
        }
    }
    if whole.is_empty() && begins.is_empty() {
        let because = format!("no run shows anything or ends within {BEGINNING_STEPS} steps");
        return Ok(Traces::None { because });
    }
    Ok(Traces::Some { whole, begins, because })
}

/// Reads, explores and runs one program, and writes its record with its files.
fn record(candidate: &Candidate, corpus: &Path) -> Result<Record, String> {
    let extension = if candidate.kl1 { "kl1" } else { "sl" };
    let group = corpus.join(candidate.group);
    let write = |path: PathBuf, bytes: &[u8]| {
        fs::create_dir_all(path.parent().expect("a directory")).unwrap();
        fs::write(path, bytes).unwrap();
    };
    let companions = match &candidate.file {
        Some(file) => companions(file, &accepted(file)?),
        None => {
            candidate.beside.iter().map(|(name, text)| (name.clone(), text.clone().into_bytes())).collect()
        }
    };
    // A program of several files has a directory of its own, with its files as they lie.
    let program = if companions.is_empty() {
        format!("{}.{extension}", candidate.name)
    } else {
        format!("{0}/{0}.{extension}", candidate.name)
    };
    let place = group.join(&program);
    write(place.clone(), candidate.text.as_bytes());
    for (name, bytes) in &companions {
        write(place.with_file_name(name), bytes);
    }
    let mut subject = Subject::new(&place, &[])?;
    let inputs = inputs(candidate, &subject.prog);
    subject.inputs = inputs.iter().map(|l| input(&subject.prog, l)).collect::<Result<_, _>>()?;
    let record = Record {
        name: format!("{}/{}", candidate.group, candidate.name),
        origin: candidate.origin.clone(),
        program,
        inputs,
        traces: traces(candidate, &subject)?,
    };
    // What this version does is within its own record.
    let runs = if matches!(record.traces, Traces::None { .. }) { Vec::new() } else { configurations() };
    for (what, config) in runs {
        let shown = subject.runtime(config, crate::machines::most_events(&record))?;
        judge_run(&record, &subject, shown, &RECORDING).map_err(|why| format!("{what}: {why}"))?;
    }
    write(corpus.join(record_file(&record.name)), record.to_text().as_bytes());
    Ok(record)
}

/// Applies `f` to every item, on every core, and gives the results in the order of the items.
fn on_every_core<T: Sync, R: Send>(items: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let next = AtomicUsize::new(0);
    let results: Mutex<BTreeMap<usize, R>> = Mutex::new(BTreeMap::new());
    let workers = std::thread::available_parallelism().map_or(1, |n| n.get().min(6));
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                while let Some((i, item)) = Some(next.fetch_add(1, Ordering::Relaxed))
                    .and_then(|i| items.get(i).map(|item| (i, item)))
                {
                    let result = f(item);
                    results.lock().unwrap().insert(i, result);
                }
            });
        }
    });
    results.into_inner().unwrap().into_values().collect()
}

/// The program up to the names of its variables, by which two are the same; nothing if it is
/// refused. A front end that panics is told of and refuses, too: it is a mistake, and the fuzz
/// test (`crates/streamlog-pim/tests/fuzz.rs`) is there to find it, but no accepted program.
fn meaning(text: &str, kl1: bool) -> Option<(Program, String)> {
    let read = std::panic::catch_unwind(|| {
        let mut prog = load(text, if kl1 { Syntax::Kl1 } else { Syntax::Formal }).ok()?;
        streamlog_check::elaborate(&mut prog).ok()?;
        let canonical = canonical_to_string(&prog);
        Some((prog, canonical))
    });
    read.unwrap_or_else(|_| {
        println!("a front end panicked (the message above) on this text:\n{text}\n");
        None
    })
}

/// The sample of accepted edits. The seeds are taken in order, and an edit is kept if it is
/// accepted, small, unlike every program so far, and shows something; the number of edits of one
/// kind and of one program is bounded, so that the sample is spread over both.
fn edits(programs: &[Candidate], mut known: BTreeSet<String>) -> Vec<Candidate> {
    // An edit works on the text alone, so a program that includes files is not edited.
    let programs: Vec<&Candidate> = programs
        .iter()
        .filter(|c| meaning(&c.text, c.kl1).is_some() && c.text.len() <= EDIT_BYTES && !is_stopped(c))
        .collect();
    let (mut kinds, mut of): (BTreeMap<&str, usize>, BTreeMap<String, usize>) = Default::default();
    let mut out: Vec<Candidate> = Vec::new();
    let mut races = 0;
    let mut tried = 0;
    for seed in 0..TRIED {
        if out.len() == EDITS {
            break;
        }
        tried = seed + 1;
        let mut rng = EditRng::new(seed);
        // Every eighth is an edit of a program over random data types, and every fourth one of a
        // generated program of several tasks.
        let random = match rng.below(8) {
            0 => {
                let seed = rng.next_u64() % 1_000_000;
                let text = over_random_types(seed, |src| meaning(src, true).is_some());
                Some((format!("a generated program over random data types, seed {seed}"), true, text))
            }
            1 | 2 => {
                let seed = rng.next_u64() % 1_000_000;
                let mut rng = Rng::new(seed);
                let (kind, text) = match seed % 3 {
                    0 => ("of tasks", concurrent_program(&mut rng, 8)),
                    1 => ("of tasks with notation", concurrent_twin(&mut rng, 8).notation),
                    _ => ("of tasks with ends and groups", concurrent_v013(&mut rng, 8)),
                };
                // They may ask for integers.
                let text = format!("% input: inp?41\n% input: inp?42\n{text}");
                Some((format!("a generated program {kind}, seed {seed}"), false, text))
            }
            _ => None,
        };
        let random = random.map(|(origin, kl1, text)| Candidate {
            group: "edits",
            name: String::new(),
            origin,
            kl1,
            text,
            file: None,
            script: None,
            beside: Vec::new(),
        });
        let source = random.as_ref().unwrap_or_else(|| programs[rng.below(programs.len())]);
        let (text, kind) = edit(&source.text, &mut rng);
        if kind == "none" || text.len() > EDIT_BYTES {
            continue;
        }
        // A generated program is one of its kind, and a case with `all` or `tabled all` is one case.
        let from = source.origin.split(if random.is_some() { ", seed" } else { " with " }).next().unwrap();
        let most = |n: Option<&usize>, bound: usize| n.is_none_or(|n| *n < bound);
        let of_one = if random.is_some() { EDITS / 6 } else { 2 };
        if !most(kinds.get(kind), EDITS / 4) || !most(of.get(from), of_one) {
            continue;
        }
        let Some((prog, canonical)) = meaning(&text, source.kl1) else { continue };
        if known.contains(&canonical) {
            continue;
        }
        let candidate = Candidate {
            group: "edits",
            name: format!("{:03}-{}", out.len() + 1, plain(kind)),
            origin: format!("{}, {kind} (seed {seed})", source.origin),
            kl1: source.kl1,
            text,
            file: None,
            script: source.script.clone(),
            beside: Vec::new(),
        };
        // An edit may take away what an input of its original needs.
        let lines = inputs(&candidate, &prog);
        let Ok(inputs) = lines.iter().map(|l| input(&prog, l)).collect::<Result<Vec<_>, _>>() else {
            continue;
        };
        let Ok(code) = streamlog_pim::load(&prog) else {
            panic!("{}: accepted, but the runtime refuses it", candidate.origin)
        };
        let subject = Subject { prog, code, inputs };
        let Ok(Ok(traces)) = subject.every(&EDIT_BOUNDS, false) else { continue };
        if !traces.iter().any(|t| events(t).len() >= 2) {
            continue;
        }
        if traces.len() > 1 {
            races += 1;
        } else if out.len() - races == EDITS - RACES {
            continue;
        }
        known.insert(canonical);
        *kinds.entry(kind).or_default() += 1;
        *of.entry(from.to_string()).or_default() += 1;
        out.push(candidate);
    }
    println!("edits: {tried} seeds tried, {races} of the sample with more than one trace; {kinds:?}");
    assert_eq!(out.len(), EDITS, "{TRIED} seeds give only {} edits: {kinds:?}", out.len());
    out
}

/// The names that Beta promises, of the modules of the library and of the built-ins, that no program
/// calls or builds: a later version could change what they mean, and no record would tell.
fn unused(programs: &[Candidate]) -> Vec<String> {
    // The text without its comments. Files beside a program are not looked at.
    let code: String = programs
        .iter()
        .flat_map(|c| c.text.lines())
        .map(|line| format!("{}\n", line.split('%').next().unwrap_or_default()))
        .collect();
    let part = |c: char| c.is_alphanumeric() || c == '_' || c == ':';
    let words: BTreeSet<&str> = code.split(|c| !part(c)).collect();
    let library = PUBLIC.iter().flat_map(|m| m.names.iter().map(|name| format!("{}::{name}", m.module)));
    let built_in = BUILTINS.iter().map(|b| b.name.to_string());
    library.chain(built_in).filter(|name| !words.contains(name.as_str())).collect()
}

/// The index of the corpus: how many records of each kind each group has, and every file with its
/// checksum.
fn index(corpus: &Path, records: &[Record]) -> String {
    let mut out = String::from(
        "% The files of the compatibility corpus with their checksums, written by the recorder\n\
         % (corpus/README.md). Not edited by hand.\n%\n\
         % group        programs  every run  some runs   none   traces\n",
    );
    let mut row = |what: &str, records: Vec<&Record>| {
        let every = records.iter().filter(|r| matches!(r.traces, Traces::Every(_))).count();
        let none = records.iter().filter(|r| matches!(r.traces, Traces::None { .. })).count();
        let traces: usize = records
            .iter()
            .map(|r| match &r.traces {
                Traces::Every(t) => t.len(),
                Traces::Some { whole, begins, .. } => whole.len() + begins.len(),
                Traces::None { .. } => 0,
            })
            .sum();
        let n = records.len();
        out.push_str(&format!(
            "% {what:<12} {n:>8} {every:>10} {:>10} {none:>6} {traces:>8}\n",
            n - every - none
        ));
    };
    for group in GROUPS {
        row(group, records.iter().filter(|r| r.group() == group).collect());
    }
    row("all", records.iter().collect());
    for file in indexed(corpus) {
        let bytes = fs::read(corpus.join(&file)).unwrap();
        out.push_str(&format!("{} {file}\n", checksum(&bytes)));
    }
    out
}

/// Records the programs that the repository has now, adds to the corpus those that are new, and says
/// what it did.
pub fn record_new(corpus: &Path) {
    let fresh = std::env::temp_dir().join(format!("streamlog-corpus-{}", std::process::id()));
    let _ = fs::remove_dir_all(&fresh);
    record_all(&fresh);
    let (added, kept) = add(&fresh, corpus);
    fs::remove_dir_all(&fresh).unwrap();
    let index = index(corpus, &records(corpus, None).unwrap_or_else(|why| panic!("{why}")));
    for line in index.lines().filter(|l| l.starts_with("% ")) {
        println!("{line}");
    }
    fs::write(corpus.join(INDEX), index).unwrap();
    println!("added {}: {}", added.len(), added.join(", "));
    println!(
        "kept as they were recorded, though the repository has them otherwise now, {}: {}",
        kept.len(),
        kept.join(", ")
    );
}

/// Copies into the corpus the programs of `fresh` that it does not have, each with its record and its
/// files. The names of those it has are returned second if they differ now in more than their origin:
/// they stay as they are. The sample of edits is taken once: it depends on all other programs.
pub fn add(fresh: &Path, corpus: &Path) -> (Vec<String>, Vec<String>) {
    let (mut added, mut kept) = (Vec::new(), Vec::new());
    let has_edits = corpus.join("edits").is_dir();
    // Some file systems take `S1` and `s1` for one name.
    let there: Vec<String> = files_below(corpus).iter().map(|f| f.to_lowercase()).collect();
    let within = |file: &str, entry: &str| {
        file.strip_prefix(entry).is_some_and(|r| r.is_empty() || r.starts_with('/'))
    };
    for record in records(fresh, None).unwrap_or_else(|why| panic!("{why}")) {
        if record.group() == "edits" && has_edits {
            continue;
        }
        let own = [record_file(&record.name), record.program_entry()];
        let files: Vec<String> =
            files_below(fresh).into_iter().filter(|f| own.iter().any(|entry| within(f, entry))).collect();
        if own.iter().any(|entry| there.iter().any(|f| within(f, &entry.to_lowercase()))) {
            let same = |file: &String| {
                let (new, old) = (fs::read(fresh.join(file)).unwrap(), fs::read(corpus.join(file)));
                let old = old.unwrap_or_default();
                let body = |b: &[u8]| b.iter().skip_while(|c| **c != b'\n').copied().collect::<Vec<u8>>();
                // The first line of a record says where the program came from.
                if *file == own[0] { body(&new) == body(&old) } else { new == old }
            };
            if !files.iter().all(same) {
                kept.push(record.name.clone());
            }
            continue;
        }
        for file in &files {
            let to = corpus.join(file);
            fs::create_dir_all(to.parent().expect("a file of the corpus is in a group")).unwrap();
            fs::copy(fresh.join(file), to).unwrap();
        }
        added.push(record.name.clone());
    }
    (added, kept)
}

/// Records the programs that the repository has now into a directory that has no records yet.
fn record_all(corpus: &Path) {
    let mut all = candidates();
    let unused = unused(&all);
    assert!(unused.is_empty(), "no program uses {}: add one to lib/tests", unused.join(", "));
    let known: BTreeSet<String> =
        all.iter().filter_map(|c| meaning(&c.text, c.kl1)).map(|(_, canonical)| canonical).collect();
    let sample = edits(&all, known);
    all.extend(sample);
    // Some file systems take `S1` and `s1` for one name.
    let names: BTreeSet<(&str, String)> = all.iter().map(|c| (c.group, c.name.to_lowercase())).collect();
    assert_eq!(names.len(), all.len(), "two programs have one name");
    fs::create_dir_all(corpus).unwrap();
    let results = on_every_core(&all, |candidate| {
        let started = std::time::Instant::now();
        let result = record(candidate, corpus);
        (result, started.elapsed())
    });
    let mut failures = Vec::new();
    for (candidate, (result, took)) in all.iter().zip(results) {
        if took.as_secs() >= 2 {
            println!("{}/{} took {took:.1?}", candidate.group, candidate.name);
        }
        if let Err(why) = result {
            failures.push(format!("{}/{} ({}): {why}", candidate.group, candidate.name, candidate.origin));
        }
    }
    assert!(failures.is_empty(), "{} programs cannot be recorded:\n{}", failures.len(), failures.join("\n"));
}
