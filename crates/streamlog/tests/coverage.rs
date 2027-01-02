//! The conformance table (`conformance/coverage`): every sentence, rule and row of the normative sections of the specification has an entry that says which check would fail if an
//! implementation violated it. Here it is held to the specification as it stands, to the checks that exist, and to what the documents say of it.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use streamlog_core::{Symbol, Term, Ty};
use streamlog_gen::sources::conformance;
use streamlog_psi::{
    Environment, Exploration, Fired, Machine, Schedule, Silent, State, every_run, run, show_trace,
};
use streamlog_syntax::Syntax;

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read(path: &str) -> String {
    let path = repo().join(path);
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display())).replace("\r\n", "\n")
}

/// The rows of a table in a file, without its heading.
fn rows(path: &str) -> Vec<Vec<String>> {
    read(path).lines().skip(1).map(|l| l.split('\t').map(str::to_string).collect()).collect()
}

/// FNV-1a, as `units.py` has it.
fn fingerprint(text: &str) -> String {
    let hash = text
        .bytes()
        .fold(0xcbf2_9ce4_8422_2325_u64, |h, b| (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3));
    format!("{hash:016x}")
}

const AGAIN: &str = "run `python3 -I conformance/coverage/units.py`, and judge the units anew whose fingerprints have changed";

/// How often each letter and digit occurs in a text.
fn letters(text: &str) -> BTreeMap<char, usize> {
    let mut out = BTreeMap::new();
    for c in text.chars().filter(|c| c.is_alphanumeric()) {
        *out.entry(c).or_default() += 1;
    }
    out
}

#[test]
fn the_units_are_the_text_of_the_specification() {
    let units = rows("conformance/coverage/units.tsv");
    let spec = read("spec/foundation_specification.md");
    let lines: Vec<&str> = spec.lines().collect();
    let sections: BTreeSet<&str> = units.iter().map(|u| u[0].split(':').next().unwrap()).collect();
    // Nothing of a section is left out: its units have the same letters and digits as it has.
    let (mut section, mut texts) = (String::new(), BTreeMap::<String, String>::new());
    for (i, line) in lines.iter().enumerate() {
        if let Some(heading) = line.strip_prefix('#').map(|l| l.trim_start_matches('#').trim()) {
            section = heading.split([' ', ':']).next().unwrap_or_default().trim_end_matches('.').to_string();
            continue;
        }
        let head = lines.get(i + 1).is_some_and(|l| l.starts_with("| ---") || l.starts_with("|---"));
        let rule = line.starts_with("| ---") || line.starts_with("|---");
        if !(line.starts_with('|') && (head || rule)) && !line.starts_with("```") {
            texts.entry(section.clone()).or_default().push_str(line);
        }
    }
    for section in sections {
        let of_units: String = units
            .iter()
            .filter(|u| u[0].split(':').next() == Some(section))
            .map(|u| u[4].replace('⏎', " "))
            .collect();
        assert!(letters(&texts[section]) == letters(&of_units), "§{section} has changed: {AGAIN}");
    }
    for u in &units {
        assert_eq!(fingerprint(&u[4]), u[1], "unit {}: {AGAIN}", u[0]);
    }
}

#[test]
fn every_unit_has_an_entry_for_its_text_as_it_stands() {
    let (units, table) = (rows("conformance/coverage/units.tsv"), rows("conformance/coverage/table.tsv"));
    assert_eq!(units.len(), table.len());
    for (u, t) in units.iter().zip(&table) {
        assert_eq!(u[0], t[0], "the table follows the order of the units");
        assert_eq!(u[1], t[1], "unit {} was judged for another text: judge it anew", u[0]);
        let (class, strength, checks) = (t[2].as_str(), t[3].as_str(), t[4].as_str());
        assert!("DPRIM".contains(class) && class.len() == 1, "unit {}: the class `{class}`", u[0]);
        assert_eq!(class == "D", strength == "-", "unit {}", u[0]);
        assert!(["-", "direct", "partly", "compared", "none"].contains(&strength), "unit {}", u[0]);
        let named = ["direct", "partly"].contains(&strength);
        assert!(!named || !checks.is_empty(), "unit {} names no check", u[0]);
        assert!(strength != "none" || checks.is_empty(), "unit {}", u[0]);
    }
}

fn files(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            if !path.ends_with("target") && !path.ends_with(".lake") {
                files(&path, out);
            }
        } else {
            out.push(path);
        }
    }
}

#[test]
fn every_check_that_the_table_names_exists() {
    let mut all = Vec::new();
    for dir in ["crates", "conformance", "proofs/StreamLog"] {
        files(&repo().join(dir), &mut all);
    }
    let (mut tests, mut cases, mut theorems, mut programs) =
        (BTreeSet::new(), BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
    for path in all {
        let name = path.file_stem().unwrap().to_string_lossy().into_owned();
        let kind = path.extension().and_then(|e| e.to_str()).unwrap_or_default().to_string();
        let text = || std::fs::read_to_string(&path).unwrap_or_default();
        let after = |text: &str, word: &str| -> Vec<String> {
            let end = |c: char| !(c.is_alphanumeric() || "_'.₀₁₂".contains(c));
            text.lines()
                .filter_map(|l| l.trim_start().strip_prefix(word))
                .filter_map(|l| l.split(end).next().map(str::to_string))
                .collect()
        };
        match kind.as_str() {
            "rs" => tests.extend(after(&text(), "fn ")),
            "lean" => theorems.extend(after(&text(), "theorem ").into_iter().chain(after(&text(), "def "))),
            "sl" | "kl1" if path.to_string_lossy().contains("coverage") => {
                programs.insert(name);
            }
            "sl" | "kl1" => {
                cases.insert(name);
            }
            "txt" => {
                cases.extend(text().lines().filter_map(|l| l.split_once(" | ")).map(|(n, _)| n.to_string()))
            }
            _ => {}
        }
    }
    let mut missing = Vec::new();
    for t in rows("conformance/coverage/table.tsv") {
        for check in t[4].split(',').filter(|c| !c.is_empty()) {
            let known = match check.split_once(':') {
                // A case may have several files, `N31-literal`; its number stands for all of them.
                Some(("case", n)) => cases.iter().any(|c| c == n || c.starts_with(&format!("{n}-"))),
                Some(("test", n)) => tests.contains(n),
                Some(("lean", n)) => theorems.iter().any(|t| t == n || t.ends_with(&format!(".{n}"))),
                Some(("program", n)) => programs.contains(n),
                _ => false,
            };
            if !known {
                missing.push(format!("{} names {check}", t[0]));
            }
        }
    }
    assert!(missing.is_empty(), "checks that do not exist: {missing:#?}");
}

/// The programs of `conformance/coverage/programs`, each with its text.
fn programs() -> Vec<(PathBuf, String)> {
    let mut all = Vec::new();
    files(&repo().join("conformance/coverage/programs"), &mut all);
    all.sort();
    all.into_iter().map(|p| (p.clone(), std::fs::read_to_string(p).unwrap().replace("\r\n", "\n"))).collect()
}

fn line<'a>(text: &'a str, key: &str) -> Option<&'a str> {
    text.lines().find_map(|l| l.strip_prefix(key)).map(str::trim)
}

fn syntax(path: &Path) -> Syntax {
    if path.extension().is_some_and(|e| e == "kl1") { Syntax::Kl1 } else { Syntax::Formal }
}

/// Accepted and elaborated, or the first thing that is wrong with it.
fn checked(text: &str, syntax: Syntax) -> Result<streamlog_core::Program, String> {
    let mut p = streamlog_syntax::load(text, syntax).map_err(|e| e[0].to_string())?;
    streamlog_check::elaborate(&mut p).map_err(|e| e[0].to_string())?;
    Ok(p)
}

#[test]
fn the_programs_that_close_gaps_do_what_the_specification_says() {
    let units: BTreeSet<String> =
        rows("conformance/coverage/units.tsv").into_iter().map(|u| u[0].clone()).collect();
    let mut with_events = Vec::new();
    for (path, text) in programs() {
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        let about = line(&text, "% unit:").unwrap_or_else(|| panic!("{name} names no unit"));
        about.split(' ').for_each(|u| assert!(units.contains(u), "{name}: there is no unit {u}"));
        let program = checked(&text, syntax(&path));
        match line(&text, "% expect:") {
            Some("reject") => {
                let reason = line(&text, "% reason:").unwrap_or_else(|| panic!("{name} gives no reason"));
                let why = program.err().unwrap_or_else(|| panic!("{name} is accepted"));
                assert!(why.contains(reason), "{name} is refused for another reason: {why}");
            }
            Some("endless") => {
                let p = program.unwrap_or_else(|e| panic!("{name}: {e}"));
                // Few steps of a search within a search at a time: it never comes to an end anyway.
                let machine = Machine::new(&p).unwrap().with_sub_steps(50);
                let mut observe = |_: &State, _: &Fired| Ok(());
                let start = &mut machine.initial();
                let budget = 300;
                let (trace, end) =
                    run(&machine, start, &Schedule::RoundRobin, &mut Silent, budget, &mut observe).unwrap();
                assert_eq!(Some(show_trace(&trace).as_str()), line(&text, "% shows:"), "{name}");
                assert_eq!(end, streamlog_psi::End::Budget, "{name} ends");
            }
            _ => {
                // Without inputs, the reference machine shows exactly the traces that the file names.
                if line(&text, "% input:").is_none() {
                    let p = program.unwrap_or_else(|e| panic!("{name}: {e}"));
                    let machine = Machine::new(&p).unwrap();
                    let options = Exploration { max_states: 20_000, ..Exploration::default() };
                    let runs = every_run(&machine, machine.initial(), &[], &options).unwrap();
                    assert!(runs.incomplete.is_none() && !runs.more, "{name} has too many runs");
                    let shown: BTreeSet<String> = runs.traces.iter().map(|t| show_trace(t)).collect();
                    let named: BTreeSet<String> = text
                        .lines()
                        .filter_map(|l| l.strip_prefix("% events:"))
                        .map(|l| l.trim().to_string())
                        .collect();
                    assert_eq!(shown, named, "{name}");
                }
                with_events.push(path);
            }
        }
    }
    // Both machines, over every order of steps.
    let out = Command::new(env!("CARGO_BIN_EXE_streamlog")).arg("test").args(&with_events).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stdout));
}

/// An environment that gives each channel on which a task receives the same few values.
struct Giving<'a>(&'a [(Symbol, Ty)], usize);

impl Environment for Giving<'_> {
    fn input(&mut self, receiving: &[Symbol]) -> Option<(Symbol, Term)> {
        self.1 += 1;
        let (c, t) = self.0.iter().find(|(c, _)| receiving.contains(c)).filter(|_| self.1 < 6)?;
        match t {
            Ty::Int => Some((c.clone(), Term::int(1))),
            Ty::Str => Some((c.clone(), Term::Str("a".into()))),
            _ => None,
        }
    }
}

#[test]
fn the_cases_use_every_rule_of_execution() {
    let mut texts: Vec<(Syntax, String)> = conformance(&repo().join("conformance"))
        .into_iter()
        .filter(|s| !s.includes_files() && !s.is_rejection())
        .map(|s| (if s.kl1 { Syntax::Kl1 } else { Syntax::Formal }, s.text))
        .collect();
    texts.splice(0..0, programs().into_iter().map(|(p, t)| (syntax(&p), t)));
    // All names of rules, from the place where the reference machine gives them.
    let source = read("crates/streamlog-psi/src/machine.rs");
    let rules: Vec<&str> = source
        .lines()
        .filter_map(|l| l.trim().strip_prefix("Rule::")?.split_once(" => \"")?.1.strip_suffix("\","))
        .collect();
    assert!(rules.len() > 40, "{rules:?}");
    let mut seen: BTreeSet<String> = BTreeSet::new();
    for (syntax, text) in texts {
        if rules.iter().all(|r| seen.contains(*r)) {
            break;
        }
        let Ok(p) = checked(&text, syntax) else { continue };
        let Ok(machine) = Machine::new(&p) else { continue };
        let machine = machine.with_sub_steps(50);
        for schedule in [Schedule::RoundRobin, Schedule::Random(1), Schedule::Random(2)] {
            let mut observe = |_: &State, fired: &Fired| {
                seen.insert(fired.rule.to_string());
                Ok(())
            };
            let mut world = Giving(&p.ext, 0);
            let _ = run(&machine, &mut machine.initial(), &schedule, &mut world, 400, &mut observe);
        }
    }
    let missing: Vec<&&str> = rules.iter().filter(|r| !seen.contains(**r)).collect();
    assert!(missing.is_empty(), "no case of the suite uses {missing:?}");
}

#[test]
fn the_documents_state_the_table_as_it_is() {
    let table = rows("conformance/coverage/table.tsv");
    let count = |class: &str, strength: &str| {
        table.iter().filter(|t| class.contains(t[2].as_str()) && t[3] == strength).count().to_string()
    };
    let page = read("conformance/coverage/README.md");
    for (what, class) in [("programs", "P"), ("runs", "R"), ("the implementation", "I"), ("mathematics", "M")]
    {
        let row = format!(
            "| {what} | {} | {} | {} | {} |",
            count(class, "direct"),
            count(class, "partly"),
            count(class, "compared"),
            count(class, "none")
        );
        assert!(page.contains(&row), "conformance/coverage/README.md should say: {row}");
    }
}

/// §1.1: the eight words name nothing, in either syntax; as a namespace, behind one and as a type parameter they are names like others.
#[test]
fn a_reserved_word_names_nothing() {
    let formal = [
        ("a constant", "data t = W | b\nproc q : +t\nq(x) :- (x = W) . 0\nmain = q(W) . 0\n"),
        ("a constructor", "data t = W(int) | b\nproc q : +t\nq(x) :- (x = W(1)) . 0\nmain = q(W(1)) . 0\n"),
        ("a data type", "data W = a | b\nproc q : +W\nq(x) :- (x = a) . 0\nmain = q(a) . 0\n"),
        ("a predicate", "pred W : −int\nW(x) :- (x = 1) . 0\nmain = (∃x:int) once W(x) . out⟨x⟩ . 0\n"),
        ("a table", "table W : −int\nrows (1)\nmain = (∃x:int) once W(x) . out⟨x⟩ . 0\n"),
        ("a procedure", "proc W : +int\nW(x) :- out⟨x⟩ . 0\nmain = W(1) . 0\n"),
        ("a channel of Ext", "ext W : ch(int)\nmain = W⟨1⟩ . 0\n"),
        ("a channel", "main = (νW:int, 1) W⟨1⟩ . W(x) . out⟨x⟩ . 0\n"),
        ("a future", "main = (νW:int) (W! := 1) . wait W(x) . out⟨x⟩ . 0\n"),
        ("a variable", "main = (∃W:int) (W = 1) . out⟨W⟩ . 0\n"),
        ("a parameter", "proc q : +int\nq(W) :- out⟨W⟩ . 0\nmain = q(1) . 0\n"),
    ];
    let kl1 = [
        ("a constant", ":- data t = W | b.\n:- proc q(+t).\nq(X) :- X = W.\nmain :- q(W).\n"),
        ("a constructor", ":- data t = W(int) | b.\n:- proc q(+t).\nq(X) :- X = W(1).\nmain :- q(W(1)).\n"),
        ("a data type", ":- data W = a | b.\n:- proc q(+W).\nq(X) :- X = a.\nmain :- q(a).\n"),
        ("a predicate", ":- pred W(-int).\nW(X) :- X = 1.\nmain :- once W(X), out ! X.\n"),
        ("a table", ":- table W(-int) = {(1)}.\nmain :- once W(X), out ! X.\n"),
        ("a procedure", ":- proc W(+int).\nW(X) :- out ! X.\nmain :- W(1).\n"),
        ("a channel of Ext", ":- ext W : ch(int).\nmain :- W ! 1.\n"),
    ];
    let words = ["member", "tup", "all", "tabled", "once", "if", "wait", "spawn"];
    let forms = formal
        .iter()
        .map(|(what, text)| (what, format!("ext out : ch(int)\n{text}"), Syntax::Formal))
        .chain(kl1.iter().map(|(what, text)| (what, format!(":- ext out : ch(int).\n{text}"), Syntax::Kl1)));
    for (what, text, syntax) in forms {
        let with = |word: &str| checked(&text.replace('W', word), syntax);
        with("plain").unwrap_or_else(|e| panic!("{what}, {syntax:?}: {e}"));
        for word in words {
            assert!(with(word).is_err(), "`{word}` is accepted as the name of {what}, {syntax:?}");
        }
    }
    for word in words {
        let text = format!(
            "ext out : ch(int)\ndata a::{word} = {word}::c | b\nproc {word}::f : +'{word}\n{word}::f(x) :- out⟨1⟩ . 0\n\
             proc g : +a::{word}\ng(x) :- (x = {word}::c) . {word}::f(x) . 0\nmain = g({word}::c) . 0\n"
        );
        checked(&text, Syntax::Formal).unwrap_or_else(|e| panic!("`{word}` in a qualified name: {e}"));
    }
}

/// §1.2: the written forms of strings and sets, in a trace.
#[test]
fn strings_and_sets_are_written_as_the_specification_says() {
    let shown = |t: &str, value: &str| {
        let p = checked(&format!("ext out : ch({t})\nmain = out⟨{value}⟩ . 0\n"), Syntax::Formal)
            .unwrap_or_else(|e| panic!("{value}: {e}"));
        let machine = Machine::new(&p).unwrap();
        let (trace, _) = run(
            &machine,
            &mut machine.initial(),
            &Schedule::RoundRobin,
            &mut Silent,
            100,
            &mut |_: &State, _: &Fired| Ok(()),
        )
        .unwrap();
        show_trace(&trace).trim_start_matches("out!").trim_end_matches(" ✓").to_string()
    };
    for (n, as_written) in [(0x22, "\\\""), (0x5C, "\\\\"), (0x0A, "\\n"), (0x09, "\\t"), (0x0D, "\\r")] {
        assert_eq!(shown("string", &format!("\"\\u{{{n:x}}}\"")), format!("\"{as_written}\""));
    }
    for n in (0..=0x1F)
        .chain(0x7F..=0x9F)
        .chain([0x2028, 0x2029, 0xFEFF])
        .filter(|n| ![0x0A, 0x09, 0x0D].contains(n))
    {
        // Written with leading zeros and capitals, and shown without.
        assert_eq!(shown("string", &format!("\"\\u{{{n:06X}}}\"")), format!("\"\\u{{{n:x}}}\""));
    }
    for c in [
        ' ',
        '\'',
        '%',
        '/',
        '\u{A0}',
        '\u{AD}',
        'é',
        '\u{301}',
        '\u{200B}',
        '\u{2027}',
        '\u{FFFD}',
        '𝄞',
        '\u{10FFFF}',
    ] {
        assert_eq!(shown("string", &format!("\"\\u{{{:x}}}\"", u32::from(c))), format!("\"{c}\""));
    }
    assert_eq!(shown("set(int)", "{ 3, 1, 2, 1 }"), "{1,2,3}");
    assert_eq!(shown("set(int)", "{ }"), "{}");
    assert_eq!(shown("set(string)", r#"{"Z", "a", "B"}"#), r#"{"B","Z","a"}"#);
    assert_eq!(shown("set(set(rat))", "{{1/2, 0}, {}}"), "{{},{0,1/2}}");
}
