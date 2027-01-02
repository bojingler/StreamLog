//! Every trace that a program in the neutral form may show, by the reference machine: to make the second part of the check by another model, and to judge the programs of its third part.

use super::{judged, list, program, q, read, term};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use streamlog_core::*;
use streamlog_gen::edits::{EditRng, edit};
use streamlog_gen::sources::{Source, conformance, fenced};
use streamlog_psi::{Exploration, Fired, Machine, Schedule, Silent, every_run, run};
use streamlog_syntax::Syntax;

type Inputs = Vec<(Symbol, Term)>;

/// What an exploration found out.
pub struct Found {
    /// The traces of the runs that end or wait for ever, each as its labels.
    pub traces: BTreeSet<Vec<String>>,
    /// Why they are not all: a run that never ends, a loop that shows something, or a bound.
    pub open: Option<String>,
    pub states: usize,
}

/// Every trace of a program that was accepted, each input given when the run waits.
pub fn explored(p: &Program, inputs: &Inputs, max_states: usize) -> Result<Found, String> {
    // A search within a search may have no end: a few of its steps at a time, so that the bounds are looked at between them.
    let machine = Machine::new(p)?.with_sub_steps(500);
    // Only programs for a set have to be quick: the bound of time never changes what is found, it only leaves a program out.
    let deadline = Some(
        std::time::Instant::now() + std::time::Duration::from_secs(if max_states > 100_000 { 60 } else { 2 }),
    );
    let options = Exploration { max_states, keep: 400, deadline, ..Exploration::default() };
    let runs = every_run(&machine, machine.initial(), inputs, &options)?;
    let open = match (&runs.incomplete, runs.more, &runs.endless) {
        (Some(why), _, _) => Some(why.clone()),
        (_, true, _) => Some("more traces than are kept".into()),
        (_, _, Some(_)) => Some("a run that never ends".into()),
        _ => None,
    };
    let traces = runs.traces.iter().map(|t| t.iter().map(ToString::to_string).collect()).collect();
    Ok(Found { traces, open, states: runs.coverage.states })
}

/// The program of a neutral text as the checker leaves it, or why it is refused.
pub fn accepted(p: Program) -> Result<Program, String> {
    // As the front end does it: what runs has no ascriptions, since `(t : τ)` is the term `t` (§1.3), and the checker sees the program as it was written.
    let mut p = match p.stripped() {
        Some(mut stripped) => {
            stripped.annotated = Some(Box::new(p));
            stripped
        }
        None => p,
    };
    streamlog_check::elaborate(&mut p).map_err(|e| e[0].to_string())?;
    Ok(p)
}

fn json(traces: &BTreeSet<Vec<String>>) -> String {
    list(traces, |t| list(t, |l| q(l)))
}

/// `traces <directory>`: for each case of it the verdict, whether the traces are all there are, and the traces.
pub fn traces(dir: &Path) {
    for file in files(dir) {
        let text = std::fs::read_to_string(&file).unwrap();
        let line = match read::case(&text).and_then(|c| Ok((accepted(c.program)?, c.inputs))) {
            Err(why) => format!("reject\t{}\t[]", why.replace(['\n', '\t'], " ")),
            Ok((p, inputs)) => match explored(&p, &inputs, 200_000) {
                Err(why) => format!("fault\t{why}\t[]"),
                Ok(found) => format!("accept\t{}\t{}", found.open.unwrap_or_default(), json(&found.traces)),
            },
        };
        println!("{}\t{line}", stem(&file));
    }
}

fn files(dir: &Path) -> Vec<std::path::PathBuf> {
    let mut files: Vec<_> = std::fs::read_dir(dir).unwrap().map(|f| f.unwrap().path()).collect();
    files.retain(|f| f.extension().is_some_and(|e| e == "json"));
    files.sort();
    files
}

fn stem(file: &Path) -> String {
    file.file_stem().unwrap().to_string_lossy().into_owned()
}

/// `probe <directory>`: programs that somebody wrote from the specification, each with what they expect of it. One line for each: its name, the unit that it is about,
/// `as expected`, `OTHERWISE`, `undecided` or `unreadable`, what we say, and what was expected.
pub fn probe(dir: &Path) {
    for file in files(dir) {
        let text = std::fs::read_to_string(&file).unwrap();
        let (unit, result, ours, expected) = match read::case(&text) {
            Err(why) => (String::new(), "unreadable", why, String::new()),
            Ok(case) => judged_probe(case),
        };
        println!("{}\t{unit}\t{result}\t{}\t{expected}", stem(&file), ours.replace(['\n', '\t'], " "));
    }
}

fn judged_probe(case: read::Case) -> (String, &'static str, String, String) {
    let read::Case { unit, program, inputs, expect } = case;
    let say = |same: bool| if same { "as expected" } else { "OTHERWISE" };
    let p = match (accepted(program), &expect) {
        (Err(why), read::Expect::Reject) => {
            return (unit, "as expected", format!("reject: {why}"), "reject".into());
        }
        (Err(why), _) => return (unit, "OTHERWISE", format!("reject: {why}"), expect.to_string()),
        (Ok(_), read::Expect::Reject) => return (unit, "OTHERWISE", "accept".into(), "reject".into()),
        (Ok(_), read::Expect::Accept) => return (unit, "as expected", "accept".into(), "accept".into()),
        (Ok(p), _) => p,
    };
    let found = match explored(&p, &inputs, 200_000) {
        Ok(found) => found,
        Err(why) => return (unit, "OTHERWISE", format!("fault of the machine: {why}"), expect.to_string()),
    };
    let ours =
        json(&found.traces) + &found.open.as_ref().map(|why| format!(" and {why}")).unwrap_or_default();
    let result = match &expect {
        read::Expect::Traces(all) if found.open.is_none() => say(*all == found.traces),
        // Not all are known: one that we cannot show is no proof that it does not exist.
        read::Expect::Traces(all) if found.traces.is_subset(all) => "undecided",
        read::Expect::Traces(_) => "OTHERWISE",
        read::Expect::Some { possible, impossible } => {
            if impossible.iter().any(|t| found.traces.contains(t)) {
                "OTHERWISE"
            } else if possible.is_subset(&found.traces) && (impossible.is_empty() || found.open.is_none()) {
                "as expected"
            } else if found.open.is_some() {
                "undecided"
            } else {
                "OTHERWISE"
            }
        }
        _ => "as expected",
    };
    (unit, result, ours, expect.to_string())
}

/// Without the declarations that the rest does not need.
fn pruned(p: &Program) -> Program {
    let fine = |p: &Program| accepted(p.clone()).is_ok();
    let mut p = p.clone();
    for name in p.decl_order.clone() {
        let mut less = p.clone();
        less.decl_order.retain(|n| *n != name);
        less.preds.remove(&name);
        less.clauses.remove(&name);
        less.tables.remove(&name);
        less.procs.remove(&name);
        less.proc_clauses.remove(&name);
        if fine(&less) {
            p = less;
        }
    }
    for (c, _) in p.ext.clone() {
        let mut less = p.clone();
        less.ext.retain(|(d, _)| *d != c);
        if fine(&less) {
            p = less;
        }
    }
    for d in p.datas.clone().iter().filter(|d| !d.is_prelude()) {
        let mut less = p.clone();
        less.datas.retain(|e| e.name != d.name);
        // The places of constructors do not change: they are counted within a type.
        if fine(&less) {
            p = less;
        }
    }
    p
}

/// The rules that a few runs of the program take.
fn rules(p: &Program) -> BTreeSet<String> {
    let mut seen = BTreeSet::new();
    let Ok(machine) = Machine::new(p) else { return seen };
    let machine = machine.with_sub_steps(500);
    for schedule in std::iter::once(Schedule::RoundRobin).chain((0..6).map(Schedule::Random)) {
        let mut observe = |_: &streamlog_psi::State, fired: &Fired| {
            seen.insert(fired.rule.to_string());
            Ok(())
        };
        let _ = run(&machine, &mut machine.initial(), &schedule, &mut Silent, 2_000, &mut observe);
    }
    seen
}

/// Programs that take inputs, which the other sources hardly have: each is edited like those.
pub const ASKED: &str = ":- ext inp : ch(int).\n:- ext ask : ch(int).\n:- ext out : ch(int).\n";
pub const ASKING: [&str; 9] = [
    "main :- inp ? X, out ! X, inp ? Y, out ! Y.",
    "main :- (inp ? X, out ! X | inp ? Y, once int::add(Y, 10, Z), out ! Z).",
    "main :- on inp ? X then out ! X else out ! 0.",
    "main :- (on inp ? X then out ! X else out ! 0 | ask ? Y, out ! Y).",
    ":- proc fwd(+snd(int)).\nfwd(C) :- inp ? X, C ! X.\nmain :- new C : ch(int, 1), spawn fwd(C⁺), on C⁻ ? X then out ! X else out ! 0.",
    ":- proc g(+int).\ng(N) :- inp ? X, X = N, out ! X.\nmain :- new W : fut(std::outcome), group W! g(1), wait(W, _), out ! 9.",
    ":- proc g(+int).\ng(N) :- on inp ? X then X = N, out ! X else out ! 0.\nmain :- new W : fut(std::outcome), group W! g(2), wait(W, _), on inp ? Y then out ! Y else out ! 1.",
    "main :- inp ? X, if ord::lt(1, X) then out ! X else ask ? Y, out ! Y.",
    "main :- new F : fut(int), (inp ? X, F! := X | wait(F, Y), out ! Y | ask ? Z, out ! Z).",
];

/// A case: the program in the neutral form with its inputs, and what it may show.
struct Made {
    text: String,
    traces: BTreeSet<Vec<String>>,
    states: usize,
    rules: BTreeSet<String>,
}

fn case_text(form: &str, inputs: &Inputs) -> String {
    let inputs = list(inputs, |(c, v)| format!(r#"{{"channel":{},"value":{}}}"#, q(c.as_str()), term(v)));
    format!("{{\n\"inputs\":{inputs},\n\"program\":{form}}}\n")
}

/// The case of a text, if it is a program of Section 1 that is accepted and all of whose runs end within the bounds.
fn made(text: &str, syntax: Syntax, give: bool, bound: usize) -> Option<Made> {
    let (form, why) = judged(text, syntax)?;
    if why.is_some() {
        return None;
    }
    let form = program(&pruned(&read::program(&form).ok()?))?;
    let p = accepted(read::program(&form).ok()?).ok()?;
    let mut inputs = Inputs::new();
    if give {
        for n in 1..=2 {
            for (c, t) in &p.ext {
                let value = match t {
                    Ty::Int => Term::int(n),
                    Ty::Str => Term::Str(format!("s{n}").as_str().into()),
                    _ => continue,
                };
                inputs.push((c.clone(), value));
            }
        }
    }
    let found = explored(&p, &inputs, bound).ok()?;
    let takes = found.traces.iter().flatten().any(|l| l.contains('?'));
    if found.open.is_some() || found.traces.len() > 40 || form.len() > 40_000 || give && !takes {
        return None;
    }
    let mut rules = rules(&p);
    for (word, rule) in [
        ("\"goal\":\"not\"", "S-NOT"),
        ("\"goal\":\"aggregate\"", "S-AGG"),
        ("\"goal\":\"exists\"", "S-EXISTS"),
        ("\"goal\":\"unify\"", "S-UNIFY"),
    ] {
        if form.contains(word) {
            rules.insert(rule.into());
        }
    }
    for trace in &found.traces {
        for label in trace {
            if label.contains('?') {
                rules
                    .insert(if form.contains("\"process\":\"on\"") { "R-IN with on" } else { "R-IN" }.into());
            }
            for (word, rule) in [("caught(", "caught"), ("err(", "err"), ("δ", "deadlock")] {
                if label.starts_with(word) {
                    rules.insert(rule.into());
                }
            }
        }
    }
    Some(Made { text: case_text(&form, &inputs), traces: found.traces, states: found.states, rules })
}

/// `runs <conformance> <skills> <out> <count> <first seed>`: the required cases with a trace, and hidden programs in which each rule is used, with every trace that they may show.
pub fn set(cases: &Path, skills: &Path, out: &Path, count: usize, first: u64) {
    for dir in ["cases", "hidden"] {
        std::fs::create_dir_all(out.join(dir)).unwrap();
    }
    let syntax = |s: &Source| if s.kl1 { Syntax::Kl1 } else { Syntax::Formal };
    let mut sources: Vec<Source> = conformance(cases);
    let mut given = BTreeMap::new();
    for s in &sources {
        let required = ["controls/", "spawn/", "bulk/"].iter().any(|d| s.name.starts_with(d));
        let Some((_, case)) = s.name.split_once(", case ") else { continue };
        if let (true, Some(m)) = (required, made(&s.text, syntax(s), false, 20_000)) {
            // What we say of a required case has to be what the specification says: one trace, if its script is one.
            if let Some(script) =
                s.script.as_ref().filter(|s| s.ends_with(" ✓") || s.ends_with(" δ") || *s == "δ" || *s == "✓")
            {
                let ours: Vec<String> = m.traces.iter().map(|t| t.join(" ")).collect();
                if !script.contains([';', '{', '?', '|']) && ours != [script.clone()] {
                    println!("{case}: the specification says {script}, and we say {ours:?}");
                }
            }
            given.insert(case.replace([' ', '@'], "-"), m);
        }
    }
    let mut key = String::new();
    let mut known = BTreeSet::new();
    for (name, m) in &given {
        known.insert(m.text.clone());
        std::fs::write(out.join("cases").join(format!("{name}.json")), &m.text).unwrap();
        key += &format!("{name}\t{}\t{}\n", m.states, json(&m.traces));
    }
    std::fs::write(out.join("cases.tsv"), key).unwrap();
    println!("{} required cases", given.len());

    // Some with inputs, with their traces beside them, to show what is meant.
    std::fs::create_dir_all(out.join("examples")).unwrap();
    for (n, text) in ASKING.iter().take(4).enumerate() {
        if let Some(m) = made(&format!("{ASKED}{text}\n"), Syntax::Kl1, true, 1_500) {
            let text = m.text.trim_end();
            let text = text.strip_suffix('}').unwrap_or(text).trim_end();
            let text = format!("{text},\n\"traces\":{}\n}}\n", json(&m.traces));
            std::fs::write(out.join("examples").join(format!("I{}.json", n + 1)), text).unwrap();
        }
    }
    if count == 0 {
        return;
    }

    sources.extend(fenced(skills));
    sources.retain(|s| !s.includes_files() && !s.is_rejection());
    let mut texts: Vec<(Syntax, String)> = sources.iter().map(|s| (syntax(s), s.text.clone())).collect();
    for seed in 0..400 {
        let mut rng = streamlog_gen::Rng::new(first.wrapping_add(seed));
        texts.push((Syntax::Formal, streamlog_gen::concurrent_v013(&mut rng, 3 + seed as usize % 4)));
    }
    let others = texts.len();
    while texts.len() < others + others / 4 {
        let program = ASKING[texts.len() % ASKING.len()];
        texts.push((Syntax::Kl1, format!("{ASKED}{program}\n")));
    }
    let mut by_rule: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    let mut all: Vec<Made> = Vec::new();
    let until = std::time::Instant::now() + std::time::Duration::from_secs(240);
    for seed in 0..40_000u64 {
        if std::time::Instant::now() > until {
            break;
        }
        let (syntax, text) = &texts[(seed as usize * 7919) % texts.len()];
        let mut rng = EditRng::new(seed.wrapping_add(first));
        let mut text = text.clone();
        for _ in 0..1 + seed % 3 {
            text = edit(&text, &mut rng).0;
        }
        let give = text.contains("inp ?") || seed % 5 == 0;
        let Some(m) = made(&text, *syntax, give, 1_500) else { continue };
        // A program that shows nothing, or that only shows its one end, tells little.
        let dull = m.traces.iter().all(|t| t.len() < 2) && m.states < 12;
        if dull || !known.insert(m.text.clone()) {
            continue;
        }
        for r in &m.rules {
            by_rule.entry(r.clone()).or_default().push(all.len());
        }
        all.push(m);
    }
    println!("{} programs to choose from", all.len());
    let mut order: Vec<(&String, &Vec<usize>)> = by_rule.iter().collect();
    order.sort_by_key(|(_, v)| v.len());
    let (mut chosen, mut taken, mut at) = (Vec::new(), BTreeSet::new(), 0);
    while chosen.len() < count && order.iter().any(|(_, v)| v.len() > at) {
        for (_, v) in &order {
            if let Some(i) = v.get(at) {
                if chosen.len() < count && taken.insert(*i) {
                    chosen.push(*i);
                }
            }
        }
        at += 1;
    }
    let mut rng = EditRng::new(first ^ 7);
    for i in (1..chosen.len()).rev() {
        chosen.swap(i, rng.below(i + 1));
    }
    let mut key = String::new();
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    for (n, i) in chosen.iter().enumerate() {
        let m = &all[*i];
        m.rules.iter().for_each(|r| *counts.entry(r).or_default() += 1);
        std::fs::write(out.join("hidden").join(format!("M{:04}.json", n + 1)), &m.text).unwrap();
        key += &format!("M{:04}\t{}\t{}\n", n + 1, m.states, json(&m.traces));
    }
    std::fs::write(out.join("hidden.tsv"), key).unwrap();
    println!("{} hidden programs; uses of each rule: {counts:?}", chosen.len());
}
