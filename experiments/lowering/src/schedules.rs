//! Runs of the reference machine, one program on a line with its runs: to be held against the rules by the checker of traces that is proven in Lean
//! (`proofs/Run/Traces.lean`).
//!
//! A run is written as its steps, each with the number of the task and the name of the rule, with what it showed, and with its end. The numbers are those that
//! the checker gives to the tasks: 0 for the first, and each new one the next above all that are there.

use super::runs::accepted;
use super::{judged, list, q, read, term};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::Path;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use streamlog_core::*;
use streamlog_gen::edits::{EditRng, edit};
use streamlog_gen::sources::{Source, conformance, fenced};
use streamlog_gen::{Rng, concurrent_program, concurrent_v013, eligible, eligible_v012};
use streamlog_psi::{Enabled, Machine, Rule};
use streamlog_syntax::{Syntax, parse_value, split_input};

/// So many steps may a run have, those within searches apart; with them as many as its program is given. A search within a search that never ends costs more with
/// every step, so random programs are given few.
const STEPS: usize = 400;

type Inputs = Vec<(Symbol, Term)>;

/// Programs for the rules that the suite and the generators hardly reach, in the KL1-flavoured syntax.
const OWN: [(&str, &str); 11] = [
    (
        "a group within a group is aborted from above",
        ":- ext out : ch(int).\n:- ext end : ch(std::outcome).\n:- proc outer(prom(std::outcome)).\nouter(V) :- group V inner(0), 1 = 2.\n\
         :- proc inner(+int).\ninner(N) :- out ! 1, out ! 2, out ! 3.\n\
         main :- new W : fut(std::outcome), new V : fut(std::outcome), group W! outer(V!), wait(W, X), end ! X, wait(V, Y), end ! Y.",
    ),
    (
        "three groups, the middle one fails",
        ":- ext out : ch(int).\n:- ext end : ch(std::outcome).\n:- proc one(+int).\none(N) :- new W : fut(std::outcome), group W! two(0), wait(W, X), end ! X, out ! 1.\n\
         :- proc two(+int).\ntwo(N) :- new W : fut(std::outcome), group W! three(0), 1 = 2, wait(W, X), end ! X.\n\
         :- proc three(+int).\nthree(N) :- out ! 3, out ! 4.\nmain :- new W : fut(std::outcome), group W! one(0), wait(W, X), end ! X.",
    ),
    (
        "a blocked sender whose reader goes away",
        ":- ext out : ch(int).\n:- proc prod(+snd(int)).\nprod(C) :- C ! 1, C ! 2, C ! 3, out ! 9.\n\
         main :- new C : ch(int, 1), spawn prod(C⁺), C⁻ ? X, out ! X.",
    ),
    (
        "blocked senders and a reader that takes its time",
        ":- ext out : ch(int).\n:- proc prod(+snd(int), +int).\nprod(C, N) :- C ! N, C ! N, out ! N.\n:- proc eat(+rcv(int)).\n\
         eat(C) :- on C ? X then out ! X, eat(C) else out ! 0.\n\
         main :- new C : ch(int, 1), spawn prod(C⁺, 1), spawn prod(C⁺, 2), eat(C⁻).",
    ),
    (
        "the end of a marked stream, with `on` and without",
        ":- ext out : ch(int).\n:- proc prod(+snd(int), +int).\nprod(C, N) :- C ! N, N = 1, out ! N.\n:- proc eat(+rcv(int)).\n\
         eat(C) :- on C ? X then out ! X, eat(C) else out ! 0.\n:- proc take(+rcv(int)).\ntake(C) :- C ? X, out ! X, C ? Y, out ! Y.\n\
         main :- new C : ch(int, 2), new E : ch(int, 2), spawn prod(C⁺, 1), spawn prod(C⁺, 2), spawn prod(E⁺, 2), spawn take(E⁻), eat(C⁻).",
    ),
    (
        "promises in messages that nobody takes",
        ":- ext out : ch(int).\n:- proc ask(+snd(int; prom(int)), +int).\nask(C, N) :- new F : fut(int), C ! (N; F!), wait(F, X), out ! X.\n\
         main :- new C : ch(int; prom(int), 2), spawn ask(C⁺, 1), spawn ask(C⁺, 2), C⁻ ? (N; P), P := N.",
    ),
    (
        "members that wait when their group fails",
        ":- ext out : ch(int).\n:- ext end : ch(std::outcome).\n:- proc g(+int).\n\
         g(N) :- new F : fut(int), new C : ch(int, 1), spawn waits(F), spawn reads(C⁻), spawn sends(C⁺), 1 = 2, F! := 1.\n\
         :- proc waits(+fut(int)).\nwaits(F) :- wait(F, X), out ! X.\n:- proc reads(+rcv(int)).\nreads(C) :- C ? X, out ! X, C ? Y, out ! Y.\n\
         :- proc sends(+snd(int)).\nsends(C) :- C ! 1, C ! 2, C ! 3.\nmain :- new W : fut(std::outcome), group W! g(0), wait(W, X), end ! X.",
    ),
    (
        "two inputs for a group and one beside it",
        ":- ext inp : ch(int).\n:- ext out : ch(int).\n:- ext end : ch(std::outcome).\n:- proc g(+int).\ng(N) :- inp ? X, X = 2, out ! X.\n\
         main :- new W : fut(std::outcome), group W! g(0), inp ? Y, out ! Y, wait(W, X), end ! X.",
    ),
    (
        "a future that fails with its owner",
        ":- ext out : ch(int).\n:- proc own(prom(int), +int).\nown(P, N) :- N = 1, P := N.\n\
         main :- new F : fut(int), new G : fut(int), spawn own(F!, 1), spawn own(G!, 2), (wait(F, X), out ! X | wait(G, Y), out ! Y).",
    ),
    (
        "searches beside one another",
        ":- ext out : ch(int).\n:- ext found : ch(set(int)).\n:- table t(-int, -int) = {(1, 2), (1, 3), (2, 3), (3, 3)}.\n:- pred p(+int, -int).\n\
         p(X, Y) :- t(X, Y).\np(X, Y) :- t(X, Z), t(Z, Y).\n:- proc ask(+int).\n\
         ask(N) :- exists S : set(int), S = all(Y : p(N, Y)), found ! S, if t(N, 2) then once p(N, Z), out ! Z else out ! 0.\n\
         main :- spawn ask(1), spawn ask(2), spawn ask(4), ask(3).",
    ),
    (
        "what a removed member owned is read outside its group",
        ":- ext out : ch(int).\n:- proc g(prom(int), +snd(int)).\ng(P, C) :- spawn keeps(P, C), 1 = 2.\n:- proc keeps(prom(int), +snd(int)).\n\
         keeps(P, C) :- out ! 1, C ! 2, out ! 3, P := 4.\n\
         main :- new W : fut(std::outcome), new F : fut(int), new C : ch(int, 1), group W! g(F!, C⁺), (wait(F, X), out ! X | on C⁻ ? Y then out ! Y else out ! 0).",
    ),
];

/// A value of the type, in writing: another one for another `n`.
fn value(p: &Program, t: &Ty, n: usize) -> Option<String> {
    Some(match t {
        Ty::Int => n.to_string(),
        Ty::Rat => format!("{n}/3"),
        Ty::Str => format!("\"s{n}\""),
        Ty::Set(t) => format!("{{{}}}", value(p, t, n)?),
        Ty::Data(d, args) => match (d.as_str(), &args[..]) {
            ("list", [t]) => format!("cons({},nil)", value(p, t, n)?),
            ("option", [t]) => format!("some({})", value(p, t, n)?),
            ("pair", [a, b]) => format!("pair({},{})", value(p, a, n)?, value(p, b, n + 1)?),
            _ => {
                let d = p.datas.iter().find(|e| e.name == *d)?;
                let constants: Vec<_> = d.alts.iter().filter(|(_, args)| args.is_empty()).collect();
                constants.get(n % constants.len().max(1))?.0.to_string()
            }
        },
        _ => return None,
    })
}

/// What the environment gives: what the file says, or else three values for each channel.
fn inputs(p: &Program, text: &str) -> Inputs {
    let said = text.lines().filter_map(|l| l.trim().strip_prefix("% input:"));
    let said: Inputs = said
        .filter_map(split_input)
        .filter_map(|(c, v)| Some((Symbol::new(c), parse_value(p, v).ok()?)))
        .collect();
    if !said.is_empty() {
        return said;
    }
    let each = (1..=3).flat_map(|n| p.ext.iter().map(move |(c, t)| (c, t, n)));
    each.filter_map(|(c, t, n)| Some((c.clone(), parse_value(p, &value(p, t, n)?).ok()?))).collect()
}

fn error(e: &ErrorValue) -> String {
    let (mut e, mut words) = (e, vec![]);
    while let ErrorValue::Poisoned(inner) = e {
        words.push("poisoned");
        e = inner;
    }
    words.push(match e {
        ErrorValue::Fail => "fail",
        ErrorValue::Closed => "closed",
        ErrorValue::Dropped => "dropped",
        _ => "aborted",
    });
    list(words, q)
}

fn label(l: &Label) -> Option<String> {
    let at = |kind: &str, c: &Symbol, v: &Term| {
        format!(r#"{{"label":"{kind}","channel":{},"value":{}}}"#, q(c.as_str()), term(v))
    };
    Some(match l {
        Label::Out(c, v) => at("out", c, v),
        Label::In(c, v) => at("in", c, v),
        Label::Err(e) => format!(r#"{{"label":"err","error":{}}}"#, error(e)),
        Label::Caught(e) => format!(r#"{{"label":"caught","error":{}}}"#, error(e)),
        Label::Tau | Label::Halt(_) => return None,
    })
}

/// One run: what it showed with its end, and the whole of it.
fn run(machine: &Machine, given: &Inputs, most: usize, rng: &mut Rng) -> Option<(String, String)> {
    let mut s = machine.initial();
    let mut given: BTreeMap<&Symbol, VecDeque<&Term>> =
        given.iter().fold(BTreeMap::new(), |mut all, (c, v)| {
            all.entry(c).or_insert_with(VecDeque::new).push_back(v);
            all
        });
    let mut numbers: BTreeMap<TaskId, usize> = [(TaskId::root(), 0)].into();
    let (mut steps, mut trace, mut total) = (vec![], vec![], 0);
    loop {
        if let Some(outcome) = machine.halt(&s) {
            let end = if matches!(outcome, Outcome::Completed) { "ok" } else { "dead" };
            let shown = format!(r#""trace":[{}],"end":"{end}""#, trace.join(","));
            return Some((shown.clone(), format!(r#"{{"steps":[{}],{shown}}}"#, steps.join(","))));
        }
        total += 1;
        if steps.len() > STEPS || total > most {
            return None;
        }
        let mut ways: Vec<(TaskId, Option<Rule>)> = vec![];
        for (id, e) in machine.enabled_all(&s) {
            match e {
                Enabled::Step(_) => {
                    ways.extend(machine.alternatives(&s, &id).into_iter().map(|r| (id.clone(), Some(r))))
                }
                Enabled::Input(c) if given.get(&c).is_some_and(|v| !v.is_empty()) => ways.push((id, None)),
                // No task of a well-typed state is ever stuck (Theorem 2).
                Enabled::Stuck(why) => panic!("task {id} is stuck: {why}"),
                _ => {}
            }
        }
        if ways.is_empty() {
            return None;
        }
        let (id, rule) = ways.swap_remove(rng.below(ways.len()));
        let input = match (&rule, machine.enabled(&s, &id)) {
            (None, Enabled::Input(c)) => given.get_mut(&c)?.pop_front(),
            _ => None,
        };
        let next = numbers.values().max()? + 1;
        let fired = match rule {
            Some(rule) => machine.step_with(&mut s, &id, rule),
            None => machine.step(&mut s, &id, input),
        };
        let fired = fired.ok()?;
        // A search is one matter of its task: how many steps it takes the checker finds out by itself.
        if !matches!(fired.rule, Rule::Search | Rule::AllAns) {
            let value = input.map(|v| format!(",{}", term(v))).unwrap_or_default();
            steps.push(format!(r#"[{},"{}"{value}]"#, numbers[&id], fired.rule));
        }
        trace.extend(label(&fired.label));
        for (k, id) in s
            .tasks
            .keys()
            .filter(|id| !numbers.contains_key(*id))
            .cloned()
            .collect::<Vec<_>>()
            .into_iter()
            .enumerate()
        {
            numbers.insert(id, next + k);
        }
        numbers.retain(|id, _| s.tasks.contains_key(id));
    }
}

/// The line of a program, if it is accepted and has runs that end: one for each trace that `tries` of them show, at most eight.
fn line(text: &str, syntax: Syntax, id: &str, (tries, most): (u64, usize), seed: u64) -> Option<String> {
    let (form, why) = judged(text, syntax)?;
    if why.is_some() || form.len() > 60_000 {
        return None;
    }
    let p = accepted(read::program(&form).ok()?).ok()?;
    let given = inputs(&p, text);
    let machine = Machine::new(&p).ok()?.with_sub_steps(20);
    let (mut seen, mut runs) = (BTreeSet::new(), vec![]);
    for n in 0..tries {
        if runs.len() >= 8 {
            break;
        }
        match run(&machine, &given, most, &mut Rng::new(seed.wrapping_mul(1_000).wrapping_add(n))) {
            Some((shown, whole)) if seen.insert(shown.clone()) => runs.push(whole),
            // A program whose first runs do not end is left alone.
            None if n >= 1 && runs.is_empty() => break,
            _ => {}
        }
    }
    if runs.is_empty() {
        return None;
    }
    Some(format!(r#"{{"id":{},"program":{},"runs":[{}]}}"#, q(id), form.replace('\n', ""), runs.join(",")))
}

/// The lines of the numbers below `count`, in their order, made by eight threads: each program stands for itself.
pub fn together(count: usize, line: impl Fn(usize) -> Option<String> + Sync) {
    let next = AtomicUsize::new(0);
    let lines = Mutex::new(BTreeMap::new());
    let work = || {
        loop {
            let n = next.fetch_add(1, Ordering::Relaxed);
            if n >= count {
                return;
            }
            if let Some(l) = line(n) {
                lines.lock().unwrap().insert(n, l);
            }
        }
    };
    std::thread::scope(|scope| {
        for _ in 0..8 {
            // The reference machine recurses over goals, and a search without an end makes them long (`streamlog_psi::MAX_TASK_NESTING`).
            std::thread::Builder::new().stack_size(1 << 30).spawn_scoped(scope, work).unwrap();
        }
    });
    for l in lines.into_inner().unwrap().values() {
        println!("{l}");
    }
}

/// `schedules <conformance> <skills> <count> <seed>`
pub fn set(cases: &Path, skills: &Path, count: u64, seed: u64) {
    let mut sources = conformance(cases);
    sources.extend(fenced(skills));
    let syntax = |s: &Source| if s.kl1 { Syntax::Kl1 } else { Syntax::Formal };
    let corpus: Vec<_> = sources.iter().filter(|s| !s.includes_files() && !s.is_rejection()).collect();
    let given = OWN.len() + corpus.len();
    together(given + count as usize, |i| {
        if let Some((name, text)) = OWN.get(i) {
            let made = line(text, Syntax::Kl1, name, (200, 3_000), seed);
            return Some(made.unwrap_or_else(|| panic!("no run of a program of our own: {name}")));
        }
        if let Some(s) = corpus.get(i - OWN.len()) {
            return line(&s.text, syntax(s), &s.name, (40, 3_000), seed);
        }
        let n = seed.wrapping_add((i - given) as u64);
        let mut rng = Rng::new(n);
        let (text, syntax) = match n % 6 {
            0 => {
                let e = eligible(&mut rng);
                (e.program(&e.queries[0], "all"), Syntax::Formal)
            }
            1 => {
                let e = eligible_v012(&mut rng);
                (e.program(&e.queries[0], "all"), Syntax::Formal)
            }
            2 => (concurrent_program(&mut rng, 4), Syntax::Formal),
            3 | 4 => (concurrent_v013(&mut rng, 4), Syntax::Formal),
            _ => {
                let mut rng = EditRng::new(n);
                let at = rng.below(given + OWN.len());
                // Ours twice as often as others, since they have the rare rules.
                match corpus.get(at) {
                    Some(s) => (edit(&s.text, &mut rng).0, syntax(s)),
                    None => (edit(OWN[(at - corpus.len()) % OWN.len()].1, &mut rng).0, Syntax::Kl1),
                }
            }
        };
        line(&text, syntax, &format!("random {n}"), (12, 600), n)
    });
}
