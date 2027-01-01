//! Runs of the reference machine and of the parallel runtime, one program on a line with its runs: to be held against the rules by the checker of traces that is proven in Lean
//! (`proofs/Run/Traces.lean`).
//!
//! A run is written as its steps, each with the number of the task and the name of the rule, with what it showed, and with its end. The numbers are those that
//! the checker gives to the tasks: 0 for the first, and each new one the next above all that are there.

use super::runs::accepted;
use super::{list, lowered, q, read, term};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use streamlog_core::*;
use streamlog_gen::edits::{EditRng, edit};
use streamlog_gen::sources::{Source, conformance, fenced};
use streamlog_gen::{Rng, concurrent_program, concurrent_v013, eligible, eligible_v012};
use streamlog_pim::code::Code;
use streamlog_pim::{Config, Event, Machine as Pim, Stop};
use streamlog_psi::replay::{HEADER, Step};
use streamlog_psi::{Enabled, Exploration, Machine, Rule, every_run};
use streamlog_syntax::{Syntax, parse_value, split_input};

/// So many steps may a run have, those within searches apart; with them as many as its program is given. A search within a search that never ends costs more with
/// every step, so random programs are given few.
const STEPS: usize = 1_000;

type Inputs = Vec<(Symbol, Term)>;

/// Programs with relations so large that the reference machine, which computes them as the definition says, takes minutes: they are left out.
const LARGE: [&str; 2] = ["contract/C14.sl", "references/choosing-a-form.md"];

/// Programs for the rules that the suite and the generators hardly reach, in the KL1-flavoured syntax.
const OWN: [(&str, &str); 17] = [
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
        "a send to an end that nobody can reach",
        ":- ext out : ch(int).\nmain :- new C : ch(int, 1), new F : fut(rcv(int)), F! := C⁻, C⁺ ! 1, out ! 1.",
    ),
    (
        "two senders, and an end that nobody can reach any more",
        ":- ext out : ch(int).\n:- proc prod(+snd(int), +int).\nprod(C, N) :- C ! N, out ! N.\n\
         main :- new C : ch(int, 1), new F : fut(rcv(int)), spawn prod(C⁺, 1), spawn prod(C⁺, 2), F! := C⁻, out ! 0.",
    ),
    // Of the next two one lost a trace in `ref explore` from 0.4.0 to 1.0.0-beta.25, whichever state was seen first.
    (
        "a race decides whether an end is held where nobody can reach it, or gone",
        ":- ext out : ch(int).\n:- proc put(+ch(int), +int).\nput(D, N) :- D ! N.\n\
         :- proc go(+int, +rcv(int), +rcv(int), prom(rcv(int))).\ngo(X, C, E, P) :- if X = 1 then P := C else P := E.\n\
         main :- new C : ch(int, 1), new E : ch(int, 1), new F : fut(rcv(int)), new D : ch(int, 2), spawn put(D, 1), spawn put(D, 2), \
         D ? X, D ? Y, go(X, C⁻, E⁻, F!), C⁺ ! 1, out ! 1.",
    ),
    (
        "the same race, the other way round",
        ":- ext out : ch(int).\n:- proc put(+ch(int), +int).\nput(D, N) :- D ! N.\n\
         :- proc go(+int, +rcv(int), +rcv(int), prom(rcv(int))).\ngo(X, C, E, P) :- if X = 2 then P := C else P := E.\n\
         main :- new C : ch(int, 1), new E : ch(int, 1), new F : fut(rcv(int)), new D : ch(int, 2), spawn put(D, 1), spawn put(D, 2), \
         D ? X, D ? Y, go(X, C⁻, E⁻, F!), C⁺ ! 1, out ! 1.",
    ),
    (
        "a race decides whether a stream ends or breaks off",
        ":- ext out : ch(int).\n:- proc put(+ch(int), +int).\nput(D, N) :- D ! N.\n:- proc prod(+snd(int), +int).\nprod(C, N) :- if N = 1 then out ! 9 else 1 = 2, C ! 5.\n\
         main :- new C : ch(int, 1), new D : ch(int, 2), spawn put(D, 1), spawn put(D, 2), D ? X, D ? Y, spawn prod(C⁺, X), C⁻ ? Z, out ! Z.",
    ),
    (
        "a group fails for two reasons, and what its members sent is read",
        ":- ext out : ch(int).\n:- ext end : ch(std::outcome).\n:- proc g(+snd(int), +rcv(int)).\ng(C, D) :- spawn bad(C), D ? X, out ! X.\n\
         :- proc bad(+snd(int)).\nbad(C) :- C ! 5, 1 = 2.\n\
         :- proc tell(+fut(std::outcome)).\ntell(W) :- wait(W, E), end ! E.\n\
         main :- new W : fut(std::outcome), new C : ch(int, 1), new D : ch(int, 1), group W! g(C⁺, D⁻), spawn tell(W), on C⁻ ? Y then out ! Y else out ! 0.",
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

/// Which step comes next: one of those that the rules allow, by chance, or the next of an execution that is known.
enum Order<'a> {
    Chance(&'a mut Rng),
    Told(std::vec::IntoIter<Step>),
}

type Given<'a> = BTreeMap<&'a Symbol, VecDeque<&'a Term>>;

fn by_channel(given: &Inputs) -> Given<'_> {
    given.iter().fold(BTreeMap::new(), |mut all, (c, v)| {
        all.entry(c).or_insert_with(VecDeque::new).push_back(v);
        all
    })
}

/// A run as it is written.
fn written(machine: &str, steps: &[String], trace: &[String], outcome: Outcome) -> String {
    let end = if matches!(outcome, Outcome::Completed) { "ok" } else { "dead" };
    format!(
        r#"{{"machine":"{machine}","steps":[{}],"trace":[{}],"end":"{end}"}}"#,
        steps.join(","),
        trace.join(",")
    )
}

/// Takes one step after the other until the end: the steps, what they showed, and the end. Nothing if it has not come within the bounds.
fn walked(
    machine: &Machine,
    given: &Inputs,
    most: usize,
    left: &mut usize,
    mut order: Order,
) -> Option<(Vec<String>, Vec<String>, Outcome)> {
    let mut s = machine.initial();
    let mut given = by_channel(given);
    let mut numbers: BTreeMap<TaskId, usize> = [(TaskId::root(), 0)].into();
    let (mut steps, mut trace, mut total) = (vec![], vec![], 0);
    loop {
        if let Some(outcome) = machine.halt(&s) {
            return Some((steps, trace, outcome));
        }
        total += 1;
        *left = left.saturating_sub(1);
        if matches!(order, Order::Chance(_)) && steps.len() > STEPS || total > most {
            return None;
        }
        let (id, rule, input) = match &mut order {
            Order::Told(steps) => {
                let (id, rule, input) = steps.next()?;
                (id, if input.is_some() { None } else { Some(rule) }, input)
            }
            Order::Chance(rng) => {
                let mut ways = vec![];
                for (id, e) in machine.enabled_all(&s) {
                    match e {
                        Enabled::Step(_) => ways
                            .extend(machine.alternatives(&s, &id).into_iter().map(|r| (id.clone(), Ok(r)))),
                        Enabled::Input(c) if given.get(&c).is_some_and(|v| !v.is_empty()) => {
                            ways.push((id, Err(c)))
                        }
                        // No task of a well-typed state is ever stuck (Theorem 2).
                        Enabled::Stuck(why) => panic!("task {id} is stuck: {why}"),
                        _ => {}
                    }
                }
                if ways.is_empty() {
                    return None;
                }
                match ways.swap_remove(rng.below(ways.len())) {
                    (id, Ok(rule)) => (id, Some(rule), None),
                    (id, Err(c)) => (id, None, given.get_mut(&c)?.pop_front().cloned()),
                }
            }
        };
        let next = numbers.values().max()? + 1;
        let fired = match rule {
            Some(rule) => machine.step_with(&mut s, &id, rule),
            None => machine.step(&mut s, &id, input.as_ref()),
        };
        let fired = fired.ok()?;
        // A search is one matter of its task: how many steps it takes the checker finds out by itself.
        if !matches!(fired.rule, Rule::Search | Rule::AllAns) {
            let value = input.map(|v| format!(",{}", term(&v))).unwrap_or_default();
            steps.push(format!(r#"[{},"{}"{value}]"#, numbers[&id], fired.rule));
        }
        trace.extend(label(&fired.label));
        let new: Vec<_> = s.tasks.keys().filter(|id| !numbers.contains_key(*id)).cloned().collect();
        numbers.extend(new.into_iter().enumerate().map(|(k, id)| (id, next + k)));
        numbers.retain(|id, _| s.tasks.contains_key(id));
    }
}

/// A run of the parallel runtime with its record, as `streamlog run --record` writes it: what it showed, and its end. The environment gives a value whenever the
/// run waits for one.
fn recorded(id: &str, code: &Arc<Code>, given: &Inputs, n: u64) -> Option<(Vec<Label>, Outcome, String)> {
    let config = Config {
        workers: 1 + (n % 4) as usize,
        quantum: [1, 5, 256][(n / 4 % 3) as usize],
        jitter: Some(n),
        budget: Some(100_000),
        recording: true,
        trace: true,
        ..Config::default()
    };
    let machine = Pim::start(code.clone(), config);
    let mut given = by_channel(given);
    let outcome = loop {
        // A run that shows nothing and does not say that it waits is a fault of the runtime, or a search that its budget should have ended.
        let Some(event) = machine.next_event(Duration::from_secs(10)) else {
            panic!(
                "{id}: nothing from the parallel runtime for 10 s, with {:?} (n = {n})\n{}\n{}",
                machine.census(),
                machine.interrupt(),
                machine.record()
            );
        };
        match event {
            Event::Label(_) => {}
            Event::Halt(outcome) => break outcome,
            Event::Quiescent => {
                let (c, v) = machine
                    .receiving()
                    .into_iter()
                    .find_map(|c| Some((c.clone(), given.get_mut(&c)?.pop_front()?)))?;
                machine.offer(&c, v).ok()?;
            }
            Event::Stopped(Stop::Fault(why)) => panic!("a fault of the parallel runtime: {why}"),
            Event::Paused | Event::Stopped(_) => return None,
        }
    };
    let trace = machine.trace();
    let errors = u8::from(trace.iter().any(|l| matches!(l, Label::Err(_))));
    let status = if outcome == Outcome::Completed { errors } else { 2 + errors };
    Some((trace, outcome, format!("{HEADER}\n{}status {status}\n", machine.record())))
}

/// How many runs are tried on each machine, and how many steps a run may take.
#[derive(Clone, Copy)]
struct Effort {
    reference: u64,
    parallel: u64,
    steps: usize,
}

/// The line of a program, if it is accepted and has runs that end: of the reference machine one for each trace, and those of the parallel runtime that differ in a
/// step; at most eight of each.
fn line(text: &str, syntax: Syntax, id: &str, effort: Effort, seed: u64) -> Option<String> {
    line_of(streamlog_syntax::load(text, syntax).ok()?, text, id, effort, seed)
}

/// As [`line`], for a program that is loaded; the inputs are those that its `text` names.
fn line_of(p: Program, text: &str, id: &str, effort: Effort, seed: u64) -> Option<String> {
    let form = lowered(p)?;
    if form.len() > 60_000 {
        return None;
    }
    let p = accepted(read::program(&form).ok()?).ok()?;
    let given = inputs(&p, text);
    let mut left = 6 * effort.steps;
    // A search within a search goes on a few steps at a time, so that the limit on the steps bounds it, too.
    let machine = Machine::new(&p).ok()?.with_sub_steps(4);
    let (mut seen, mut runs) = (BTreeSet::new(), vec![]);
    for n in 0..effort.reference {
        if runs.len() >= 8 || left == 0 {
            break;
        }
        let mut rng = Rng::new(seed.wrapping_mul(1_000).wrapping_add(n));
        match walked(&machine, &given, effort.steps, &mut left, Order::Chance(&mut rng)) {
            Some((steps, trace, outcome)) => {
                if seen.insert(written("", &[], &trace, outcome)) {
                    runs.push(written("reference", &steps, &trace, outcome));
                }
            }
            // A program whose first runs do not end is left alone.
            None if n >= 1 && runs.is_empty() => break,
            None => {}
        }
    }
    if runs.is_empty() {
        return None;
    }
    let code = streamlog_pim::load(&p).unwrap_or_else(|why| panic!("{id} is accepted and not loaded: {why}"));
    let input = |v: &str| parse_value(&p, v).map_err(|d| d.to_string());
    let most = runs.len() + 8;
    for n in 0..effort.parallel {
        if runs.len() >= most || left == 0 {
            break;
        }
        let Some((trace, outcome, record)) = recorded(id, &code, &given, seed.wrapping_add(n)) else {
            continue;
        };
        let told = match streamlog_psi::replay::steps(&p, &record, effort.steps, &input) {
            Ok(told) => told,
            Err(why) if why.contains("took more than") => continue,
            Err(why) => panic!(
                "{id}: a run of the parallel runtime is none of the reference machine: {why}\n{record}"
            ),
        };
        // The steps are those of the record; what was shown, and the end, are told by the runtime itself.
        left = left.saturating_sub(told.len());
        let Some((steps, ..)) = walked(&machine, &given, usize::MAX, &mut 0, Order::Told(told.into_iter()))
        else {
            continue;
        };
        let trace: Vec<String> = trace.iter().filter_map(label).collect();
        let run = written("parallel", &steps, &trace, outcome);
        if seen.insert(run.clone()) {
            runs.push(run);
        }
    }
    Some(whole(id, &form, &runs))
}

fn whole(id: &str, form: &str, runs: &[String]) -> String {
    format!(r#"{{"id":{},"program":{},"runs":[{}]}}"#, q(id), form.replace('\n', ""), runs.join(","))
}

/// The line of one run of a program in a file, from the record that `streamlog run --record` wrote.
pub fn own(file: &Path, record: &Path) -> Result<String, String> {
    let (p, _) = streamlog_syntax::load_file(file).map_err(|d| d[0].to_string())?;
    let form = lowered(p).ok_or("the checker refuses the program")?;
    let p = accepted(read::program(&form)?)?;
    let record = std::fs::read_to_string(record).map_err(|e| e.to_string())?;
    let input = |v: &str| parse_value(&p, v).map_err(|d| d.to_string());
    let steps = streamlog_psi::replay::steps(&p, &record, 1_000_000, &input)?;
    let machine = Machine::new(&p)?;
    // The replay has held what the steps show against the record.
    let (steps, trace, outcome) =
        walked(&machine, &vec![], usize::MAX, &mut 0, Order::Told(steps.into_iter()))
            .ok_or("the run has not come to its end")?;
    Ok(whole(&file.to_string_lossy(), &form, &[written("parallel", &steps, &trace, outcome)]))
}

/// The lines of the numbers below `count`, in their order, made by eight threads: each program stands for itself. A program that takes longer than ten seconds is
/// named while it runs, since the reference machine is slow with long goals.
pub fn together(count: usize, line: impl Fn(usize) -> Option<String> + Sync) {
    let next = AtomicUsize::new(0);
    let lines = Mutex::new(BTreeMap::new());
    let running = Mutex::new(BTreeMap::new());
    let work = || {
        loop {
            let n = next.fetch_add(1, Ordering::Relaxed);
            if n >= count {
                return;
            }
            running.lock().unwrap().insert(n, Instant::now());
            if let Some(l) = line(n) {
                lines.lock().unwrap().insert(n, l);
            }
            running.lock().unwrap().remove(&n);
        }
    };
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..8)
            // The reference machine recurses over goals, and a search without an end makes them long (`streamlog_psi::MAX_TASK_NESTING`).
            .map(|_| std::thread::Builder::new().stack_size(1 << 30).spawn_scoped(scope, work).unwrap())
            .collect();
        let mut named = BTreeSet::new();
        while workers.iter().any(|w| !w.is_finished()) {
            std::thread::sleep(Duration::from_millis(50));
            for (n, from) in running.lock().unwrap().iter() {
                if from.elapsed().as_secs() >= 10 && named.insert(*n) {
                    eprintln!("note: program {n} of {count} has been running for 10 s");
                }
            }
        }
    });
    for l in lines.into_inner().unwrap().values() {
        println!("{l}");
    }
}

/// The random program number `n`.
fn random(n: u64, corpus: &[&Source]) -> (String, Syntax) {
    let mut rng = Rng::new(n);
    match n % 6 {
        k @ (0 | 1) => {
            let e = if k == 0 { eligible(&mut rng) } else { eligible_v012(&mut rng) };
            let form = ["tabled all", "@gpu all", "all"][(n / 6 % 3) as usize];
            (e.program(&e.queries[rng.below(e.queries.len())], form), Syntax::Formal)
        }
        2 => (concurrent_program(&mut rng, 4), Syntax::Formal),
        3 | 4 => (concurrent_v013(&mut rng, 4), Syntax::Formal),
        _ => {
            let mut rng = EditRng::new(n);
            let at = rng.below(corpus.len() + 2 * OWN.len());
            // Ours twice as often as others, since they have the rare rules.
            match corpus.get(at) {
                Some(s) => (edit(&s.text, &mut rng).0, syntax_of(s)),
                None => (edit(OWN[(at - corpus.len()) % OWN.len()].1, &mut rng).0, Syntax::Kl1),
            }
        }
    }
}

fn syntax_of(s: &Source) -> Syntax {
    if s.kl1 { Syntax::Kl1 } else { Syntax::Formal }
}

/// The programs of the suite and of the skills that are accepted and stand in one file.
fn sources(cases: &Path, skills: &Path) -> Vec<Source> {
    let mut sources = conformance(cases);
    // The programs for single sentences of the specification, in `coverage/programs`.
    sources.extend(conformance(&cases.join("coverage")));
    sources.extend(fenced(skills));
    sources.retain(|s| !s.includes_files() && !s.is_rejection());
    let all = sources.len();
    sources.retain(|s| !LARGE.iter().any(|l| s.name.contains(l)));
    eprintln!("note: {} programs with large relations are left out", all - sources.len());
    sources
}

/// The line of a program with every trace that it may show, if all its runs halt without an input, within the bounds.
fn all_traces(p: Program, id: &str, max_states: usize) -> Option<String> {
    let form = lowered(p)?;
    if form.len() > 60_000 {
        return None;
    }
    let p = accepted(read::program(&form).ok()?).ok()?;
    let machine = Machine::new(&p).ok()?.with_sub_steps(4);
    let options = Exploration {
        max_states,
        max_transitions: 8 * max_states,
        keep: 200,
        validating: false,
        // A search may grow for ever within few states. The bound of time never changes what is found, it only leaves a program out.
        deadline: Some(Instant::now() + Duration::from_secs(if max_states > 2_000 { 15 } else { 1 })),
        ..Exploration::default()
    };
    let runs = every_run(&machine, machine.initial(), &[], &options).ok()?;
    if runs.incomplete.is_some() || runs.more || runs.endless.is_some() {
        return None;
    }
    let traces: Option<Vec<String>> = runs
        .traces
        .iter()
        .map(|t| {
            let (Label::Halt(outcome), shown) = t.split_last()? else { return None };
            let end = if matches!(outcome, Outcome::Completed) { "ok" } else { "dead" };
            let shown: Vec<String> = shown.iter().filter_map(label).collect();
            Some(format!(r#"{{"trace":[{}],"end":"{end}"}}"#, shown.join(",")))
        })
        .collect();
    let (id, form, states) = (q(id), form.replace('\n', ""), runs.coverage.states);
    Some(format!(r#"{{"id":{id},"program":{form},"states":{states},"traces":[{}]}}"#, traces?.join(",")))
}

/// `explored <conformance> <skills> <count> <seed>`: programs with every trace that they may show.
pub fn explored(cases: &Path, skills: &Path, count: u64, seed: u64) {
    let sources = sources(cases, skills);
    let corpus: Vec<&Source> = sources.iter().collect();
    together(OWN.len() + corpus.len() + count as usize, |i| {
        if let Some((name, text)) = OWN.get(i) {
            return all_traces(streamlog_syntax::load(text, Syntax::Kl1).ok()?, name, 6_000);
        }
        if let Some(s) = corpus.get(i - OWN.len()) {
            return all_traces(streamlog_syntax::load(&s.text, syntax_of(s)).ok()?, &s.name, 6_000);
        }
        let n = seed.wrapping_add((i - OWN.len() - corpus.len()) as u64);
        let (text, syntax) = random(n, &corpus);
        all_traces(streamlog_syntax::load(&text, syntax).ok()?, &format!("random {n}"), 1_500)
    });
}

/// `schedules <conformance> <skills> <count> <seed>`
pub fn set(cases: &Path, skills: &Path, count: u64, seed: u64) {
    let sources = sources(cases, skills);
    let corpus: Vec<&Source> = sources.iter().collect();
    // The programs of `examples/`, beside the suite.
    let mut files: Vec<_> = std::fs::read_dir(cases.join("../examples"))
        .into_iter()
        .flatten()
        .map(|f| f.unwrap().path())
        .collect();
    files.retain(|f| f.extension().is_some_and(|e| e == "kl1" || e == "sl"));
    files.sort();
    let given = OWN.len() + corpus.len();
    together(given + count as usize + files.len(), |i| {
        if let Some(f) = (i >= given + count as usize).then(|| &files[i - given - count as usize]) {
            let (p, _) = streamlog_syntax::load_file(f).unwrap_or_else(|d| panic!("{}: {d:?}", f.display()));
            let text = std::fs::read_to_string(f).unwrap();
            let name = format!("examples/{}", f.file_name().unwrap().to_string_lossy());
            return line_of(p, &text, &name, Effort { reference: 2, parallel: 4, steps: 2_000 }, seed);
        }
        if let Some((name, text)) = OWN.get(i) {
            let made =
                line(text, Syntax::Kl1, name, Effort { reference: 200, parallel: 24, steps: 3_000 }, seed);
            return Some(made.unwrap_or_else(|| panic!("no run of a program of our own: {name}")));
        }
        if let Some(s) = corpus.get(i - OWN.len()) {
            return line(
                &s.text,
                syntax_of(s),
                &s.name,
                Effort { reference: 40, parallel: 8, steps: 3_000 },
                seed,
            );
        }
        let n = seed.wrapping_add((i - given) as u64);
        let (text, syntax) = random(n, &corpus);
        line(&text, syntax, &format!("random {n}"), Effort { reference: 12, parallel: 4, steps: 600 }, n)
    });
}
