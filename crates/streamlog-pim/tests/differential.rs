//! Differential runs against the reference machine, on generated well-typed programs.
//!
//! A concurrent program has many executions and one run of the runtime shows one of them.
//! What is checked is the per-run criterion: the labels the runtime produced, and the way
//! the run ended, must be an execution of the model, which the reference machine decides
//! by search ([`streamlog_psi::admits`]). A single-task program has one visible trace, and
//! there the two machines must agree outright.
//!
//! The number of generated programs per test is `STREAMLOG_PROPERTY_RUNS` (default 150).

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use std::time::Duration;
use streamlog_check::elaborate;
use streamlog_core::{Label, Outcome, Program, Symbol, Term};
use streamlog_gen::{Rng, concurrent_program, concurrent_twin, concurrent_v013, eligible, eligible_v012};
use streamlog_harness::run_default;
use streamlog_pim::code::Code;
use streamlog_pim::{Config, ControlledRun, Event, Machine as Pim};
use streamlog_psi::{End, Ending, Fired, Machine as Psi, Schedule, Silent, State, admits, run, show_trace};
use streamlog_syntax::load_formal;

const WATCHDOG: Duration = Duration::from_secs(30);

fn runs() -> u64 {
    std::env::var("STREAMLOG_PROPERTY_RUNS").ok().and_then(|s| s.parse().ok()).unwrap_or(150)
}

/// The seeds of the generated programs: `STREAMLOG_PROPERTY_RUNS` of them, from
/// `STREAMLOG_PROPERTY_FIRST` (default 0), by which a long run is split into parts that run at
/// the same time.
fn seeds() -> std::ops::Range<u64> {
    let first = std::env::var("STREAMLOG_PROPERTY_FIRST").ok().and_then(|s| s.parse().ok()).unwrap_or(0);
    first..first + runs()
}

/// Whether the seeds are those of a whole run: a part of one need not reach every kind of
/// program, so only a whole run asserts that its programs are varied enough.
fn whole_run() -> bool {
    std::env::var("STREAMLOG_PROPERTY_FIRST").is_err()
}

fn load(src: &str, what: &str) -> (Program, Arc<Code>) {
    let mut prog = load_formal(src)
        .unwrap_or_else(|d| panic!("{what}: the generated program does not parse: {d:?}\n{src}"));
    elaborate(&mut prog).unwrap_or_else(|e| {
        let errors: Vec<String> = e.iter().map(ToString::to_string).collect();
        panic!("{what}: the generated program is rejected: {}\n{src}", errors.join("; "))
    });
    let code = streamlog_pim::load(&prog).unwrap_or_else(|e| panic!("{what}: {e}\n{src}"));
    (prog, code)
}

/// One run on the runtime. The environment answers the first `inputs` quiescent states
/// with an integer on the first channel that has a receiver, then stays silent.
fn pim_run(code: &Arc<Code>, config: Config, inputs: usize, what: &str) -> (Vec<Label>, Ending) {
    pim_run_counted(code, config, inputs, what).0
}

/// As [`pim_run`], with the parts of `all` searches that idle workers took over.
fn pim_run_counted(
    code: &Arc<Code>,
    config: Config,
    inputs: usize,
    what: &str,
) -> ((Vec<Label>, Ending), u64) {
    let machine = Pim::start(code.clone(), config);
    let ended = pim_events(&machine, inputs, what);
    (ended, machine.splits())
}

/// As [`pim_run`], recorded (`Config::recording`), and the record replayed on the reference
/// machine, which must follow it (W4, C40): a check of the run that never stays open.
fn pim_run_replayed(
    prog: &Program,
    code: &Arc<Code>,
    config: Config,
    inputs: usize,
    what: &str,
) -> (Vec<Label>, Ending) {
    let machine = Pim::start(code.clone(), Config { recording: true, ..config });
    let (trace, ending) = pim_events(&machine, inputs, what);
    let errors = trace.iter().any(|l| matches!(l, Label::Err(_)));
    let status = match ending {
        Ending::Halted(Outcome::Completed) => u8::from(errors),
        Ending::Halted(Outcome::Deadlocked) => 2 + u8::from(errors),
        _ => 4,
    };
    let record = format!("{}\n{}status {status}\n", streamlog_psi::replay::HEADER, machine.record());
    let input = |v: &str| v.parse::<i64>().map(Term::int).map_err(|e| e.to_string());
    if let Err(why) = streamlog_psi::replay::replay(prog, &record, 2_000_000, false, &input) {
        panic!("{what}: the record of the run does not replay: {why}\n{record}");
    }
    (trace, ending)
}

fn pim_events(machine: &Pim, inputs: usize, what: &str) -> (Vec<Label>, Ending) {
    let (mut left, mut value) = (inputs, 40);
    loop {
        match machine.next_event(WATCHDOG) {
            Some(Event::Label(_)) => {}
            Some(Event::Halt(outcome)) => return (machine.trace(), Ending::Halted(outcome)),
            Some(Event::Quiescent) => {
                if left == 0 {
                    return (machine.trace(), Ending::Waiting);
                }
                left -= 1;
                value += 1;
                let receiving = machine.receiving();
                let c = receiving.first().unwrap_or_else(|| panic!("{what}: quiescent without a receiver"));
                machine.offer(c, &Term::int(value)).unwrap_or_else(|e| panic!("{what}: {e}"));
            }
            Some(Event::Stopped(why)) => panic!("{what}: the run was stopped: {why:?}"),
            Some(Event::Paused) => panic!("{what}: a run without a budget paused"),
            None => {
                panic!("{what}: no event within {WATCHDOG:?}; {:?}; {:?}", machine.census(), machine.trace())
            }
        }
    }
}

/// One recorded run that is ended after `budget` transitions if it has not ended before, as
/// a signal ends one: its record, and whether it was cut off.
fn pim_cut(code: &Arc<Code>, config: Config, inputs: usize, budget: u64, what: &str) -> (String, bool) {
    let config = Config { recording: true, budget: Some(budget), ..config };
    let machine = Pim::start(code.clone(), config);
    let (mut left, mut value) = (inputs, 40);
    let status = loop {
        match machine.next_event(WATCHDOG) {
            Some(Event::Label(_)) => {}
            Some(Event::Halt(outcome)) => {
                let errors = u8::from(machine.trace().iter().any(|l| matches!(l, Label::Err(_))));
                break if outcome == Outcome::Completed { errors } else { 2 + errors };
            }
            Some(Event::Quiescent) if left == 0 => break 4,
            Some(Event::Quiescent) => {
                left -= 1;
                value += 1;
                let receiving = machine.receiving();
                machine.offer(&receiving[0], &Term::int(value)).unwrap_or_else(|e| panic!("{what}: {e}"));
            }
            Some(Event::Paused) => {
                machine.interrupt();
                return (
                    format!("{}\n{}cut\nstatus 4\n", streamlog_psi::replay::HEADER, machine.record()),
                    true,
                );
            }
            Some(Event::Stopped(why)) => panic!("{what}: the run was stopped: {why:?}"),
            None => panic!("{what}: no event within {WATCHDOG:?}; {:?}", machine.census()),
        }
    };
    (format!("{}\n{}status {status}\n", streamlog_psi::replay::HEADER, machine.record()), false)
}

/// A run that is ended while its tasks can move (specification §5, X4; since 0.3.40) has done
/// the beginning of an execution: its record, marked `cut`, replays on the reference machine
/// as far as it goes, wherever the run was cut. On generated programs, those of v0.13 too, and
/// on the soak of the examples, whose rounds close and abandon channels, send capabilities in
/// messages and catch a failure in a group.
#[test]
fn a_run_cut_off_anywhere_replays_as_far_as_it_went() {
    let input = |v: &str| v.parse::<i64>().map(Term::int).map_err(|e| e.to_string());
    let (mut cut_off, mut ended, mut rejected) = (0, 0, 0);
    let mut check =
        |prog: &Program, code: &Arc<Code>, config: Config, inputs: usize, budget: u64, what: &str| {
            let what = format!("{what}, {} workers, cut after {budget} transitions", config.workers);
            let (record, cut) = pim_cut(code, config, inputs, budget, &what);
            if let Err(why) = streamlog_psi::replay::replay(prog, &record, 200_000, false, &input) {
                panic!("{what}: the record does not replay: {why}\n{record}");
            }
            cut_off += usize::from(cut);
            ended += usize::from(!cut);
            // A cut record is held to every entry it has: with its last event altered it is no
            // beginning of an execution.
            if cut {
                if let Some(at) = record.rfind("\nevent ") {
                    let end = at + 1 + record[at + 1..].find('\n').unwrap();
                    let altered = format!("{}!{}", &record[..end], &record[end..]);
                    let replayed = streamlog_psi::replay::replay(prog, &altered, 20_000, false, &input);
                    assert!(replayed.is_err(), "{what}: an altered record is accepted\n{altered}");
                    rejected += 1;
                }
            }
        };
    for (kind, program) in [("v0.12", program as fn(u64) -> String), ("v0.13", program_v013)] {
        for seed in seeds() {
            let what = format!("{kind}, seed {seed}");
            let (prog, code) = load(&program(seed), &what);
            let rng = &mut Rng::new(70_000 + seed);
            for config in configs(seed).into_iter().take(3) {
                check(&prog, &code, config, (seed % 3) as usize, 1 + rng.below(60) as u64, &what);
            }
        }
    }
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/soak.kl1");
    let (mut prog, _) = streamlog_syntax::load_file(&path).unwrap_or_else(|d| panic!("{d:?}"));
    elaborate(&mut prog).unwrap_or_else(|e| panic!("{e:?}"));
    let code = streamlog_pim::load(&prog).unwrap();
    for seed in 0..runs() / 10 {
        let rng = &mut Rng::new(80_000 + seed);
        for config in configs(seed).into_iter().take(3) {
            check(&prog, &code, config, 1, 1 + rng.below(1500) as u64, &format!("the soak, seed {seed}"));
        }
    }
    println!("{cut_off} runs cut off and {ended} ended before; {rejected} altered records rejected");
    let varied = cut_off > 100 && ended > 0 && rejected > 50;
    assert!(varied || !whole_run(), "the runs are not varied enough");
}

fn show(trace: &[Label], ending: Ending) -> String {
    let mut out: Vec<String> = trace.iter().map(ToString::to_string).collect();
    match ending {
        Ending::Halted(outcome) => out.push(Label::Halt(outcome).to_string()),
        Ending::Waiting => out.push("(waiting)".to_string()),
        Ending::Open => {}
    }
    out.join(" ")
}

/// The configurations a generated program is run under.
fn configs(seed: u64) -> Vec<Config> {
    vec![
        Config { collect: Some(1), workers: 1, ..Config::traced() },
        // `Some(0)`: every search gives back the frames it cannot reach before every step.
        Config { collect: Some(0), workers: 2, quantum: 1, ..Config::traced() },
        Config {
            collect: Some(0),
            workers: 4,
            quantum: 1 + (seed % 7) as u32,
            jitter: Some(seed),
            ..Config::traced()
        },
        Config {
            collect: Some(1),
            workers: 16,
            quantum: 3 + (seed % 40) as u32,
            jitter: Some(seed + 1),
            ..Config::traced()
        },
    ]
}

#[test]
fn every_run_of_a_generated_concurrent_program_is_an_execution_of_the_model() {
    every_run_is_an_execution(program, 400_000);
}

/// The same for programs with channel ends, `on`, ends and promises in messages, and groups
/// (specification v0.13): the runtime decides from its books when a channel is closed or
/// abandoned and which members of a group are removed, the reference machine from the state.
#[test]
fn every_run_of_a_generated_v013_program_is_an_execution_of_the_model() {
    every_run_is_an_execution(program_v013, 3_000);
}

fn program_v013(seed: u64) -> String {
    concurrent_v013(&mut Rng::new(seed), 4 + (seed % 14) as usize)
}

/// `limit` bounds the states of the search for an execution with the observed events, which
/// grows fast with the number of tasks; the replay of the record decides every run.
fn every_run_is_an_execution(program: fn(u64) -> String, limit: usize) {
    let (mut conclusive, mut open, mut completed, mut deadlocked, mut waiting, mut with_errors, mut rejected) =
        (0, 0, 0, 0, 0, 0, 0);
    let mut replayed = 0;
    for seed in seeds() {
        let src = program(seed);
        let what = format!("seed {seed}");
        let (prog, code) = load(&src, &what);
        let reference = Psi::new(&prog).unwrap();
        // The search for an execution is done once per distinct observation.
        let mut verdicts: BTreeMap<String, Option<bool>> = BTreeMap::new();
        for config in configs(seed) {
            let (trace, ending) = pim_run_replayed(&prog, &code, config.clone(), (seed % 3) as usize, &what);
            replayed += 1;
            let shown = show(&trace, ending);
            match ending {
                Ending::Halted(Outcome::Completed) => completed += 1,
                Ending::Halted(Outcome::Deadlocked) => deadlocked += 1,
                _ => waiting += 1,
            }
            with_errors += trace.iter().any(|l| matches!(l, Label::Err(_))) as usize;
            let verdict = *verdicts.entry(shown.clone()).or_insert_with(|| {
                admits(&reference, reference.initial(), &trace, ending, limit)
                    .unwrap_or_else(|why| panic!("{what}: {why}\n{src}"))
            });
            match verdict {
                Some(true) => conclusive += 1,
                None => open += 1,
                Some(false) => panic!(
                    "{what} under {config:?}: the runtime produced `{shown}`, which is not an execution of the model\n{src}"
                ),
            }
            // The search has teeth: with a label in front that no task can emit, the same
            // observation is not an execution.
            if seed % 5 == 0 {
                let mut altered = vec![Label::Out(Symbol::new("no-such-channel"), Term::int(0))];
                altered.extend(trace.iter().cloned());
                let verdict = admits(&reference, reference.initial(), &altered, ending, limit)
                    .unwrap_or_else(|why| panic!("{what}: {why}\n{src}"));
                assert_ne!(verdict, Some(true), "{what}: an impossible observation is accepted\n{src}");
                rejected += (verdict == Some(false)) as usize;
            }
        }
    }
    println!(
        "{conclusive} runs are executions of the model, {open} without conclusion; {completed} completed, {deadlocked} deadlocked, {waiting} waiting, {with_errors} with errors; {rejected} altered observations rejected; {replayed} records replayed"
    );
    let varied = completed > 0 && deadlocked > 0 && waiting > 0 && with_errors > 0 && rejected > 0;
    assert!(varied || !whole_run(), "the runs are not varied enough");
    assert!(conclusive > 9 * open, "too many runs without conclusion: {open} of {}", conclusive + open);
}

/// The visible trace of a single-task program on the reference machine, or `None` if it
/// has no outcome within the step budget. A step of a negated call or an aggregate takes at
/// most `SUB_STEPS` sub-steps, so the budget bounds the work of a sub-search that never
/// ends too (the machine's default lets one step take 100,000, and a left-recursive
/// sub-search grows its goal with each). The goals are nested terms, which the machine and
/// its validator walk recursively, so it runs on the deep stack the command line uses.
fn reference_trace(prog: &Program, budget: usize) -> Option<String> {
    streamlog_core::deep(|| {
        let machine = Psi::new(prog).unwrap().with_sub_steps(SUB_STEPS);
        let mut state = machine.initial();
        let mut observe = |_: &State, _: &Fired| Ok(());
        let (trace, end) =
            run(&machine, &mut state, &Schedule::RoundRobin, &mut Silent, budget, &mut observe).unwrap();
        matches!(end, End::Halted(_)).then(|| show_trace(&trace))
    })
}

/// The sub-steps of the reference machine per step of S-NOT or S-AGG in these tests.
const SUB_STEPS: u64 = 8;

/// A generated program as a function of the query operator.
type Case = Box<dyn Fn(&str) -> String>;

#[test]
fn generated_queries_give_the_events_of_the_reference_under_each_operator() {
    let (mut compared, mut dfs_compared, mut failures, mut splits) = (0, 0, 0, 0);
    let (mut first_compared, mut first_splits) = (0, 0);
    // The or-parallel runs, to repeat if none of them was split.
    let mut again: Vec<(Arc<Code>, String, String, String, bool)> = Vec::new();
    for seed in 0..runs() {
        let fragment = eligible(&mut Rng::new(seed));
        let mut cases: Vec<Case> = Vec::new();
        for q in &fragment.queries {
            let (fragment, q) = (fragment.clone(), q.clone());
            cases.push(Box::new(move |op| match op {
                "once" | "if" => fragment.program_first(&q, op),
                _ => fragment.program(&q, op),
            }));
        }
        for pair in fragment.queries.windows(2) {
            let (fragment, first, second) = (fragment.clone(), pair[0].clone(), pair[1].clone());
            if fragment.program_with_bound_destination(&first, &second, "all").is_some() {
                cases.push(Box::new(move |op| {
                    fragment.program_with_bound_destination(&first, &second, op).unwrap()
                }));
            }
        }
        let singles = fragment.queries.len();
        for (i, case) in cases.iter().enumerate() {
            let ops: &[&str] = if i < singles {
                &["tabled all", "@gpu all", "all", "once", "if"]
            } else {
                &["tabled all", "@gpu all", "all"]
            };
            for &op in ops {
                let what = format!("seed {seed}, case {i}, `{op}`");
                let src = case(op);
                let (prog, code) = load(&src, &what);
                // A depth-first search may go on forever; then there is nothing to compare.
                let depth_first = matches!(op, "all" | "once" | "if");
                let budget = if depth_first { 600 } else { 10_000 };
                let Some(expected) = reference_trace(&prog, budget) else {
                    assert!(depth_first, "{what}: the reference has no outcome\n{src}");
                    continue;
                };
                failures += expected.contains("err(fail)") as usize;
                dfs_compared += (op == "all") as usize;
                first_compared += matches!(op, "once" | "if") as usize;

                // Under the machine's own scheduler.
                let config =
                    Config { collect: Some(0), workers: 1 + (seed % 4) as usize, ..Config::traced() };
                let (trace, ending) = pim_run(&code, config, 0, &what);
                assert_eq!(
                    show(&trace, ending),
                    expected,
                    "{what}: the runtime differs from the reference\n{src}"
                );
                // With turns of one step on four workers, a search pauses at every step,
                // and idle workers take over parts of its tree (`orpar`).
                if depth_first {
                    let split = or_parallel(&code, &expected, &what, &src);
                    if op == "all" {
                        splits += split;
                    } else {
                        first_splits += split;
                    }
                    again.push((code.clone(), expected.clone(), what.clone(), src.clone(), op == "all"));
                }

                // Under the controlled harness, with the default script. (Its fragment is the
                // bulk queries: `once` and `if` are outside it.)
                if !matches!(op, "once" | "if") {
                    let mut test_mode = ControlledRun::new(code.clone(), &[])
                        .unwrap_or_else(|e| panic!("{what}: {e}\n{src}"));
                    let controlled =
                        run_default(&mut test_mode, &[]).unwrap_or_else(|e| panic!("{what}: {e}\n{src}"));
                    assert_eq!(controlled.trace(), expected, "{what}: the harness changes the events\n{src}");
                }
                compared += 1;
            }
        }
    }
    println!(
        "{compared} runs compared, {dfs_compared} of them with `all`, {first_compared} with `once` or `if`; {failures} end in err(fail); idle workers took over {splits} parts of `all` searches and {first_splits} of `once` and `if`"
    );
    assert!(
        compared > 0 && dfs_compared > 0 && first_compared > 0 && failures > 0,
        "the generated queries are not varied enough"
    );

    // Whether an idle worker takes over a part before a search ends depends on how the
    // system schedules the workers: on a machine with few cores, among the other tests
    // (GitHub's Windows runners have four), every search of the pass above may end first.
    // Then the or-parallel runs are repeated, each result checked again, until a search of
    // each kind is split or `TRIES` rounds have passed.
    let mut repeated = 0;
    for _ in 0..TRIES {
        if splits > 0 && first_splits > 0 {
            break;
        }
        for (code, expected, what, src, all) in &again {
            let total = if *all { &mut splits } else { &mut first_splits };
            if *total == 0 {
                *total += or_parallel(code, expected, what, src);
                repeated += 1;
            }
        }
    }
    if repeated > 0 {
        println!(
            "{repeated} or-parallel runs repeated; idle workers took over {splits} parts of `all` searches and {first_splits} of `once` and `if`"
        );
    }
    // Where a waiting worker wakes more slowly than these searches end, none of them is
    // split however often they are repeated: on a Windows machine with 64 cores, among the
    // other tests, 1 of `all` and none of `once` and `if` in 36,808 runs (2026-12-13), while
    // queens of eleven there ran 24.7 times as fast on 63 workers as on one. Then a long
    // search of the same kind must be split instead, and give its answer.
    for (all, total) in [(true, &mut splits), (false, &mut first_splits)] {
        if *total == 0 {
            *total = long_search(all);
            println!(
                "no generated `{}` search was split on this machine; a long one was, into {total} parts",
                if all { "all" } else { "once" }
            );
        }
    }
    assert!(
        splits > 0 && first_splits > 0,
        "no `all`, or no `once` or `if` search was split, in {TRIES} more rounds and then in a long search"
    );
}

/// A search over the 4,096 lists of twelve bits, with turns of one step on four workers,
/// until idle workers take over parts of it (twenty runs at most); returns the parts. With
/// `all` it collects the lists and sends how many there are; with `once` it looks for the
/// list of twelve `b`, the last leaf of the traversal, and sends 1.
fn long_search(all: bool) -> u64 {
    let main = if all {
        "main = (∃y:list(bit)) (∃s:set(list(bit))) (∃c:int) (s = all(y : bits(12, y))) . once set::card(s, c) . out⟨c⟩ . 0"
    } else {
        "main = (∃y:list(bit)) once last(y) . out⟨1⟩ . 0"
    };
    let src = format!(
        "data bit = a | b
Ext: out : ch(int)
pred bit : −bit
bit(d) :- d = a . 0
bit(d) :- d = b . 0
pred bits : +int × −list(bit)
bits(n, y) :- n = 0 . y = nil . 0
bits(n, y) :- (∃d:bit) (∃t:list(bit)) (∃m:int) ord::lt(0, n) . bit(d) . int::sub(n, 1, m) . bits(m, t) . y = cons(d, t) . 0
pred only_b : +list(bit)
only_b(y) :- y = nil . 0
only_b(y) :- (∃t:list(bit)) y = cons(b, t) . only_b(t) . 0
pred last : −list(bit)
last(y) :- bits(12, y) . only_b(y) . 0
{main}
"
    );
    let what = if all { "the long `all`" } else { "the long `once`" };
    let (_, code) = load(&src, what);
    let expected = Term::int(if all { 4096 } else { 1 });
    for _ in 0..TRIES {
        let config = Config { collect: Some(1), workers: 4, quantum: 1, ..Config::traced() };
        let ((trace, ending), split) = pim_run_counted(&code, config, 0, what);
        assert_eq!(ending, Ending::Halted(Outcome::Completed), "{what}");
        match &trace[..] {
            [Label::Out(_, v)] => assert_eq!(v, &expected, "{what}"),
            other => panic!("{what}: {other:?}"),
        }
        if split > 0 {
            return split;
        }
    }
    0
}

/// How many more rounds of the or-parallel runs may pass before a search is split.
const TRIES: usize = 20;

/// One run with turns of one step on four workers, which must give the events of the
/// reference; returns the parts that idle workers took over.
fn or_parallel(code: &Arc<Code>, expected: &str, what: &str, src: &str) -> u64 {
    let config = Config { collect: Some(0), workers: 4, quantum: 1, ..Config::traced() };
    let ((trace, ending), split) = pim_run_counted(code, config, 0, what);
    assert_eq!(show(&trace, ending), expected, "{what}: the or-parallel run differs\n{src}");
    split
}

#[test]
fn ext_is_the_relation_the_reference_computes() {
    let mut nonempty = 0;
    for seed in 0..runs() {
        let fragment = eligible(&mut Rng::new(seed));
        let src = fragment.program(&fragment.queries[0], "tabled all");
        let (prog, _) = load(&src, &format!("seed {seed}"));
        let extensions = streamlog_pim::tabled::extensions(&prog).unwrap();
        for (p, _) in &fragment.preds {
            let p = Symbol::new(p);
            let expected = streamlog_psi::ext::ext(&prog, &p).unwrap();
            let found =
                extensions.get(&p).unwrap_or_else(|| panic!("seed {seed}: no extension for `{p}`\n{src}"));
            assert_eq!(
                **found,
                expected.clone().into(),
                "seed {seed}: ext({p}) differs from the reference\n{src}"
            );
            nonempty += !expected.is_empty() as usize;
        }

        // The same program as rules over variables and constants, with the equations of
        // its clauses solved: their least model, by the definition and through the
        // primitives of the reference device, is the same relation again.
        let rules = streamlog_pim::tabled::rules(&prog).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{src}"));
        // Every column carries the type of its signature (typed columns on the device).
        for (p, arity) in &rules.arity {
            let types: Vec<_> = prog.preds[p].params.iter().map(|(_, t)| t.clone()).collect();
            assert_eq!(
                (rules.types.get(p), types.len()),
                (Some(&types), *arity),
                "seed {seed}: `{p}`\n{src}"
            );
        }
        let by_definition = streamlog_delta::datalog::naive(&rules).unwrap();
        let on_device = streamlog_delta::datalog::evaluate(&streamlog_delta::Cpu, &rules).unwrap();
        assert_eq!(on_device.rows(), by_definition, "seed {seed}\n{src}");
        assert!(!by_definition.is_empty(), "seed {seed}: no derived predicate\n{src}");
        for (p, rows) in &by_definition {
            assert_eq!(*rows, extensions[p].to_rows(), "seed {seed}: ext({p}) of the rules differs\n{src}");
        }
        let from_rules = streamlog_pim::tabled::extensions_from(&prog, by_definition).unwrap();
        assert_eq!(from_rules, extensions, "seed {seed}\n{src}");
    }
    assert!(nonempty > 0);
}

/// Generated stratified programs with negated calls and aggregates (specification v0.12,
/// register C19): every query gives the events of the reference under `tabled all` (with
/// `relations.rs`, or the extension computed at load where the bulk engine evaluates the
/// predicate), under `@gpu all` where the predicate has negated calls and no aggregate
/// (the bulk engine's anti-joins, since 0.2.28; the runtime refuses the others), and under
/// `all`, `once` and `if`, which run the engine's sub-searches; and `ext(p)` of every
/// predicate, as `relations.rs` computes it, is the reference's.
#[test]
fn generated_v012_queries_give_the_events_of_the_reference() {
    let (mut compared, mut tabled, mut gpu, mut failures, mut nonempty) = (0, 0, 0, 0, 0);
    let (mut negations, mut aggregates, mut sums, mut relational, mut gpu_relational) = (0, 0, 0, 0, 0);
    for seed in 0..runs() {
        let fragment = eligible_v012(&mut Rng::new(seed));
        let derived: String = fragment.decls.lines().filter(|l| l.contains(":-")).collect();
        negations += derived.matches('¬').count();
        aggregates += derived.matches("{").count();
        sums += derived.matches("sum{").count();
        for (i, q) in fragment.queries.iter().enumerate() {
            for op in ["tabled all", "@gpu all", "all", "once", "if"] {
                let what = format!("v0.12 seed {seed}, query {i}, `{op}`");
                let src = match op {
                    "once" | "if" => fragment.program_first(q, op),
                    _ => fragment.program(q, op),
                };
                let (prog, code) = load(&src, &what);
                let depth_first = !matches!(op, "tabled all" | "@gpu all");
                gpu += (op == "@gpu all") as usize;
                let Some(expected) = reference_trace(&prog, if depth_first { 600 } else { 10_000 }) else {
                    assert!(depth_first, "{what}: the reference has no outcome\n{src}");
                    continue;
                };
                failures += expected.contains("err(fail)") as usize;
                tabled += (op == "tabled all") as usize;
                relational += (op == "tabled all" && q.call.starts_with("r0(")) as usize;
                gpu_relational += (op == "@gpu all" && q.call.starts_with("r0(")) as usize;
                let config =
                    Config { collect: Some(0), workers: 1 + (seed % 4) as usize, ..Config::traced() };
                let (trace, ending) = pim_run(&code, config, 0, &what);
                assert_eq!(
                    show(&trace, ending),
                    expected,
                    "{what}: the runtime differs from the reference\n{src}"
                );
                if depth_first {
                    or_parallel(&code, &expected, &what, &src);
                }
                if matches!(op, "tabled all" | "@gpu all" | "all") {
                    let mut test_mode = ControlledRun::new(code.clone(), &[])
                        .unwrap_or_else(|e| panic!("{what}: {e}\n{src}"));
                    let controlled =
                        run_default(&mut test_mode, &[]).unwrap_or_else(|e| panic!("{what}: {e}\n{src}"));
                    assert_eq!(controlled.trace(), expected, "{what}: the harness changes the events\n{src}");
                }
                compared += 1;
            }
        }

        let src = fragment.program(&fragment.queries[0], "tabled all");
        let (prog, _) = load(&src, &format!("v0.12 seed {seed}"));
        let preds: Vec<Symbol> = fragment.preds.iter().map(|(p, _)| Symbol::new(p)).collect();
        let relations = streamlog_pim::relations::Relations::new(&prog, &preds);
        for p in &preds {
            let expected: BTreeSet<Vec<Term>> = streamlog_psi::ext::ext_at(&prog, p, &[])
                .unwrap_or_else(|e| panic!("v0.12 seed {seed}: {e}\n{src}"))
                .into_iter()
                .collect();
            let found = relations.ext_at(p, &[]).unwrap_or_else(|e| panic!("v0.12 seed {seed}: {e}\n{src}"));
            assert_eq!(*found, expected, "v0.12 seed {seed}: ext({p}) differs from the reference\n{src}");
            nonempty += !expected.is_empty() as usize;
        }
    }
    println!(
        "{compared} runs of v0.12 programs compared, {tabled} with `tabled all` ({relational} at set values of a relation position), {gpu} with `@gpu all` ({gpu_relational} at set values); {failures} end in err(fail); {negations} negated calls and {aggregates} aggregates written ({sums} sums); {nonempty} non-empty extensions"
    );
    assert!(
        tabled > 0
            && gpu > 0
            && compared > tabled + gpu
            && failures > 0
            && negations > 0
            && aggregates > 0
            && sums > 0
            && relational > 0
            && gpu_relational > 0
            && nonempty > 0,
        "the generated v0.12 programs are not varied enough"
    );
}

/// The generated program of a seed: every other one written with notation (operators,
/// conditions, lists, patterns and clause sets), which the front end elaborates first.
fn program(seed: u64) -> String {
    let size = 6 + (seed % 30) as usize;
    if seed % 2 == 1 {
        concurrent_twin(&mut Rng::new(seed), size).notation
    } else {
        concurrent_program(&mut Rng::new(seed), size)
    }
}
