//! Random edits of the conformance programs, of the programs in the skills for
//! application developers, and of programs over random data types
//! (`streamlog_gen::edits`): a fuzz test of the front ends, the checker and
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
use std::path::Path;
use std::time::{Duration, Instant};
use streamlog_check::elaborate;
use streamlog_core::{Label, Program};
use streamlog_gen::edits::{EditRng, edit, over_random_types};
use streamlog_gen::sources::{Source, conformance, fenced};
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

/// The programs to edit, each with a name and its syntax: those of the conformance suite and those
/// in the pages of the skills. A case that includes files is read from its file, and the edits
/// work on text alone, so it is not among them. (Including a module of the library needs no file.)
/// Nor is a program with relations so large that the reference machine takes minutes.
fn programs() -> Vec<(String, Syntax, String)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let cases = conformance(&root.join("conformance")).into_iter().filter(|s| !s.includes_files());
    let out: Vec<(String, Syntax, String)> = cases
        // The line break in front is part of what a seed stands for.
        .map(|s| if s.file.is_some() { Source { text: format!("\n{}", s.text), ..s } } else { s })
        .chain(fenced(&root.join(".claude/skills")))
        .filter(|s| !s.is_large())
        .map(|s| (s.name, if s.kl1 { Syntax::Kl1 } else { Syntax::Formal }, s.text))
        .collect();
    assert!(out.len() > 100, "the programs are missing: {} found", out.len());
    out
}

/// A program over random data types, with its name and its syntax.
fn random_types(seed: u64) -> (String, Syntax, String) {
    let text = over_random_types(seed, |src| accepted(src, Syntax::Kl1));
    (format!("the program over random types {seed}"), Syntax::Kl1, text)
}

fn accepted(src: &str, syntax: Syntax) -> bool {
    streamlog_syntax::load(src, syntax).is_ok_and(|mut prog| elaborate(&mut prog).is_ok())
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
        let machine = Pim::start(code, config);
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
        let mut rng = EditRng::new(seed);
        // Every fourth program is one over random data types.
        let made = (rng.below(4) == 0).then(|| random_types(rng.next_u64() % 1_000_000));
        let (name, syntax, text) = made.as_ref().unwrap_or_else(|| &programs[rng.below(programs.len())]);
        let (mut src, mut kind) = edit(text, &mut rng);
        if rng.below(4) == 0 {
            (src, kind) = edit(&src, &mut rng);
        }
        let what = format!("seed {seed}, an edit of {name}");
        if traced {
            eprintln!("{what} ({kind})");
        }
        let before = streamlog_memory::in_use();
        let outcome = catch_unwind(AssertUnwindSafe(|| {
            let mut prog = match streamlog_syntax::load(&src, *syntax) {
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
    let meant = programs.iter().filter(|(_, _, src)| !marked(src)).count();
    let taken = programs.iter().filter(|(_, syntax, src)| !marked(src) && accepted(src, *syntax)).count();
    println!(
        "{taken} of the {meant} programs not marked as rejections, of {}, accepted as written",
        programs.len()
    );
    assert_eq!(taken, meant, "every program not marked as a rejection is accepted as written");
    for seed in 0..50 {
        let (name, syntax, src) = random_types(seed);
        assert!(accepted(&src, syntax), "{name} is refused\n{src}");
    }
}
