//! The three worked examples of specification §3.8–§3.10 on the reference machine, in
//! both concrete syntaxes.

use std::fs;
use std::path::PathBuf;
use streamlog_check::elaborate;
use streamlog_core::{Label, Outcome};
use streamlog_harness::parse_script;
use streamlog_psi::{
    End, Ending, Exploration, Machine, Schedule, Silent, admits, check_script, every_run, run, show_trace,
    validate,
};
use streamlog_syntax::{Syntax, load};

const EXAMPLES: [&str; 6] = ["ex1.sl", "ex2.sl", "ex3.sl", "ex1.kl1", "ex2.kl1", "ex3.kl1"];

fn example(name: &str) -> (String, String) {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../conformance/examples").join(name);
    let src = fs::read_to_string(path).unwrap();
    let events = src.lines().find_map(|l| l.strip_prefix("% events:")).unwrap().trim().to_string();
    (src, events)
}

#[test]
fn examples_produce_the_traces_of_the_specification() {
    for name in EXAMPLES {
        let (src, events) = example(name);
        let mut prog = load(&src, Syntax::of_path(name)).unwrap_or_else(|d| panic!("{name}: {d:?}"));
        elaborate(&mut prog).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let machine = Machine::new(&prog).unwrap();
        for schedule in [Schedule::RoundRobin, Schedule::Random(1), Schedule::Random(7), Schedule::Random(42)]
        {
            let mut state = machine.initial();
            validate(&machine, &state).unwrap();
            let mut check = |s: &streamlog_psi::State, f: &streamlog_psi::Fired| {
                validate(&machine, s).map_err(|why| format!("after {:?} of task {}: {why}", f.rule, f.actor))
            };
            let (trace, end) =
                run(&machine, &mut state, &schedule, &mut Silent, 100_000, &mut check).unwrap();
            assert!(matches!(end, End::Halted(_)), "{name}: {end:?}");
            assert_eq!(show_trace(&trace), events, "{name} under {schedule:?}");
        }
    }
}

/// Each example has exactly one completed trace, whatever the schedule.
#[test]
fn examples_have_one_trace_under_every_interleaving() {
    for name in EXAMPLES {
        let (src, events) = example(name);
        let prog = load(&src, Syntax::of_path(name)).unwrap();
        let machine = Machine::new(&prog).unwrap();
        let script = parse_script(&prog, &events).unwrap();
        let coverage = check_script(&machine, machine.initial(), &script, 2_000_000, true)
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        println!("{name}: {coverage:?}");
    }
}

#[test]
fn every_interleaving_of_the_examples_shows_the_trace_of_the_specification() {
    // `every_run` (what `streamlog ref explore` prints) finds exactly the one trace of each
    // example, and the explorer that judges other machines admits it.
    for name in EXAMPLES {
        let (src, events) = example(name);
        let mut prog = load(&src, Syntax::of_path(name)).unwrap_or_else(|d| panic!("{name}: {d:?}"));
        elaborate(&mut prog).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let machine = Machine::new(&prog).unwrap();
        let runs = every_run(&machine, machine.initial(), &[], &Exploration::default()).unwrap();
        let shown: Vec<String> = runs.traces.iter().map(|t| show_trace(t)).collect();
        assert_eq!(shown, [events], "{name}");
        assert!(runs.endless.is_none() && !runs.more, "{name}: {runs:?}");
        // Example 3 is a server that ends deadlocked: a deadlock is a trace that ends in δ.
        let deadlocked: Vec<_> =
            runs.traces.iter().filter(|t| t.last() == Some(&Label::Halt(Outcome::Deadlocked))).collect();
        assert_eq!(runs.deadlocks.iter().map(|(t, _)| t).collect::<Vec<_>>(), deadlocked, "{name}");
        assert!(runs.coverage.states > 1 && runs.coverage.ends >= 1, "{name}: {:?}", runs.coverage);
        for trace in &runs.traces {
            let Some((Label::Halt(outcome), visible)) = trace.split_last() else {
                panic!("{name}: {trace:?}")
            };
            let admitted = admits(&machine, machine.initial(), visible, Ending::Halted(*outcome), 1_000_000);
            assert_eq!(admitted, Ok(Some(true)), "{name}");
        }
    }
}
