//! The three worked examples of specification §3.8–§3.10 on the reference machine, in
//! both concrete syntaxes.

use std::fs;
use std::path::PathBuf;
use streamlog_check::check_program;
use streamlog_harness::parse_script;
use streamlog_psi::{End, Machine, Schedule, Silent, check_script, run, show_trace, validate};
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
        let prog = load(&src, Syntax::of_path(name)).unwrap_or_else(|d| panic!("{name}: {d:?}"));
        check_program(&prog).unwrap_or_else(|e| panic!("{name}: {e:?}"));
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
