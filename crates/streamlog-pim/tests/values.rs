//! Random data types and values of them (`streamlog_gen::values_program`) on both machines: the
//! parallel runtime sends what the reference machine sends, every third program with each state validated, and
//! the forms `tabled all` and `@gpu all` give what `all` gives wherever the checker takes them.
//!
//! The number of programs is `STREAMLOG_PROPERTY_RUNS` (default 150), from the seed
//! `STREAMLOG_PROPERTY_FIRST` (default 0) on.

use std::time::Duration;
use streamlog_check::elaborate;
use streamlog_core::{Label, Outcome, Program};
use streamlog_gen::{Rng, values_program};
use streamlog_pim::{Config, Event, Machine};
use streamlog_psi::{End, Fired, Machine as Psi, Schedule, Silent, State, run, validate};
use streamlog_syntax::load_kl1;

fn load(src: &str) -> Result<Program, String> {
    let mut prog = load_kl1(src).map_err(|ds| format!("{ds:?}"))?;
    elaborate(&mut prog).map_err(|es| es.iter().map(ToString::to_string).collect::<Vec<_>>().join("; "))?;
    Ok(prog)
}

fn on_pim(prog: &Program, workers: usize) -> Vec<Label> {
    let code = streamlog_pim::load(prog).unwrap_or_else(|e| panic!("{e}"));
    let machine = Machine::start(code, Config { workers, ..Config::default() });
    let mut trace = Vec::new();
    loop {
        match machine.next_event(Duration::from_secs(60)) {
            Some(Event::Label(l)) => trace.push(l),
            Some(Event::Halt(Outcome::Completed)) => return trace,
            other => panic!("{other:?} after {trace:?}"),
        }
    }
}

fn on_psi(prog: &Program, validated: bool) -> Vec<Label> {
    let machine = Psi::new(prog).unwrap_or_else(|e| panic!("{e}"));
    let mut state = machine.initial();
    let mut check = |s: &State, _: &Fired| if validated { validate(&machine, s) } else { Ok(()) };
    let (labels, end) = run(&machine, &mut state, &Schedule::RoundRobin, &mut Silent, 1_000_000, &mut check)
        .unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(end, End::Halted(Outcome::Completed));
    labels.into_iter().filter(|l| matches!(l, Label::Out(..) | Label::Err(_))).collect()
}

#[test]
fn programs_over_random_types_agree() {
    let knob = |name: &str| std::env::var(name).ok().and_then(|s| s.parse::<u64>().ok());
    let (runs, first) =
        (knob("STREAMLOG_PROPERTY_RUNS").unwrap_or(150), knob("STREAMLOG_PROPERTY_FIRST").unwrap_or(0));
    let (mut sent, mut bulk, mut recursive) = (0, 0, 0);
    for seed in first..first + runs {
        let src = values_program(&mut Rng::new(seed));
        let plain = src.replace("{all}", "all");
        let prog = load(&plain).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{plain}"));
        let expected = on_psi(&prog, seed % 3 == 0);
        assert_eq!(on_pim(&prog, 1 + (seed % 4) as usize), expected, "seed {seed}\n{plain}");
        // Every send of the program is reached: nothing stands behind a branch or a failure.
        let sends =
            plain.lines().filter(|l| !l.starts_with(":-")).map(|l| l.matches(" ! ").count()).sum::<usize>();
        let received = plain.matches(" ? ").count();
        assert_eq!(expected.len(), sends - received, "seed {seed}\n{plain}");
        sent += expected.len();
        // Each query by itself: one predicate that is no relation refuses the whole program.
        let queries = src.matches("{all}").count();
        for (k, form) in [(seed as usize % queries, "tabled all"), (seed as usize * 7 % queries, "@gpu all")]
        {
            let mut one = String::new();
            for (n, piece) in src.split("{all}").enumerate() {
                one.push_str(if n == 0 {
                    ""
                } else if n == k + 1 {
                    form
                } else {
                    "all"
                });
                one.push_str(piece);
            }
            match load(&one) {
                Ok(prog) => {
                    assert_eq!(on_pim(&prog, 2), expected, "seed {seed}, `{form}`\n{one}");
                    assert_eq!(on_psi(&prog, false), expected, "seed {seed}, `{form}` on PSI\n{one}");
                    bulk += 1;
                }
                Err(e) => {
                    assert!(e.contains("§3.6"), "seed {seed}: {e}\n{one}");
                    recursive += 1;
                }
            }
        }
    }
    println!("{runs} programs sent {sent} values; {bulk} bulk queries agree, {recursive} are refused");
    assert!(runs < 100 || (bulk > 0 && recursive > 0), "{bulk} bulk queries, {recursive} refused");
}
