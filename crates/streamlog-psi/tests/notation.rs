//! The notation of the concrete syntax against its meaning (docs/syntax.md, *Operators and
//! lists*, *Patterns and clause sets*): generated programs written twice, with notation and
//! in the language of the specification, the second spelled out by the generator without
//! the front end's elaboration (`streamlog_gen::concurrent_twin`). Under every interleaving
//! the two must show the same traces, the same deadlocks and the same runs that never end.

use std::collections::BTreeSet;
use streamlog_core::{Label, Program};
use streamlog_gen::{Rng, concurrent_program, concurrent_twin};
use streamlog_psi::{Exploration, Machine, Runs, every_run};
use streamlog_syntax::load_formal;

fn runs() -> u64 {
    std::env::var("STREAMLOG_PROPERTY_RUNS").ok().and_then(|s| s.parse().ok()).unwrap_or(150)
}

fn load(src: &str, what: &str) -> (Program, bool) {
    let mut prog = load_formal(src).unwrap_or_else(|d| panic!("{what}: {d:?}\n{src}"));
    let notation = prog.has_notation();
    streamlog_check::elaborate(&mut prog).unwrap_or_else(|e| panic!("{what}: {e:?}\n{src}"));
    (prog, notation)
}

fn explore(prog: &Program) -> Runs {
    let machine = Machine::new(prog).unwrap();
    let options =
        Exploration { max_states: 20_000, keep: usize::MAX, validating: false, ..Exploration::default() };
    every_run(&machine, machine.initial(), &[], &options).unwrap()
}

/// What an exploration found, apart from schedules.
fn findings(runs: &Runs) -> (BTreeSet<Vec<Label>>, bool, bool) {
    (runs.traces.clone(), !runs.deadlocks.is_empty(), runs.endless.is_some())
}

#[test]
fn a_program_with_notation_behaves_as_its_meaning_written_out() {
    let (mut compared, mut incomplete) = (0, 0);
    for seed in 0..runs() {
        let twin = concurrent_twin(&mut Rng::new(seed), 3 + (seed % 8) as usize);
        let what = format!("seed {seed}");
        let (written, has_notation) = load(&twin.notation, &format!("{what}, with notation"));
        let (core, core_has_notation) = load(&twin.core, &format!("{what}, written out"));
        assert!(has_notation, "{what}: the program with notation has none");
        assert!(!core_has_notation, "{what}: the core form has notation\n{}", twin.core);
        let (a, b) = (explore(&written), explore(&core));
        if a.incomplete.is_some() || b.incomplete.is_some() {
            incomplete += 1;
            continue;
        }
        assert_eq!(
            findings(&a),
            findings(&b),
            "{what}: the notation and its meaning differ\n--- with notation:\n{}\n--- written out:\n{}",
            twin.notation,
            twin.core
        );
        compared += 1;
    }
    println!("{compared} programs compared under every interleaving, {incomplete} too large to explore");
    assert!(compared as u64 >= runs() / 3, "only {compared} of {} programs were explored completely", runs());
}

#[test]
fn the_generator_without_notation_draws_as_it_did_before() {
    // `concurrent_program` makes the draws it made before the notation was added, so the
    // tests that use it keep their programs. The fingerprint (FNV-1a over the programs of
    // seeds 0 to 299) was taken from the generator of 0.1.18 and the new one alike.
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for seed in 0..300u64 {
        let program = concurrent_program(&mut Rng::new(seed), 6 + (seed % 30) as usize);
        for b in program.bytes() {
            h ^= u64::from(b);
            h = h.wrapping_mul(0x0100_0000_01b3);
        }
    }
    assert_eq!(h, 0xd673_67fc_bbec_42bc, "concurrent_program writes other programs than before");
    assert!(!load(&concurrent_program(&mut Rng::new(0), 6), "seed 0").1);
}
