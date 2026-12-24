//! The theorems of specification §4 as properties of generated well-typed programs, on the
//! executable model (§6, item 8). A failure here is a counterexample to a statement of the
//! specification, to this implementation of it, or to the generator; the program is printed.
//!
//! The number of generated programs per property is `STREAMLOG_PROPERTY_RUNS` (default 150).

use std::collections::{BTreeMap, BTreeSet};
use streamlog_check::elaborate;
use streamlog_core::{Action, FutState, Name, Outcome, Proc, Program, Query, Supply, Symbol, Term};
use streamlog_gen::{Rng, concurrent_program, concurrent_twin, concurrent_v013, eligible, eligible_v012};
use streamlog_harness::run_default;
use streamlog_psi::ext::{
    Premise, Staged, derivations, ext, ext_at, ext_literal, relation_positions, specialized, stages_within,
};
use streamlog_psi::search::{Traversal, stack_variant};
use streamlog_psi::{
    ControlledRun, End, Environment, Fired, Machine, Schedule, Silent, State, run, show_trace, validate,
};
use streamlog_syntax::load_formal;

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

/// Loads a generated program. The generators produce well-typed programs by construction,
/// so a rejection is a failure of the test.
fn load(src: &str, what: &str) -> Program {
    let mut prog = load_formal(src)
        .unwrap_or_else(|d| panic!("{what}: the generated program does not parse: {d:?}\n{src}"));
    elaborate(&mut prog).unwrap_or_else(|e| {
        let errors: Vec<String> = e.iter().map(ToString::to_string).collect();
        panic!("{what}: the generated program is rejected: {}\n{src}", errors.join("; "))
    });
    prog
}

/// An environment that answers the first few quiescent states with an integer.
struct Inputs {
    left: usize,
    next: i64,
}

impl Environment for Inputs {
    fn input(&mut self, receiving: &[Symbol]) -> Option<(Symbol, Term)> {
        if self.left == 0 {
            return None;
        }
        self.left -= 1;
        self.next += 1;
        Some((receiving[0].clone(), Term::int(self.next)))
    }
}

#[test]
fn theorems_1_2_3_preservation_progress_and_ownership() {
    theorems_1_2_3(program);
}

/// The same for programs with channel ends, capabilities in messages and groups, where a
/// promise may be owned by a task, by a message in a queue or by a group (specification v0.13,
/// Theorem 3), and where a step may close and abandon channels and end groups.
#[test]
fn theorems_1_2_3_hold_for_programs_of_v013() {
    theorems_1_2_3(|seed| concurrent_v013(&mut Rng::new(seed), 4 + (seed % 20) as usize));
}

fn theorems_1_2_3(program: impl Fn(u64) -> String) {
    let (mut completed, mut deadlocked, mut waiting, mut with_errors, mut steps, mut inputs) =
        (0, 0, 0, 0, 0usize, 0usize);
    for seed in seeds() {
        let src = program(seed);
        let what = format!("seed {seed}");
        let prog = load(&src, &what);
        let machine = Machine::new(&prog).unwrap();
        for schedule in [Schedule::RoundRobin, Schedule::Random(seed), Schedule::Random(seed + 7919)] {
            let mut state = machine.initial();
            validate(&machine, &state)
                .unwrap_or_else(|why| panic!("{what}: the initial state: {why}\n{src}"));
            let mut resolved: BTreeMap<Name, FutState> = BTreeMap::new();
            let mut failed = false;
            let mut observe = |s: &State, fired: &Fired| -> Result<(), String> {
                steps += 1;
                inputs += matches!(fired.label, streamlog_core::Label::In(..)) as usize;
                failed |= matches!(fired.label, streamlog_core::Label::Err(_));
                // Theorem 1: the successor of a well-typed state is well-typed. This includes
                // Theorem 3(b), the ownership equation: one owner per unresolved future.
                validate(&machine, s).map_err(|why| {
                    format!("preservation fails after {:?} of task {}: {why}", fired.rule, fired.actor)
                })?;
                // Theorem 3(a): a future is resolved at most once.
                for (f, now) in &s.futures {
                    match resolved.get(f) {
                        Some(before) if before != now => {
                            return Err(format!(
                                "single assignment fails: `{f:?}` went from {before:?} to {now:?}"
                            ));
                        }
                        Some(_) => {}
                        None if *now != FutState::None => {
                            resolved.insert(f.clone(), now.clone());
                        }
                        None => {}
                    }
                }
                Ok(())
            };
            // Between none and two inputs: some runs get what they wait for, some end waiting.
            let mut env = Inputs { left: (seed % 3) as usize, next: 40 };
            // Theorem 2: `run` reports a task for which no rule applies.
            let (_, end) = run(&machine, &mut state, &schedule, &mut env, 20_000, &mut observe)
                .unwrap_or_else(|why| panic!("{what} under {schedule:?}: {why}\n{src}"));
            match end {
                End::Halted(Outcome::Completed) => {
                    completed += 1;
                    // No task remains, so by the ownership equation no future is unresolved.
                    assert!(
                        state.futures.values().all(|f| *f != FutState::None),
                        "{what}: a completed run left a future unresolved\n{src}"
                    );
                }
                End::Halted(Outcome::Deadlocked) => deadlocked += 1,
                End::Waiting => waiting += 1,
                End::Budget => panic!("{what} under {schedule:?}: no outcome within the step budget\n{src}"),
                End::Deep => panic!("{what} under {schedule:?}: a task nests too deep\n{src}"),
                End::Memory => panic!("{what} under {schedule:?}: the memory limit is reached\n{src}"),
            }
            with_errors += failed as usize;
        }
    }
    println!(
        "{completed} completed, {deadlocked} deadlocked, {waiting} waiting, {with_errors} with errors; {inputs} inputs; {steps} transitions validated"
    );
    // The generator must reach every kind of run, or the properties are checked on too little.
    let varied = completed > 0 && deadlocked > 0 && waiting > 0 && with_errors > 0 && inputs > 0;
    assert!(varied || !whole_run(), "the generated programs are not varied enough");
}

/// The visible trace of a single-task program, or `None` if it has no outcome within the
/// step budget.
fn trace_within(prog: &Program, budget: usize, validating: bool) -> Option<String> {
    let machine = Machine::new(prog).unwrap();
    let mut state = machine.initial();
    let mut observe = |s: &State, _: &Fired| if validating { validate(&machine, s) } else { Ok(()) };
    let (trace, end) =
        run(&machine, &mut state, &Schedule::RoundRobin, &mut Silent, budget, &mut observe).unwrap();
    matches!(end, End::Halted(_)).then(|| show_trace(&trace))
}

/// A generated program as a function of the query operator.
type Case = Box<dyn Fn(&str) -> String>;

#[test]
fn theorem_4_the_three_collection_forms_agree() {
    let (mut terminated, mut without_outcome, mut failures) = (0, 0, 0);
    for seed in 0..runs() {
        let fragment = eligible(&mut Rng::new(seed));
        let mut cases: Vec<Case> = Vec::new();
        for q in &fragment.queries {
            let (fragment, q) = (fragment.clone(), q.clone());
            cases.push(Box::new(move |op| fragment.program(&q, op)));
        }
        // Already-bound destinations, matching and not (§5.1, items 5 and 6).
        for pair in fragment.queries.windows(2) {
            let (fragment, first, second) = (fragment.clone(), pair[0].clone(), pair[1].clone());
            if fragment.program_with_bound_destination(&first, &second, "all").is_some() {
                cases.push(Box::new(move |op| {
                    fragment.program_with_bound_destination(&first, &second, op).unwrap()
                }));
            }
        }
        for (i, case) in cases.iter().enumerate() {
            let what = format!("seed {seed}, case {i}");
            let tabled_src = case("tabled all");
            let tabled_prog = load(&tabled_src, &what);
            // `tabled all` always terminates.
            let tabled = trace_within(&tabled_prog, 10_000, true)
                .unwrap_or_else(|| panic!("{what}: `tabled all` has no outcome\n{tabled_src}"));
            failures += tabled.contains("err(fail)") as usize;

            // Theorem 4(a): `@gpu all` and `tabled all` have the same traces.
            let gpu = trace_within(&load(&case("@gpu all"), &what), 10_000, true);
            assert_eq!(
                gpu.as_deref(),
                Some(tabled.as_str()),
                "{what}: `@gpu all` differs from `tabled all`\n{tabled_src}"
            );

            // Theorem 4(b): where the depth-first search terminates, `all` agrees too. The
            // budget is small because a diverging search copies a goal that grows with
            // every step; it is ample for the searches over four constants that terminate.
            match trace_within(&load(&case("all"), &what), 600, false) {
                Some(dfs) => {
                    terminated += 1;
                    assert_eq!(
                        dfs, tabled,
                        "{what}: `all` terminates and differs from `tabled all`\n{tabled_src}"
                    );
                }
                // No conclusion is drawn from a run without an outcome.
                None => without_outcome += 1,
            }

            // The reference under the harness (default script) gives the same events as
            // the reference on its own: these programs are in the fragment of §5.1.
            let machine = Machine::new(&tabled_prog).unwrap();
            let mut test_mode =
                ControlledRun::new(&machine, &[]).unwrap_or_else(|e| panic!("{what}: {e}\n{tabled_src}"));
            let controlled =
                run_default(&mut test_mode, &[]).unwrap_or_else(|e| panic!("{what}: {e}\n{tabled_src}"));
            assert_eq!(controlled.trace(), tabled, "{what}: the harness changes the events\n{tabled_src}");
        }
    }
    println!(
        "`all` terminated in {terminated} cases and had no outcome within the budget in {without_outcome}; {failures} cases end in err(fail)"
    );
    assert!(
        terminated > 0 && without_outcome > 0 && failures > 0,
        "the generated queries are not varied enough"
    );
}

#[test]
fn lemma_7_ext_is_the_least_fixpoint() {
    let mut nonempty = 0;
    for seed in 0..runs() {
        let fragment = eligible(&mut Rng::new(seed));
        let src = fragment.program(&fragment.queries[0], "tabled all");
        let prog = load(&src, &format!("seed {seed}"));
        for (p, _) in &fragment.preds {
            let p = Symbol::new(p);
            // Iteration with unification against the definition of T_p read literally:
            // every assignment of active-domain constants to the variables of a clause.
            let iterated = ext(&prog, &p).unwrap();
            let literal = ext_literal(&prog, &p, 1_000_000).unwrap();
            assert_eq!(iterated, literal, "seed {seed}: ext({p}) differs between the two evaluators\n{src}");
            // The evaluation of v0.12 by relation instances and components (§3.6) gives the
            // same extension where v0.11 defines one.
            let by_components = ext_at(&prog, &p, &[]).unwrap();
            assert_eq!(iterated, by_components, "seed {seed}: ext({p}) differs by components\n{src}");
            // In ascending canonical order, without duplicates.
            assert!(iterated.windows(2).all(|w| w[0] != w[1]), "seed {seed}: ext({p}) has duplicates");
            nonempty += !iterated.is_empty() as usize;
        }
    }
    assert!(nonempty > 0);
}

/// The steps, negated premises and aggregates that `derivations` was held to.
#[derive(Default)]
struct Derived {
    atoms: usize,
    negated: usize,
    aggregated: usize,
}

impl Derived {
    /// The atoms of `p` that get stages are `expected`, and every one has a derivation whose
    /// positive premises have lower stages, whose negated calls have no row, and whose aggregates
    /// range over rows that have stages.
    fn hold(&mut self, prog: &Program, p: &Symbol, expected: Vec<Vec<Term>>, what: &str, src: &str) {
        let Ok(Staged::Done(stages)) = stages_within(prog, p, u64::MAX, &mut || false) else {
            panic!("{what}: no stages for `{p}`\n{src}")
        };
        let staged: BTreeSet<Vec<Term>> = stages[p].keys().cloned().collect();
        let expected: BTreeSet<Vec<Term>> = expected.into_iter().collect();
        assert_eq!(staged, expected, "{what}: the atoms of `{p}` with stages are not ext({p})\n{src}");
        for row in &staged {
            let steps = derivations(prog, &stages, p, row)
                .unwrap_or_else(|e| panic!("{what}: `{p}` {row:?} has no derivation: {e}\n{src}"));
            for ((q, r), step) in &steps {
                self.atoms += 1;
                assert_eq!(stages[q][r], step.stage, "{what}: the stage of `{q}` {r:?}");
                for premise in &step.premises {
                    match premise {
                        Premise::Atom(q2, r2) => assert!(
                            stages[q2][r2] < step.stage,
                            "{what}: a premise of `{q}` {r:?} has no lower stage\n{src}"
                        ),
                        Premise::Absent(q2, r2) => {
                            self.negated += 1;
                            assert!(
                                !stages.get(q2).is_some_and(|rows| rows.contains_key(r2)),
                                "{what}: a negated premise of `{q}` {r:?} has a row\n{src}"
                            );
                        }
                        Premise::Aggregate(found) => {
                            self.aggregated += 1;
                            for m in &found.members {
                                assert!(
                                    stages[&found.atom][m] < step.stage,
                                    "{what}: `{}` {m:?}\n{src}",
                                    found.atom
                                );
                            }
                        }
                        Premise::Test(..) => {}
                    }
                }
            }
        }
    }
}

/// `streamlog explain` of specification v0.12: on generated stratified programs with
/// negated calls and aggregates, every atom of the extensions by components has a derivation
/// ([`Derived::hold`]); and so has every atom of `ext(p)(V̄)` for a query that gives set values at
/// the relation positions of `p`, where the relation instances are predicates of their own.
#[test]
fn every_atom_of_a_v012_extension_has_a_derivation() {
    let (mut derived, mut relational) = (Derived::default(), 0);
    for seed in 0..runs() {
        let fragment = eligible_v012(&mut Rng::new(seed));
        let src = fragment.program(&fragment.queries[0], "tabled all");
        let what = format!("v0.12 seed {seed}");
        let prog = load(&src, &what);
        for (p, _) in &fragment.preds {
            let p = Symbol::new(p);
            derived.hold(&prog, &p, ext_at(&prog, &p, &[]).unwrap(), &what, &src);
        }
        for query in &fragment.queries {
            let src = fragment.program(query, "tabled all");
            let prog = load(&src, &what);
            let Some(q) = query_of(&prog.main) else { continue };
            let sets: Vec<Term> =
                relation_positions(&prog, &q.pred).into_iter().map(|i| q.args[i].clone()).collect();
            if !sets.is_empty() && sets.iter().all(Term::is_ground) {
                let expected = ext_at(&prog, &q.pred, &sets).unwrap();
                relational += !expected.is_empty() as usize;
                let asked = specialized(&prog, &q.pred, &sets).unwrap();
                derived.hold(&asked.prog, &asked.root, expected, &what, &src);
            }
        }
    }
    let Derived { atoms, negated, aggregated } = derived;
    println!(
        "{atoms} steps of derivations checked, {negated} negated premises, {aggregated} aggregates; {relational} non-empty extensions at set values"
    );
    assert!(
        atoms > 0 && negated > 0 && aggregated > 0 && relational > 0,
        "the generated programs are not varied enough"
    );
}

fn query_of(p: &Proc) -> Option<&Query> {
    match p {
        Proc::Exists(_, _, rest) => query_of(rest),
        Proc::Act(Action::All(_, _, _, q), _) => Some(q),
        _ => None,
    }
}

#[test]
fn lemma_6_the_traversal_is_deterministic_up_to_variants() {
    let mut compared = 0usize;
    for seed in 0..runs() {
        let fragment = eligible(&mut Rng::new(seed));
        for q in &fragment.queries {
            let src = fragment.program(q, "all");
            let prog = load(&src, &format!("seed {seed}"));
            let query = query_of(&prog.main).expect("a query at the head of the initial process");
            // Two traversals that choose their fresh variables differently.
            let mut a = Traversal::start(query, Supply(prog.next_id));
            let mut b = Traversal::start(query, Supply(prog.next_id + 100_000));
            for step in 0..200 {
                assert!(
                    stack_variant(&a.stack, &b.stack),
                    "seed {seed}, step {step}: the stacks are not variants\n{src}"
                );
                assert_eq!(a.yielded, b.yielded, "seed {seed}, step {step}: the yields differ\n{src}");
                let (more_a, more_b) = (a.advance(&prog).unwrap(), b.advance(&prog).unwrap());
                assert_eq!(more_a, more_b);
                compared += 1;
                if !more_a {
                    break;
                }
            }
        }
    }
    assert!(compared > 0);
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
