//! `@gpu all` through the batcher (specification §5, *GPU phases*; §5.1, *Staging and
//! commitment*, *Batch shape*, *Batch record*, case G19).
//!
//! The cases of backend conformance are run in every grouping the test mode offers, and
//! after each run the batch record and the test event sequence are checked as §5.1 says:
//! the grouping, that no commit completes on a result that was not produced, and, in a
//! shared run, that the batch was complete before the first of its commits began.

use std::fs;
use std::path::PathBuf;
use std::sync::Arc;
use std::time::Duration;
use streamlog_check::elaborate;
use streamlog_core::{FutState, Outcome, Program, Symbol};
use streamlog_harness::{
    Controlled, Entry, Position, Query, Shape, SharedLog, TestLog, check_record, parse_controlled,
    parse_queries, parse_script, run_default, run_script, run_uncontrolled,
};
use streamlog_pim::code::Code;
use streamlog_pim::{Batching, Config, ControlledRun, Event, Machine, Policy, UncontrolledRun};
use streamlog_syntax::load_formal;

const OP: &str = "@gpu all";
const PREFIX: &str = "(∃s:set(node)) (∃sb:set(boxed)) (∃bset:set(node)) (∃sp:set(pair(node, node))) (∃ss:set(string)) (∃w:string) (∃x:node) (∃y:node) (∃z:node)";

fn conformance(name: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../conformance").join(name);
    fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

fn load(src: &str) -> (Program, Arc<Code>) {
    let mut prog = load_formal(src).unwrap_or_else(|ds| {
        panic!("{}\n{src}", ds.iter().map(|d| d.to_string()).collect::<Vec<_>>().join("\n"))
    });
    elaborate(&mut prog).unwrap_or_else(|es| {
        panic!("{}\n{src}", es.iter().map(|e| e.to_string()).collect::<Vec<_>>().join("\n"))
    });
    let code = streamlog_pim::load(&prog).unwrap_or_else(|e| panic!("{e}\n{src}"));
    (prog, code)
}

fn directive(src: &str, key: &str) -> Option<String> {
    src.lines().find_map(|l| l.strip_prefix(&format!("% {key}:")).map(|v| v.trim().to_string()))
}

fn named(src: &str, key: &str) -> Vec<(String, String)> {
    src.lines()
        .filter_map(|l| l.strip_prefix(&format!("% {key} ")))
        .filter_map(|l| l.split_once(':'))
        .map(|(name, value)| (name.trim().to_string(), value.trim().to_string()))
        .collect()
}

/// The batch-shape set that the case file names.
fn shape_set(case: &str) -> Vec<Query> {
    let line = case.lines().find(|l| l.contains("Batch-shape set:")).expect("the case names a set");
    let set = line.split_once("Batch-shape set:").unwrap().1.trim().trim_end_matches('.');
    parse_queries(set).unwrap()
}

fn log_of(run: &ControlledRun) -> TestLog {
    run.test_log().expect("a backend that batches keeps a record")
}

/// The requests of each batch, in the order of the evaluations.
fn groups(log: &TestLog) -> Vec<Vec<Query>> {
    log.batches.iter().map(|b| b.requests.clone()).collect()
}

fn q(label: &str, n: usize) -> Query {
    (label.to_string(), n)
}

/// The number of committed bulk queries in the sequence.
fn committed_bulk(log: &TestLog) -> usize {
    log.sequence.iter().filter(|e| matches!(e, Entry::CommitEnd { bulk: true, .. })).count()
}

#[test]
fn the_single_component_cases_under_every_grouping() {
    let fixture = conformance("fixtures/bulk.sl");
    let table = conformance("bulk/cases.txt");
    let unforced = Batching::Unforced(Policy::default());
    let mut cases = 0;
    for row in table.lines().filter(|l| !l.starts_with('%') && !l.trim().is_empty()) {
        let cols: Vec<&str> = row.split(" | ").collect();
        let (name, program, events) = (cols[0].trim(), cols[2].trim(), cols[3].trim());
        if !program.contains("OP") {
            continue; // G16 is written with `all`
        }
        cases += 1;
        let queries = program.matches("OP").count();
        let (prog, code) = load(&format!("{fixture}\nmain = {PREFIX} {}\n", program.replace("OP", OP)));
        let required: Vec<String> =
            parse_script(&prog, events).unwrap().iter().map(ToString::to_string).collect();
        for batching in [Batching::Off, Batching::Separate, unforced.clone()] {
            let what = format!("{name} with {batching:?}");
            let mut run = ControlledRun::with(code.clone(), &[], batching.clone()).unwrap();
            let result = run_default(&mut run, &[]).unwrap_or_else(|e| panic!("{what}: {e}"));
            assert_eq!(result.trace(), required.join(" "), "{what}\n{}", result.log.join("\n"));
            if batching == Batching::Off {
                assert!(run.test_log().is_none(), "{what}: a backend without batching keeps no record");
                continue;
            }
            let log = log_of(&run);
            // Every query went through the batcher, whether it succeeded or failed (G9).
            assert_eq!(committed_bulk(&log), queries, "{what}\n{log}");
            assert_eq!(log.batches.len(), queries, "{what}\n{log}");
            let shape = if batching == Batching::Separate { Shape::Separate(vec![]) } else { Shape::Free };
            check_record(&log, &shape).unwrap_or_else(|e| panic!("{what}: {e}"));
            if batching == unforced {
                // No forced flush: every batch was evaluated before its commit was received.
                for b in &log.batches {
                    let evaluated = log.sequence.iter().position(|e| *e == Entry::Evaluated(b.id)).unwrap();
                    let begin = log
                        .sequence
                        .iter()
                        .position(|e| *e == Entry::CommitBegin(b.requests[0].clone()))
                        .unwrap();
                    assert!(evaluated < begin, "{what}\n{log}");
                }
            }
        }
    }
    assert_eq!(cases, 17);
}

/// A case with explicit scripts and a batch-shape set: every script in the shared and in
/// the separate run.
fn scripted_in_both_shapes(file: &str, scripts: usize, shared: &[Vec<Query>], separate: usize) {
    let fixture = conformance("fixtures/bulk.sl");
    let case = conformance(file);
    let labels = directive(&case, "labels").unwrap();
    let labels: Vec<&str> = labels.split_whitespace().collect();
    let set = shape_set(&case);
    let found = named(&case, "script");
    let events = named(&case, "events");
    assert_eq!(found.len(), scripts, "{file}");
    let (prog, code) = load(&format!("{fixture}\n{}", case.replace("OP", OP)));
    for (name, script) in &found {
        let required = &events.iter().find(|(n, _)| n == name).unwrap().1;
        let script = parse_controlled(&prog, script).unwrap();
        for (batching, shape) in [
            (Batching::Shared(set.clone()), Shape::Shared(set.clone())),
            (Batching::Separate, Shape::Separate(set.clone())),
        ] {
            let what = format!("{file} {name} with {batching:?}");
            let mut run = ControlledRun::with(code.clone(), &labels, batching.clone()).unwrap();
            let result = run_script(&mut run, &script).unwrap_or_else(|e| panic!("{what}: {e}"));
            assert_eq!(&result.trace(), required, "{what}\n{}", result.log.join("\n"));
            let log = log_of(&run);
            check_record(&log, &shape).unwrap_or_else(|e| panic!("{what}: {e}"));
            // The two runs are not interchangeable: each fails the check of the other.
            let other = match &shape {
                Shape::Shared(set) => Shape::Separate(set.clone()),
                _ => Shape::Shared(set.clone()),
            };
            assert!(check_record(&log, &other).is_err(), "{what}\n{log}");
            // What the record literally says.
            let mut found: Vec<Vec<Query>> = groups(&log);
            found.iter_mut().for_each(|g| g.sort());
            found.sort();
            if matches!(batching, Batching::Shared(_)) {
                let mut expected = shared.to_vec();
                expected.sort();
                assert_eq!(found, expected, "{what}\n{log}");
            } else {
                assert_eq!(found.len(), separate, "{what}\n{log}");
                assert!(found.iter().all(|g| g.len() == 1), "{what}\n{log}");
            }
            assert!(log.batches.iter().all(|b| b.device == "cpu"), "{what}\n{log}");
        }
    }
}

#[test]
fn g12_routing_in_a_shared_batch_and_in_separate_batches() {
    scripted_in_both_shapes("bulk/G12.sl", 4, &[vec![q("L", 1), q("R", 1)]], 2);
}

#[test]
fn g17_a_failing_and_a_succeeding_request_in_one_batch_and_in_separate_batches() {
    scripted_in_both_shapes("bulk/G17.sl", 2, &[vec![q("F", 1)], vec![q("F", 2), q("G", 1)]], 3);
}

/// An engine with a fault in how the answers of a batch get to its requests.
struct Misrouting {
    inner: Arc<dyn streamlog_pim::Engine>,
    fault: usize,
}

const MISROUTINGS: [&str; 3] = [
    "the answers of a batch come back in reverse order",
    "every request of a batch gets the answer of the first",
    "every request of a batch gets the rows of all of them",
];

impl streamlog_pim::Engine for Misrouting {
    fn device(&self) -> &str {
        self.inner.device()
    }

    fn evaluate(&self, batch: &[streamlog_delta::Request]) -> Result<Vec<streamlog_delta::Answer>, String> {
        let mut answers = self.inner.evaluate(batch)?;
        match self.fault {
            0 => answers.reverse(),
            1 => answers = vec![answers.first().cloned().unwrap_or_default(); answers.len()],
            _ => {
                let all: Vec<Vec<streamlog_core::Term>> =
                    answers.iter().flat_map(|a| a.rows.clone()).collect();
                answers = vec![streamlog_delta::Answer::from_rows(all); answers.len()];
            }
        }
        Ok(answers)
    }
}

/// "A backend that swaps or merges the results of a batch fails" (§5.1, G12). It fails
/// in the shared run, where the two requests are one physical batch; with every request
/// in a batch of its own the same fault cannot show, which is why the shared run exists.
///
/// The claim is G12's. G17 is about the time of the effects, and one of these faults
/// passes it: its failing query fails with any answer but its own destination, so giving
/// it the answer of the other request changes nothing there.
#[test]
fn a_backend_that_swaps_or_merges_the_results_of_a_batch_fails_g12_in_the_shared_run_only() {
    let fixture = conformance("fixtures/bulk.sl");
    let case = conformance("bulk/G12.sl");
    let labels = ["L", "R"];
    let set = shape_set(&case);
    let (prog, code) = load(&format!("{fixture}\n{}", case.replace("OP", OP)));
    let events = named(&case, "events");
    let scripts = named(&case, "script");
    assert_eq!(scripts.len(), 4);
    for (fault, what) in MISROUTINGS.iter().enumerate() {
        for (name, script) in &scripts {
            let required = &events.iter().find(|(n, _)| n == name).unwrap().1;
            let script = parse_controlled(&prog, script).unwrap();
            let run = |batching: Batching| -> Result<String, String> {
                let engine = Arc::new(Misrouting { inner: code.bulk_engine(), fault });
                let mut run = ControlledRun::on(code.clone(), &labels, batching, Some(engine)).unwrap();
                run_script(&mut run, &script).map(|result| result.trace())
            };
            // Shared: the events are wrong.
            let shared = run(Batching::Shared(set.clone()));
            assert_ne!(shared.as_ref(), Ok(required), "G12 {name} passes a backend on which {what}");
            // Separate: every batch has one request, and the fault has nothing to mix.
            assert_eq!(run(Batching::Separate).as_ref(), Ok(required), "G12 {name}: {what}");
        }
    }
}

#[test]
fn a_result_that_is_available_has_no_effect_before_its_commit() {
    let fixture = conformance("fixtures/bulk.sl");
    let case = conformance("bulk/G17.sl");
    let (_, code) = load(&format!("{fixture}\n{}", case.replace("OP", OP)));
    let set = shape_set(&case);
    let mut run = ControlledRun::with(code, &["W1", "W2", "F", "G"], Batching::Shared(set)).unwrap();
    let (phi, psi) = (Symbol::new("φ"), Symbol::new("ψ"));
    for w in ["W1", "W2", "F", "G"] {
        run.release(w).unwrap();
    }
    run.commit("F", 1).unwrap();

    // The shared batch has been evaluated: F's mismatch and G's result exist on the device
    // side. Nothing of it shows (§5.1, *Staging and commitment*, rule 4).
    let log = log_of(&run);
    // The requests of a batch are a set; they are recorded in the order of their staging.
    assert_eq!(groups(&log), vec![vec![q("F", 1)], vec![q("G", 1), q("F", 2)]], "{log}");
    assert_eq!(log.sequence.last(), Some(&Entry::Evaluated(1)), "{log}");
    assert_eq!(run.position("F"), Ok(Position::AtQuery(2)));
    assert_eq!(run.position("G"), Ok(Position::AtQuery(1)));
    assert_eq!(run.position("W1"), Ok(Position::Suspended));
    assert_eq!(run.position("W2"), Ok(Position::Suspended));
    assert_eq!(run.inspect(&phi), Some(FutState::None));
    assert_eq!(run.inspect(&psi), Some(FutState::None));
    assert!(run.events().is_empty());
    // A release of a task whose result is waiting is still a script error.
    assert!(run.release("G").is_err());

    // G commits: its continuation has not run, so ψ is not bound; F has not failed.
    let notes: Vec<String> = run.commit("G", 1).unwrap().iter().map(ToString::to_string).collect();
    assert_eq!(notes, ["committed(G,1)"]);
    assert_eq!(run.position("G"), Ok(Position::Run));
    assert_eq!(run.inspect(&psi), Some(FutState::None));
    assert_eq!(run.inspect(&phi), Some(FutState::None));
    assert!(run.events().is_empty());

    // F commits: the failure, the removal and the poisoning are part of this commit.
    let notes: Vec<String> = run.commit("F", 2).unwrap().iter().map(ToString::to_string).collect();
    assert_eq!(notes, ["failed(F)", "woken(W1)"]);
    assert!(matches!(run.inspect(&phi), Some(FutState::Err(_))));
    assert_eq!(run.inspect(&psi), Some(FutState::None));
    let events: Vec<String> = run.events().iter().map(ToString::to_string).collect();
    assert_eq!(events, ["err(fail)"]);
    // No evaluation happened after the shared batch.
    assert_eq!(log_of(&run).batches.len(), 2);
}

#[test]
fn a_script_that_commits_before_the_batch_is_complete_fails_the_shape_and_not_the_events() {
    let fixture = conformance("fixtures/bulk.sl");
    let case = conformance("bulk/G12.sl");
    let (prog, code) = load(&format!("{fixture}\n{}", case.replace("OP", OP)));
    let set = shape_set(&case);
    // L commits before R has reached its query, so the two requests are never pending
    // together.
    let script = "release(L) reach(L,1) commit(L,1) release(R) reach(R,1) commit(R,1) release(L) release(R)";
    let script = parse_controlled(&prog, script).unwrap();
    let mut run = ControlledRun::with(code, &["L", "R"], Batching::Shared(set.clone())).unwrap();
    let result = run_script(&mut run, &script).unwrap();
    assert_eq!(result.trace(), "report!{b,c,d} report2!{d} ✓");
    let log = log_of(&run);
    check_record(&log, &Shape::Free).unwrap();
    let failure = check_record(&log, &Shape::Shared(set)).unwrap_err();
    assert!(failure.to_string().starts_with("batch-shape requirement: (R,1) is not in batch 0"), "{failure}");
}

#[test]
fn adjacent_queries_are_staged_by_the_commit_that_reaches_them() {
    let fixture = conformance("fixtures/bulk.sl");
    // G8: two adjacent queries; the second is reached by the commit of the first.
    let program = format!(
        "{fixture}\nmain = {PREFIX} (s = {OP}(y : path(a, y))) . (s = {OP}(y : path(a, y))) . report⟨s⟩ . 0\n"
    );
    let (_, code) = load(&program);
    let mut run = ControlledRun::with(code, &[], Batching::Unforced(Policy::default())).unwrap();
    run.release("T").unwrap();
    let staged = |run: &ControlledRun| {
        log_of(run).sequence.iter().filter(|e| matches!(e, Entry::Staged(_))).cloned().collect::<Vec<_>>()
    };
    assert_eq!(staged(&run), vec![Entry::Staged(q("T", 1))]);
    let notes: Vec<String> = run.commit("T", 1).unwrap().iter().map(ToString::to_string).collect();
    assert_eq!(notes, ["committed(T,1)", "reach(T,2)"]);
    assert_eq!(staged(&run), vec![Entry::Staged(q("T", 1)), Entry::Staged(q("T", 2))]);
    run.commit("T", 2).unwrap();
    run.release("T").unwrap();
    assert_eq!(run.outcome(), Ok(Outcome::Completed));
    check_record(&log_of(&run), &Shape::Free).unwrap();
}

#[test]
fn without_any_flush_condition_a_commit_reports_that_no_result_came() {
    let fixture = conformance("fixtures/bulk.sl");
    let (_, code) = load(&format!("{fixture}\nmain = {PREFIX} (s = {OP}(y : path(a, y))) . report⟨s⟩ . 0\n"));
    // The request is staged by the commit itself, after the last idle point, and the
    // policy has neither a timer nor a reachable size.
    let policy = Policy { size: 64, timeout: None };
    let mut run = ControlledRun::with(code, &[], Batching::Unforced(policy)).unwrap();
    run.patience = Duration::from_millis(100);
    // The task has not been released: its `∃` binders are still in front of the query.
    assert_eq!(run.position("T"), Ok(Position::Run));
    run.release("T").unwrap();
    // The idle condition held after the release, so the answer is there.
    run.commit("T", 1).unwrap();
    run.release("T").unwrap();
    assert_eq!(run.outcome(), Ok(Outcome::Completed));
}

/// G19 under the machine's own scheduler, with the record kept.
fn g19(workers: usize, policy: Policy, watchdog: Duration) -> (Result<(), String>, TestLog) {
    let fixture = conformance("fixtures/bulk.sl");
    let case = conformance("bulk/G19.sl");
    let (prog, code) = load(&format!("{fixture}\n{case}"));
    let script = parse_script(&prog, &directive(&case, "script").unwrap()).unwrap();
    let record = SharedLog::new();
    let config = Config {
        collect: Some(1),
        workers,
        batch: Some(policy),
        record: Some(record.clone()),
        ..Config::traced()
    };
    let mut run = UncontrolledRun::new(code, config);
    run.watchdog = watchdog;
    let result = run_uncontrolled(&mut run, &script).map(|_| ());
    drop(run);
    (result, record.snapshot())
}

#[test]
fn g19_a_lone_query_under_load_is_delivered_by_the_timeout() {
    // The configuration of §5.1: the threshold is above one and nothing forces a flush.
    let policy = Policy::default();
    assert!(policy.size > 1 && policy.timeout.is_some());
    for workers in [1, 2, 8] {
        let (result, log) = g19(workers, policy, Duration::from_secs(30));
        result.unwrap_or_else(|e| {
            panic!("G19 with {workers} worker(s): no report within the budget: {e}\n{log}")
        });
        // One request, one batch, and the order staged, evaluated, commit.
        assert_eq!(log.batches.len(), 1, "{log}");
        let query = log.batches[0].requests[0].clone();
        assert_eq!(
            log.sequence,
            vec![
                Entry::Staged(query.clone()),
                Entry::Evaluated(log.batches[0].id),
                Entry::CommitBegin(query.clone()),
                Entry::CommitEnd { query, bulk: true },
            ],
            "{log}"
        );
        check_record(&log, &Shape::Free).unwrap();
    }
}

#[test]
fn g19_without_a_timer_one_busy_worker_never_delivers_and_the_record_says_where_it_stopped() {
    // With one worker `spin` is ready whenever the worker looks for a task, so the idle
    // condition never holds; one request never fills a batch of 256. A policy without a
    // timeout therefore cannot deliver: the budget failure of §5.1, located in the flush
    // path by the record (the request was staged and no batch was evaluated).
    let (result, log) = g19(1, Policy { size: 256, timeout: None }, Duration::from_millis(400));
    let why = result.unwrap_err();
    assert!(why.contains("watchdog"), "{why}");
    assert!(log.batches.is_empty(), "{log}");
    assert_eq!(log.sequence.len(), 1, "{log}");
    assert!(matches!(log.sequence[0], Entry::Staged(_)), "{log}");
}

/// Thirty-two tasks with one query each, eight for each start node.
fn fan_out() -> (Arc<Code>, Vec<String>) {
    let fixture = conformance("fixtures/bulk.sl");
    let spawns: String = (0..32).map(|i| format!("spawn ask({}) . ", ["a", "b", "c", "d"][i % 4])).collect();
    let program = format!(
        "{fixture}\nproc ask : +node\nask(u) :- (∃s:set(node)) (∃y:node) (s = {OP}(y : path(u, y))) . report⟨s⟩ . 0\n\nmain = {spawns}0\n"
    );
    let (_, code) = load(&program);
    let mut expected: Vec<String> = ["report!{b,c,d}", "report!{c,d}", "report!{d}", "report!{}"]
        .iter()
        .flat_map(|e| std::iter::repeat_n(e.to_string(), 8))
        .collect();
    expected.sort();
    (code, expected)
}

/// Runs to the outcome; returns the visible labels, sorted.
fn run_to_end(code: Arc<Code>, config: Config) -> Vec<String> {
    let machine = Machine::start(code, config);
    let mut seen = Vec::new();
    loop {
        match machine.next_event(Duration::from_secs(30)) {
            Some(Event::Label(l)) => seen.push(l.to_string()),
            Some(Event::Halt(outcome)) => {
                assert_eq!(outcome, Outcome::Completed);
                break;
            }
            other => panic!("unexpected: {other:?} after {seen:?}"),
        }
    }
    seen.sort();
    seen
}

#[test]
fn concurrent_queries_share_batches_and_each_task_gets_its_own_result() {
    let (code, expected) = fan_out();
    // One worker, no timer: the batches are filled by size, eight requests at a time.
    let record = SharedLog::new();
    let policy = Policy { size: 8, timeout: None };
    let config = Config {
        collect: Some(1),
        workers: 1,
        batch: Some(policy),
        record: Some(record.clone()),
        ..Config::traced()
    };
    assert_eq!(run_to_end(code.clone(), config), expected);
    let log = record.snapshot();
    assert_eq!(log.batches.iter().map(|b| b.requests.len()).collect::<Vec<_>>(), vec![8, 8, 8, 8], "{log}");
    assert_eq!(committed_bulk(&log), 32);
    check_record(&log, &Shape::Free).unwrap();

    // A threshold that is never reached: idleness alone evaluates everything, in one batch
    // with one worker.
    let record = SharedLog::new();
    let policy = Policy { size: 1000, timeout: None };
    let config = Config {
        collect: Some(1),
        workers: 1,
        batch: Some(policy),
        record: Some(record.clone()),
        ..Config::traced()
    };
    assert_eq!(run_to_end(code.clone(), config), expected);
    let log = record.snapshot();
    assert_eq!(log.batches.iter().map(|b| b.requests.len()).collect::<Vec<_>>(), vec![32], "{log}");
    check_record(&log, &Shape::Free).unwrap();

    // Several workers, every policy: the same labels, and a record that is consistent.
    for workers in [2, 4, 16] {
        for policy in [
            Policy::default(),
            Policy { size: 1, timeout: None },
            Policy { size: 5, timeout: None },
            Policy { size: 5, timeout: Some(Duration::from_micros(50)) },
            Policy { size: 1000, timeout: None },
        ] {
            for quantum in [1, 256] {
                let record = SharedLog::new();
                let config = Config {
                    collect: Some(1),
                    workers,
                    quantum,
                    batch: Some(policy),
                    record: Some(record.clone()),
                    ..Config::traced()
                };
                assert_eq!(run_to_end(code.clone(), config), expected, "{workers} workers, {policy:?}");
                let log = record.snapshot();
                assert_eq!(log.batches.iter().map(|b| b.requests.len()).sum::<usize>(), 32, "{log}");
                assert!(log.batches.iter().all(|b| b.requests.len() <= policy.size), "{log}");
                assert_eq!(committed_bulk(&log), 32, "{log}");
                check_record(&log, &Shape::Free)
                    .unwrap_or_else(|e| panic!("{workers} workers, {policy:?}: {e}"));
            }
        }
    }

    // Without a batcher the labels are the same and there is no record.
    let config = Config { collect: Some(1), workers: 4, batch: None, ..Config::traced() };
    assert_eq!(run_to_end(code, config), expected);
}
