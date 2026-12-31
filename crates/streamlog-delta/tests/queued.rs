//! `Queued`: a device that is waited for only where something is read, on a launcher that does
//! nothing until somebody waits for it, and whose runs can be made to fail then.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use streamlog_core::Symbol;
use streamlog_delta::conformance::{check, constant};
use streamlog_delta::datalog::{Atom, Dense, Rule, Rules, Slot, evaluate, evaluate_from};
use streamlog_delta::kernels::Kernel;
use streamlog_delta::parallel::Launch;
use streamlog_delta::{
    Arg, ColumnEngine, Cpu, Device, Engine, Extensions, Host, Launcher, Parallel, Queued, Request,
};

type Memory = Arc<<Host as Launcher>::Buffer>;
type Step = (Kernel, usize, Vec<u32>, Vec<Memory>, Vec<Memory>);

/// The kernels in Rust, run when somebody waits for them and not before.
#[derive(Default)]
struct Late {
    under_way: Mutex<Vec<Vec<Step>>>,
    /// The runs that were waited for, and the one of them that fails, counted from 1.
    done: AtomicUsize,
    fails: usize,
    /// Every run from that one on fails.
    lost: bool,
    /// How often it was waited for with something under way, and the buffers it has made.
    waits: AtomicUsize,
    made: AtomicUsize,
    /// The elements that its buffers may have together, if there is a bound, and have.
    most: Option<usize>,
    held: Arc<AtomicUsize>,
}

/// A buffer of [`Late`], which counts while it lives.
struct Counted(Memory, usize, Arc<AtomicUsize>);

impl Drop for Counted {
    fn drop(&mut self) {
        self.2.fetch_sub(self.1, Ordering::Relaxed);
    }
}

impl Late {
    fn failing(fails: usize, lost: bool) -> Late {
        Late { fails, lost, ..Late::default() }
    }

    fn counted(&self, len: usize, buffer: <Host as Launcher>::Buffer) -> Counted {
        // An empty buffer has one element on a GPU.
        let len = len.max(1);
        self.made.fetch_add(1, Ordering::Relaxed);
        self.held.fetch_add(len, Ordering::Relaxed);
        Counted(Arc::new(buffer), len, self.held.clone())
    }

    /// Nothing may be read while something is under way: a GPU may be writing it.
    fn quiet(&self) {
        assert!(self.under_way.lock().unwrap().is_empty(), "a buffer is read while kernels run");
    }
}

impl Launcher for Late {
    type Buffer = Counted;

    fn name(&self) -> &str {
        "late"
    }

    fn alloc(&self, len: usize) -> Result<Counted, String> {
        if self.most.is_some_and(|most| self.held.load(Ordering::Relaxed) + len > most) {
            return Err(format!("no memory for {len} elements"));
        }
        Ok(self.counted(len, Host.alloc(len)?))
    }

    fn upload(&self, data: &[u32]) -> Result<Counted, String> {
        Ok(self.counted(data.len(), Host.upload(data)?))
    }

    fn download(&self, buffer: &Counted, len: usize) -> Result<Vec<u32>, String> {
        self.quiet();
        Host.download(&buffer.0, len)
    }

    fn peek(&self, buffer: &Counted, index: usize) -> Result<u32, String> {
        self.quiet();
        Host.peek(&buffer.0, index)
    }

    fn run(&self, launches: &[Launch<'_, Counted>]) -> Result<(), String> {
        let held = |buffers: &[&Counted]| buffers.iter().map(|b| b.0.clone()).collect();
        let steps = launches
            .iter()
            .map(|l| (l.kernel, l.n, l.parameters.clone(), held(&l.inputs), held(&l.outputs)))
            .collect();
        self.under_way.lock().unwrap().push(steps);
        Ok(())
    }

    fn finish(&self) -> Result<(), String> {
        let runs = std::mem::take(&mut *self.under_way.lock().unwrap());
        self.waits.fetch_add(usize::from(!runs.is_empty()), Ordering::Relaxed);
        let mut result = Ok(());
        for run in runs {
            let number = 1 + self.done.fetch_add(1, Ordering::Relaxed);
            if number == self.fails || (self.lost && number > self.fails) {
                // What it was to write stays as it was, and those after it go on with that.
                result = Err(format!("run {number} failed"));
                continue;
            }
            for (kernel, n, parameters, inputs, outputs) in run {
                Host.run(&[Launch {
                    kernel,
                    n,
                    parameters,
                    inputs: inputs.iter().map(|b| &**b).collect(),
                    outputs: outputs.iter().map(|b| &**b).collect(),
                }])?;
            }
        }
        result
    }
}

fn late(on: Late) -> Parallel<Queued<Late>> {
    Parallel(Queued::new(on))
}

/// `path` over a chain of `n` edges by joins, and `far`, which reads it and stays on the device as well.
fn rules(n: usize) -> Rules {
    let (e, p, far) = (Symbol::new("e"), Symbol::new("path"), Symbol::new("far"));
    let atom = |q: &Symbol, x, y| Atom::new(q, vec![Slot::Var(x), Slot::Var(y)]);
    let mut rules = Rules { dense: Dense::Never, ..Rules::default() };
    let edges: Vec<_> = (0..n).map(|i| vec![constant(i), constant(i + 1)]).collect();
    rules.tables.insert(e.clone(), streamlog_core::Table::from(edges).into());
    rules.arity.extend([(e.clone(), 2), (p.clone(), 2), (far.clone(), 2)]);
    rules.rules.push(Rule { head: atom(&p, 0, 1), body: vec![atom(&e, 0, 1)] });
    rules.rules.push(Rule { head: atom(&p, 0, 2), body: vec![atom(&p, 0, 1), atom(&e, 1, 2)] });
    rules.rules.push(Rule { head: atom(&far, 2, 0), body: vec![atom(&p, 0, 1), atom(&p, 1, 2)] });
    rules
}

#[test]
fn a_device_that_is_waited_for_late_passes_the_conformance_tests() {
    let device = late(Late::default());
    assert_eq!(check(&device, 7, 60, 400), Ok(60));
}

/// Evaluations and batches on several threads share a device: each reads its own results, and none reads
/// while the kernels of another run.
#[test]
fn several_threads_share_a_device() {
    let device = &late(Late::default());
    std::thread::scope(|s| {
        let all: Vec<_> = (0..4).map(|k| s.spawn(move || check(device, 100 + k, 12, 300))).collect();
        assert!(all.into_iter().all(|one| one.join().unwrap() == Ok(12)));
    });
}

/// Whichever run fails, and whenever that shows: the whole is an error or right, for whoever reads
/// the relations at once and for whoever leaves them on the device and reads them later. A launcher that has failed
/// once and works again is used again.
#[test]
fn a_run_that_fails_late_is_an_error_and_no_answer() {
    let rules = rules(12);
    let expected = evaluate(&Cpu, &rules).unwrap();
    let ext: Extensions = expected.ext.clone();
    let path = Symbol::new("path");
    let batch: Vec<Request> = (0..9)
        .map(|k| Request {
            pred: path.clone(),
            args: vec![Arg::Const(constant(k)), Arg::Var(0)],
            project: vec![0],
            template: None,
        })
        .collect();
    let answers = ColumnEngine::new(Cpu, &ext).unwrap().evaluate(&batch).unwrap();
    let asked: BTreeSet<Symbol> = [path.clone(), Symbol::new("far")].into();
    let mut codes_of: BTreeMap<Symbol, Vec<u32>> = BTreeMap::new();
    evaluate_from(&Cpu, &rules, &BTreeMap::new(), &asked, &mut |p, columns| {
        codes_of.insert(p.clone(), columns.data().clone());
    })
    .unwrap();
    let count = |lost: bool| {
        let (mut failed, mut kept_and_failed) = (0, 0);
        for fails in 1.. {
            let device = late(Late::failing(fails, lost));
            let first = evaluate(&device, &rules);
            let runs = device.0.launcher().done.load(Ordering::Relaxed);
            match first {
                Ok(found) => assert_eq!(found, expected, "run {fails}"),
                Err(why) => {
                    assert!(why.starts_with("run "), "{why}");
                    failed += 1;
                    assert_eq!(evaluate(&device, &rules).is_ok(), !lost, "run {fails}, again");
                }
            }

            // What stays on the device is told only when it is there.
            let device = late(Late::failing(fails, lost));
            let mut kept = BTreeMap::new();
            let mut keep = |p: &Symbol, columns: streamlog_delta::datalog::Columns<_>| {
                kept.insert(p.clone(), columns);
            };
            if evaluate_from(&device, &rules, &BTreeMap::new(), &asked, &mut keep).is_err() {
                kept_and_failed += 1;
            }
            for (p, columns) in &kept {
                // What was there once is there still, also when the device is lost afterwards.
                let codes = device.download(columns.data(), columns.size());
                assert_eq!(codes.as_ref(), Ok(&codes_of[p]), "`{p}`, run {fails}");
            }

            let device = late(Late::failing(fails, lost));
            match ColumnEngine::new(device, &ext).and_then(|engine| engine.evaluate(&batch)) {
                Ok(found) => assert_eq!(found, answers, "run {fails}"),
                Err(why) => assert!(why.starts_with("run "), "{why}"),
            }
            if runs < fails {
                break;
            }
        }
        (failed, kept_and_failed)
    };
    for lost in [false, true] {
        let (failed, kept) = count(lost);
        assert!(failed > 50 && kept > 50, "{failed} and {kept} evaluations failed");
    }
}

/// Two results are under way when a run fails, as with two evaluations on one device. Whoever reads the
/// one first does not take the failure from the other.
#[test]
fn a_failure_is_told_to_everyone_it_concerns() {
    for fails in 1..=3 {
        let device = late(Late::failing(fails, false));
        let table = device.upload(&[5, 6, 7]).unwrap();
        let first = device.assemble(&[(&table, 0, 3)]).unwrap();
        let second = device.assemble(&[(&table, 1, 2)]).unwrap();
        let made_of_first = device.assemble(&[(&first, 0, 1)]).unwrap();
        let failed = Err(format!("run {fails} failed"));
        assert_eq!(device.download(&second, 2), failed);
        assert_eq!(device.download(&first, 3), failed);
        assert_eq!(device.finished(&made_of_first), Err(format!("run {fails} failed")));
        assert_eq!(device.assemble(&[(&first, 0, 3)]).map(drop), Err(format!("run {fails} failed")));
        // What was there before is there still, and the device goes on.
        let again = device.assemble(&[(&table, 0, 3)]).unwrap();
        assert_eq!(device.download(&again, 3), Ok(vec![5, 6, 7]));
        assert_eq!(device.download(&first, 3), failed);
    }
}

/// A chain makes as many rounds as it has edges. Few of the steps of a round are waited for, and
/// the buffers of one round are those of the next.
#[test]
fn a_round_waits_for_few_steps_and_makes_no_buffers() {
    const ROUNDS: usize = 200;
    let mut rules = rules(ROUNDS);
    rules.rules.pop();
    rules.arity.remove(&Symbol::new("far"));
    let device = late(Late::default());
    let found = evaluate(&device, &rules).unwrap();
    assert_eq!(found.rounds, ROUNDS + 1, "the last one adds nothing");
    let on = device.0.launcher();
    let (waits, made) = (on.waits.load(Ordering::Relaxed), on.made.load(Ordering::Relaxed));
    eprintln!("{waits} waits and {made} buffers in {} rounds", found.rounds);
    // For the digits of the sort, the size of the join, and the number of new rows; with debug assertions the
    // evaluator also looks at a table that is to ascend.
    let a_round = if cfg!(debug_assertions) { 4 } else { 3 };
    assert!((ROUNDS..=a_round * ROUNDS + 10).contains(&waits), "{waits} waits");
    // New ones are made where the relation has grown, and the empty ones of the rounds are uploaded.
    assert!(made < 2 * ROUNDS, "{made} buffers");
    // All of them went back or lie on the shelf, on which little is kept.
    assert!(device.0.spare() <= 4 << 20, "{} bytes", device.0.spare());
    assert_eq!(4 * on.held.load(Ordering::Relaxed), device.0.spare());
}

/// Memory on the shelf is no reason to refuse a buffer.
#[test]
fn what_lies_on_the_shelf_is_given_back_before_a_buffer_is_refused() {
    const MOST: usize = 10_000;
    let device = late(Late { most: Some(MOST), ..Late::default() });
    // Some of all sizes, which no larger buffer can use.
    let table = device.upload(&(0..1000).collect::<Vec<_>>()).unwrap();
    let some: Vec<_> = (1..=12).map(|k| device.assemble(&[(&table, 0, 50 * k)]).unwrap()).collect();
    drop(some);
    let large = device.assemble(&[(&table, 0, 1000); 8]).unwrap();
    assert_eq!(device.download(&large, 1001).unwrap()[1000], 0);
    drop(large);
    let why = device.assemble(&[(&table, 0, 1000); 10]).map(drop).expect_err("more than there is");
    assert_eq!(why, "no memory for 10000 elements");
}
