//! The batcher by itself: the three flush conditions of specification §5, the routing of
//! answers, the batch record, and what happens when a device fails.

use std::collections::BTreeMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc::{Receiver, channel};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use streamlog_core::{Ctor, Symbol, Term};
use streamlog_delta::{Answer, Arg, Batcher, Delivery, Engine, Policy, Request, RowEngine, answer};
use streamlog_harness::{Entry, SharedLog};

fn k(i: u32) -> Term {
    Term::Ctor(Ctor { name: Symbol::new(&format!("k{i}")), idx: i }, vec![].into())
}

/// `edge` of the fixture of §5.1, with `a, b, c, d` as `k0 … k3`, and an empty relation.
fn rows() -> Vec<Vec<Term>> {
    vec![vec![k(0), k(1)], vec![k(0), k(2)], vec![k(1), k(2)], vec![k(2), k(3)]]
}

fn engine() -> Arc<dyn Engine> {
    let ext =
        BTreeMap::from([(Symbol::new("edge"), rows().into()), (Symbol::new("none"), Default::default())]);
    Arc::new(RowEngine::new(ext))
}

/// `edge(kᵢ, y)`, projected to `y`.
fn from(i: u32) -> Request {
    Request {
        pred: Symbol::new("edge"),
        args: vec![Arg::Const(k(i)), Arg::Var(1)],
        project: vec![1],
        template: None,
    }
}

fn targets(a: &Answer) -> Vec<Term> {
    a.rows().iter().map(|r| r[0].clone()).collect()
}

type Inbox = Receiver<(u32, Delivery)>;

/// A batcher whose deliveries arrive on a channel, in test mode.
fn batcher(
    engine: Arc<dyn Engine>,
    fallback: Option<Arc<dyn Engine>>,
    policy: Policy,
) -> (Batcher<u32>, Inbox, SharedLog) {
    let (tx, rx) = channel();
    let tx = Mutex::new(tx);
    let log = SharedLog::new();
    let deliver = move |who, delivery| {
        let _ = tx.lock().unwrap().send((who, delivery));
    };
    (Batcher::new(engine, fallback, policy, Some(log.clone()), deliver), rx, log)
}

fn tag(who: u32) -> Option<(String, usize)> {
    Some((format!("T{who}"), 1))
}

const MANUAL: Policy = Policy { size: usize::MAX, timeout: None };
const SOON: Duration = Duration::from_secs(20);

#[test]
fn the_definition_of_an_answer() {
    let edge = rows();
    let req = |args: Vec<Arg>, project: Vec<usize>| Request {
        pred: Symbol::new("edge"),
        args,
        project,
        template: None,
    };
    // Selection by a constant.
    assert_eq!(targets(&answer(&from(0), &edge)), vec![k(1), k(2)]);
    assert!(answer(&from(3), &edge).is_empty());
    // A repeated variable selects the rows with equal components: none in `edge`.
    assert!(answer(&req(vec![Arg::Var(0), Arg::Var(0)], vec![0]), &edge).is_empty());
    let looped = vec![vec![k(0), k(0)], vec![k(0), k(1)], vec![k(1), k(1)]];
    assert_eq!(targets(&answer(&req(vec![Arg::Var(0), Arg::Var(0)], vec![0]), &looped)), vec![k(0), k(1)]);
    // Duplicate projections give one row; the rows are in canonical order.
    assert_eq!(
        targets(&answer(&req(vec![Arg::Var(0), Arg::Var(1)], vec![0]), &edge)),
        vec![k(0), k(1), k(2)]
    );
    assert_eq!(
        targets(&answer(&req(vec![Arg::Var(0), Arg::Var(1)], vec![1]), &edge)),
        vec![k(1), k(2), k(3)]
    );
    // Nothing projected: one empty row if a row matched, none otherwise.
    assert_eq!(answer(&req(vec![Arg::Var(0), Arg::Var(1)], vec![]), &edge).rows(), vec![Vec::<Term>::new()]);
    assert!(answer(&req(vec![Arg::Const(k(3)), Arg::Var(1)], vec![]), &edge).is_empty());
    // An argument that no constant unifies with.
    let void = req(vec![Arg::Void, Arg::Var(1)], vec![1]);
    assert!(void.is_void() && answer(&void, &edge).is_empty());
    // Both columns, in the order of the columns.
    let all = answer(&req(vec![Arg::Var(0), Arg::Var(1)], vec![0, 1]), &edge);
    assert_eq!(all.rows(), edge);
    // An answer is a set whatever order the rows come in.
    let mut shuffled = edge.clone();
    shuffled.reverse();
    shuffled.push(edge[1].clone());
    assert_eq!(Answer::from_rows(shuffled).rows(), edge);
}

#[test]
fn a_full_batch_is_evaluated_at_once_and_each_answer_goes_to_its_own_request() {
    let (b, inbox, log) = batcher(engine(), None, Policy { size: 3, timeout: None });
    b.submit(from(0), tag(0), 0);
    b.submit(from(2), tag(2), 2);
    assert_eq!(b.pending(), 2);
    assert!(inbox.try_recv().is_err(), "nothing is delivered before a flush condition holds");
    b.submit(from(1), tag(1), 1);
    assert_eq!(b.pending(), 0);
    let mut got: Vec<(u32, Vec<Term>)> =
        inbox.try_iter().map(|(who, d)| (who, targets(&d.unwrap()))).collect();
    got.sort_by_key(|(who, _)| *who);
    assert_eq!(got, vec![(0, vec![k(1), k(2)]), (1, vec![k(2)]), (2, vec![k(3)])]);

    let log = log.snapshot();
    assert_eq!(log.batches.len(), 1);
    assert_eq!(log.batches[0].device, "rows");
    assert_eq!(log.batches[0].requests, vec![tag(0).unwrap(), tag(2).unwrap(), tag(1).unwrap()]);
    assert_eq!(log.sequence.last(), Some(&Entry::Evaluated(log.batches[0].id)));
}

#[test]
fn a_lone_request_is_evaluated_when_it_has_waited_for_the_timeout() {
    let timeout = Duration::from_millis(30);
    let (b, inbox, log) = batcher(engine(), None, Policy { size: 64, timeout: Some(timeout) });
    let start = Instant::now();
    b.submit(from(0), tag(0), 0);
    let (who, d) = inbox.recv_timeout(SOON).expect("the timer flushes the batch");
    assert!(start.elapsed() >= timeout, "flushed after {:?}, before the timeout", start.elapsed());
    assert_eq!((who, targets(&d.unwrap())), (0, vec![k(1), k(2)]));
    // The timer serves later requests too, each in a batch of its own here.
    b.submit(from(1), tag(1), 1);
    assert_eq!(inbox.recv_timeout(SOON).map(|(who, _)| who), Ok(1));
    let log = log.snapshot();
    assert_eq!(log.batches.iter().map(|b| b.requests.len()).collect::<Vec<_>>(), vec![1, 1]);
    assert_ne!(log.batches[0].id, log.batches[1].id);
}

#[test]
fn idleness_evaluates_what_is_pending() {
    let (b, inbox, log) = batcher(engine(), None, MANUAL);
    assert!(!b.idle(), "nothing is pending");
    b.submit(from(0), tag(0), 0);
    b.submit(from(1), tag(1), 1);
    assert!(inbox.try_recv().is_err());
    assert!(b.idle());
    assert_eq!(inbox.try_iter().count(), 2);
    assert_eq!(log.snapshot().batches.len(), 1);
    assert!(!b.idle());
}

#[test]
fn a_test_mode_chooses_the_requests_of_a_batch() {
    let (b, inbox, log) = batcher(engine(), None, MANUAL);
    for who in 0..4 {
        b.submit(from(who), tag(who), who);
    }
    assert!(b.is_pending(|who| *who == 3) && !b.is_pending(|who| *who == 7));
    assert_eq!(b.flush_where(|who| *who == 1 || *who == 3), 2);
    let mut got: Vec<u32> = inbox.try_iter().map(|(who, _)| who).collect();
    got.sort_unstable();
    assert_eq!(got, vec![1, 3]);
    assert_eq!(b.pending(), 2);
    let mut left = Vec::new();
    b.for_each_pending(|who| left.push(*who));
    assert_eq!(left, vec![0, 2]);
    assert_eq!(b.flush_where(|who| *who == 9), 0, "an empty selection is no batch");
    assert_eq!(b.flush_where(|_| true), 2);
    let log = log.snapshot();
    let groups: Vec<Vec<String>> =
        log.batches.iter().map(|b| b.requests.iter().map(|(l, _)| l.clone()).collect()).collect();
    assert_eq!(groups, vec![vec!["T1", "T3"], vec!["T0", "T2"]]);
    assert_eq!(log.batches.iter().map(|b| b.id).collect::<Vec<_>>(), vec![0, 1]);
}

/// An engine that fails, or that answers with the wrong number of answers.
struct Broken {
    answers: Option<usize>,
    calls: AtomicUsize,
}

impl Engine for Broken {
    fn device(&self) -> &str {
        "broken"
    }
    fn evaluate(&self, _: &[Request]) -> Result<Vec<Answer>, String> {
        self.calls.fetch_add(1, Ordering::SeqCst);
        match self.answers {
            None => Err("the device was lost".into()),
            Some(n) => Ok(vec![Answer::default(); n]),
        }
    }
}

#[test]
fn a_device_failure_changes_no_result_when_there_is_a_fallback() {
    for answers in [None, Some(1)] {
        let broken = Arc::new(Broken { answers, calls: AtomicUsize::new(0) });
        let (b, inbox, log) = batcher(broken.clone(), Some(engine()), MANUAL);
        b.submit(from(0), tag(0), 0);
        b.submit(from(2), tag(2), 2);
        b.idle();
        let mut got: Vec<(u32, Vec<Term>)> =
            inbox.try_iter().map(|(who, d)| (who, targets(&d.unwrap()))).collect();
        got.sort_by_key(|(who, _)| *who);
        assert_eq!(got, vec![(0, vec![k(1), k(2)]), (2, vec![k(3)])]);
        assert_eq!(broken.calls.load(Ordering::SeqCst), 1);
        // The record names the device that produced the results, and the failure is kept.
        assert_eq!(log.snapshot().batches[0].device, "rows");
        let notes = b.diagnostics();
        assert_eq!(notes.len(), 1);
        assert!(notes[0].contains("`broken` failed on batch 0"), "{notes:?}");
    }
}

#[test]
fn without_a_fallback_a_device_failure_is_reported_to_every_request_and_never_as_an_answer() {
    let broken = Arc::new(Broken { answers: None, calls: AtomicUsize::new(0) });
    let (b, inbox, log) = batcher(broken, None, MANUAL);
    b.submit(from(0), tag(0), 0);
    b.submit(from(1), tag(1), 1);
    b.idle();
    let got: Vec<(u32, Delivery)> = inbox.try_iter().collect();
    assert_eq!(got.len(), 2);
    for (_, d) in got {
        assert!(d.unwrap_err().contains("the device was lost"));
    }
    // No evaluation completed, so the record has no entry.
    assert!(log.snapshot().batches.is_empty());
}

#[test]
fn an_unknown_predicate_is_a_failure_of_the_evaluation() {
    let (b, inbox, _) = batcher(engine(), None, MANUAL);
    let request =
        Request { pred: Symbol::new("nowhere"), args: vec![Arg::Var(0)], project: vec![0], template: None };
    b.submit(request, None, 0);
    b.idle();
    assert!(inbox.try_recv().unwrap().1.is_err());
    // An empty relation is not a failure.
    b.submit(
        Request { pred: Symbol::new("none"), args: vec![Arg::Var(0)], project: vec![0], template: None },
        None,
        1,
    );
    b.idle();
    assert_eq!(inbox.try_recv().unwrap().1, Ok(Answer::default()));
}

#[test]
fn dropping_a_batcher_with_pending_requests_ends_its_timer() {
    let (b, inbox, _) =
        batcher(engine(), None, Policy { size: 64, timeout: Some(Duration::from_secs(3600)) });
    b.submit(from(0), tag(0), 0);
    let start = Instant::now();
    drop(b);
    assert!(start.elapsed() < SOON);
    assert!(inbox.try_recv().is_err(), "a request that was never evaluated is never answered");
}

#[test]
fn requests_from_many_threads_are_each_answered_once() {
    const THREADS: u32 = 8;
    const EACH: u32 = 200;
    let (b, inbox, log) =
        batcher(engine(), None, Policy { size: 16, timeout: Some(Duration::from_millis(2)) });
    let b = Arc::new(b);
    let workers: Vec<_> = (0..THREADS)
        .map(|t| {
            let b = b.clone();
            std::thread::spawn(move || {
                for i in 0..EACH {
                    let who = t * EACH + i;
                    b.submit(from(who % 4), tag(who), who);
                }
            })
        })
        .collect();
    for w in workers {
        w.join().unwrap();
    }
    let mut seen = vec![false; (THREADS * EACH) as usize];
    for _ in 0..THREADS * EACH {
        let (who, d) = inbox.recv_timeout(SOON).expect("every request is answered");
        assert!(!std::mem::replace(&mut seen[who as usize], true), "request {who} was answered twice");
        assert_eq!(d.unwrap(), answer(&from(who % 4), &rows()));
    }
    assert!(inbox.recv_timeout(Duration::from_millis(50)).is_err());
    let log = log.snapshot();
    assert_eq!(log.batches.iter().map(|b| b.requests.len()).sum::<usize>(), (THREADS * EACH) as usize);
    assert!(log.batches.iter().all(|b| b.requests.len() <= 16), "no batch exceeds the threshold");
    assert!(log.batches.iter().any(|b| b.requests.len() > 1), "some requests shared a batch");
}
