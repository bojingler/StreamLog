//! The batch record and the test event sequence of specification §5.1 (*Batch shape*,
//! *Batch record*): what a backend that batches must keep in test mode, and the checks
//! the harness makes on it after a run.
//!
//! The record and the sequence are test instrumentation. They are not part of any trace:
//! they contain no label, and no program can read them.

use std::fmt;
use std::sync::{Arc, Mutex, PoisonError};

/// A query of a labelled task: `(task label, query number)`, as in the scripts.
pub type Query = (String, usize);

fn show(q: &Query) -> String {
    format!("({},{})", q.0, q.1)
}

/// One physical evaluation.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Batch {
    /// Distinct for each physical evaluation of the run.
    pub id: u64,
    /// The device on which the batch was evaluated.
    pub device: String,
    /// The requests evaluated together in it.
    pub requests: Vec<Query>,
}

/// An entry of the test event sequence: one totally ordered log, written by the backend
/// and by the harness interface of the machine.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Entry {
    /// A request for the query was staged. Not required by the specification; it lets a
    /// report say how far a request got (G19).
    Staged(Query),
    /// `evaluated(b)`: the physical evaluation of batch `b` has completed and its results
    /// are available.
    Evaluated(u64),
    /// `commit-begin(X, n)`: the command `commit(X, n)` was received.
    CommitBegin(Query),
    /// `commit-end(X, n)`: its transition has been taken. `bulk` says whether the query
    /// went through the batching backend.
    CommitEnd { query: Query, bulk: bool },
}

impl fmt::Display for Entry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Entry::Staged(q) => write!(f, "staged{}", show(q)),
            Entry::Evaluated(b) => write!(f, "evaluated({b})"),
            Entry::CommitBegin(q) => write!(f, "commit-begin{}", show(q)),
            Entry::CommitEnd { query, .. } => write!(f, "commit-end{}", show(query)),
        }
    }
}

/// The batch record together with the test event sequence.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct TestLog {
    pub batches: Vec<Batch>,
    pub sequence: Vec<Entry>,
}

impl fmt::Display for TestLog {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for b in &self.batches {
            let requests: Vec<String> = b.requests.iter().map(show).collect();
            writeln!(f, "batch {} on {}: {{{}}}", b.id, b.device, requests.join(", "))?;
        }
        let sequence: Vec<String> = self.sequence.iter().map(ToString::to_string).collect();
        write!(f, "sequence: {}", sequence.join(" "))
    }
}

/// A log that the backend and the harness interface both append to. The order of the
/// entries is the order of the appends, so it need not be reconstructed from clocks.
#[derive(Clone, Debug, Default)]
pub struct SharedLog(Arc<Mutex<TestLog>>);

impl SharedLog {
    pub fn new() -> SharedLog {
        SharedLog::default()
    }

    fn with<R>(&self, f: impl FnOnce(&mut TestLog) -> R) -> R {
        f(&mut self.0.lock().unwrap_or_else(PoisonError::into_inner))
    }

    pub fn push(&self, entry: Entry) {
        self.with(|log| log.sequence.push(entry));
    }

    /// Records a completed physical evaluation: the entry of the batch record, and
    /// `evaluated(b)` in the sequence.
    pub fn evaluated(&self, batch: Batch) {
        self.with(|log| {
            log.sequence.push(Entry::Evaluated(batch.id));
            log.batches.push(batch);
        });
    }

    /// A copy of the log as it stands.
    pub fn snapshot(&self) -> TestLog {
        self.with(|log| log.clone())
    }
}

/// How the named requests of a case are to be grouped (§5.1, *Batch shape*).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Shape {
    /// The named requests are evaluated together, as one physical batch.
    Shared(Vec<Query>),
    /// Each of the named requests is evaluated in a batch that holds no other request.
    /// With no names: every request of the run.
    Separate(Vec<Query>),
    /// The grouping is the backend's own: no requirement on it.
    Free,
}

/// A failure of the batch-shape requirement. The events of the run may be right all the
/// same: this is reported apart from the semantic criterion.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ShapeFailure(pub String);

impl fmt::Display for ShapeFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "batch-shape requirement: {}", self.0)
    }
}

/// The checks of §5.1 on the record and the sequence of one run:
///
/// - *grouping*: in a shared run the named requests occur in one and the same entry; in a
///   separate run every request occurs in an entry that contains no other; in every run
///   each committed bulk query occurs in exactly one entry;
/// - *timing, every run*: for each committed bulk query in batch `b`, `evaluated(b)`
///   precedes its `commit-end`;
/// - *timing, shared run*: `evaluated(b)` of the shared batch precedes the `commit-begin`
///   of every named query.
pub fn check_record(log: &TestLog, shape: &Shape) -> Result<(), ShapeFailure> {
    let fail = |why: String| Err(ShapeFailure(format!("{why}\n{log}")));
    let position = |wanted: &Entry| log.sequence.iter().position(|e| e == wanted);
    let batches_of =
        |q: &Query| -> Vec<&Batch> { log.batches.iter().filter(|b| b.requests.contains(q)).collect() };

    // Batch identifiers are distinct, and each batch is evaluated exactly once.
    for (i, b) in log.batches.iter().enumerate() {
        if log.batches[..i].iter().any(|other| other.id == b.id) {
            return fail(format!("two entries of the record have the identifier {}", b.id));
        }
        let evaluations = log.sequence.iter().filter(|e| **e == Entry::Evaluated(b.id)).count();
        if evaluations != 1 {
            return fail(format!("batch {} has {evaluations} `evaluated` entries", b.id));
        }
    }

    // Every committed bulk query: exactly one entry, evaluated before the commit ended.
    for (at, entry) in log.sequence.iter().enumerate() {
        let Entry::CommitEnd { query, bulk: true } = entry else { continue };
        let batches = batches_of(query);
        let [batch] = batches.as_slice() else {
            return fail(format!(
                "the committed query {} occurs in {} entries of the record",
                show(query),
                batches.len()
            ));
        };
        match position(&Entry::Evaluated(batch.id)) {
            Some(evaluated) if evaluated < at => {}
            _ => {
                return fail(format!(
                    "commit-end{} does not come after evaluated({})",
                    show(query),
                    batch.id
                ));
            }
        }
    }

    match shape {
        Shape::Free => {}
        Shape::Separate(named) => {
            let shared = |b: &&Batch| {
                b.requests.len() != 1 && (named.is_empty() || named.iter().any(|q| b.requests.contains(q)))
            };
            if let Some(b) = log.batches.iter().find(shared) {
                return fail(format!("batch {} holds {} requests in a separate run", b.id, b.requests.len()));
            }
            if let Some(q) = named.iter().find(|q| batches_of(q).len() != 1) {
                return fail(format!("{} occurs in {} entries of the record", show(q), batches_of(q).len()));
            }
        }
        Shape::Shared(named) => {
            let Some(first) = named.first() else { return Ok(()) };
            let batches = batches_of(first);
            let [batch] = batches.as_slice() else {
                return fail(format!("{} occurs in {} entries of the record", show(first), batches.len()));
            };
            if let Some(missing) = named.iter().find(|q| !batch.requests.contains(q)) {
                return fail(format!(
                    "{} is not in batch {}, which holds {}",
                    show(missing),
                    batch.id,
                    show(first)
                ));
            }
            let Some(evaluated) = position(&Entry::Evaluated(batch.id)) else {
                return fail(format!("batch {} was never evaluated", batch.id));
            };
            for q in named {
                match position(&Entry::CommitBegin(q.clone())) {
                    Some(begin) if evaluated < begin => {}
                    Some(_) => {
                        return fail(format!(
                            "commit-begin{} precedes evaluated({}): the shared batch was not \
                             complete before the first of its commits",
                            show(q),
                            batch.id
                        ));
                    }
                    None => return fail(format!("the named query {} was never committed", show(q))),
                }
            }
        }
    }
    Ok(())
}

/// Parses a batch-shape set as the specification writes it: `{(F,2), (G,1)}`.
pub fn parse_queries(src: &str) -> Result<Vec<Query>, String> {
    let inner = src.trim().trim_start_matches('{').trim_end_matches('}');
    let mut out = Vec::new();
    for part in inner.split(')') {
        let part = part.trim().trim_start_matches(',').trim().trim_start_matches('(');
        if part.is_empty() {
            continue;
        }
        let (label, n) = part.split_once(',').ok_or(format!("`{part}` is not `(label, n)`"))?;
        let n = n.trim().parse().map_err(|_| format!("`{n}` is not a query number"))?;
        out.push((label.trim().to_string(), n));
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn q(label: &str, n: usize) -> Query {
        (label.to_string(), n)
    }

    fn end(label: &str, n: usize) -> Entry {
        Entry::CommitEnd { query: q(label, n), bulk: true }
    }

    fn batch(id: u64, requests: &[Query]) -> Batch {
        Batch { id, device: "cpu".into(), requests: requests.to_vec() }
    }

    /// The shared run of G17: F's first query alone, then F's second and G's together.
    fn shared_g17() -> TestLog {
        TestLog {
            batches: vec![batch(0, &[q("F", 1)]), batch(1, &[q("F", 2), q("G", 1)])],
            sequence: vec![
                Entry::Evaluated(0),
                Entry::CommitBegin(q("F", 1)),
                end("F", 1),
                Entry::Evaluated(1),
                Entry::CommitBegin(q("G", 1)),
                end("G", 1),
                Entry::CommitBegin(q("F", 2)),
                end("F", 2),
            ],
        }
    }

    #[test]
    fn the_shared_run_is_accepted_and_is_not_a_separate_run() {
        let log = shared_g17();
        let named = vec![q("F", 2), q("G", 1)];
        assert_eq!(check_record(&log, &Shape::Shared(named)), Ok(()));
        assert_eq!(check_record(&log, &Shape::Free), Ok(()));
        assert!(check_record(&log, &Shape::Separate(vec![])).is_err());
        assert!(check_record(&log, &Shape::Separate(vec![q("G", 1)])).is_err());
        // A request that the case does not name may share a batch or not.
        assert_eq!(check_record(&log, &Shape::Separate(vec![q("F", 1)])), Ok(()));
        assert!(check_record(&log, &Shape::Separate(vec![q("H", 1)])).is_err());
    }

    #[test]
    fn two_singleton_batches_do_not_pass_as_a_shared_batch() {
        let mut log = shared_g17();
        log.batches = vec![batch(0, &[q("F", 1)]), batch(1, &[q("F", 2)]), batch(2, &[q("G", 1)])];
        log.sequence.insert(4, Entry::Evaluated(2));
        assert_eq!(check_record(&log, &Shape::Separate(vec![])), Ok(()));
        assert_eq!(check_record(&log, &Shape::Separate(vec![q("F", 2), q("G", 1)])), Ok(()));
        let e = check_record(&log, &Shape::Shared(vec![q("F", 2), q("G", 1)])).unwrap_err();
        assert!(e.0.contains("is not in batch"), "{e}");
    }

    #[test]
    fn a_shared_batch_evaluated_after_the_first_commit_began_is_rejected() {
        let mut log = shared_g17();
        // evaluated(1) moves behind commit-begin(G,1).
        log.sequence.swap(3, 4);
        let e = check_record(&log, &Shape::Shared(vec![q("F", 2), q("G", 1)])).unwrap_err();
        assert!(e.0.contains("precedes evaluated(1)"), "{e}");
        // The timing of every run still holds: the commit ended after the evaluation.
        assert_eq!(check_record(&log, &Shape::Free), Ok(()));
    }

    #[test]
    fn a_commit_that_ends_before_its_batch_is_evaluated_is_rejected_in_every_run() {
        let mut log = shared_g17();
        let evaluated = log.sequence.remove(3);
        log.sequence.push(evaluated);
        for shape in [Shape::Free, Shape::Separate(vec![])] {
            let e = check_record(&log, &shape).unwrap_err();
            assert!(e.0.contains("does not come after evaluated(1)"), "{e}");
        }
    }

    #[test]
    fn a_committed_bulk_query_occurs_in_exactly_one_entry() {
        let mut log = shared_g17();
        log.batches.remove(0);
        log.sequence.remove(0);
        assert!(check_record(&log, &Shape::Free).unwrap_err().0.contains("occurs in 0 entries"));

        let mut log = shared_g17();
        log.batches.push(batch(2, &[q("G", 1)]));
        log.sequence.insert(0, Entry::Evaluated(2));
        assert!(check_record(&log, &Shape::Free).unwrap_err().0.contains("occurs in 2 entries"));

        // A commit that did not go through the backend needs no entry.
        let mut log = shared_g17();
        log.sequence.push(Entry::CommitBegin(q("H", 1)));
        log.sequence.push(Entry::CommitEnd { query: q("H", 1), bulk: false });
        assert_eq!(check_record(&log, &Shape::Free), Ok(()));
    }

    #[test]
    fn batch_shape_sets_are_read_as_the_specification_writes_them() {
        assert_eq!(parse_queries("{(F,2), (G,1)}"), Ok(vec![q("F", 2), q("G", 1)]));
        assert_eq!(parse_queries("(L, 1) (R, 1)"), Ok(vec![q("L", 1), q("R", 1)]));
        assert!(parse_queries("{(F)}").is_err());
    }
}
