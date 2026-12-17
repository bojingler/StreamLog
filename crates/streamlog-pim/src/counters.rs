//! Counters of a run (`Config::counters`; `streamlog run --counters`, W4): what the run did,
//! for a person tuning a program. Each worker counts in a table of its own, a thread-local,
//! so that counting takes no lock and no atomic; the worker adds its table to the run's
//! totals when it ends. A run that does not ask for counters pays one test per turn and per
//! call or message.

use std::cell::RefCell;
use std::collections::BTreeMap;
use streamlog_core::Symbol;

/// The totals of a run, or what one worker counted.
#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub struct Counters {
    /// Transitions of tasks (the steps of their processes, R-PROC to R-END).
    pub transitions: u64,
    /// Turns: how often a worker took a task from the run queue.
    pub turns: u64,
    /// Calls of each procedure, R-PROC; spawns counted apart.
    pub calls: BTreeMap<Symbol, u64>,
    /// Tasks spawned with each procedure, R-SPAWN.
    pub spawns: BTreeMap<Symbol, u64>,
    /// Messages put into the mailboxes of the channels of each name (the name of the `ν`
    /// that made them: all channels made there count together), R-SEND.
    pub messages: BTreeMap<Symbol, u64>,
    /// Outputs on each environment channel, R-OUT.
    pub outputs: BTreeMap<Symbol, u64>,
    /// Turns that ended with the task in a wait queue of a channel or a future.
    pub suspensions: u64,
    /// Turns that ended with the task parked on an environment channel.
    pub parks: u64,
    /// Turns that ended with the task at a `@gpu all` query, with the batcher.
    pub staged: u64,
    /// Tasks that ended (R-END of a task), or failed.
    pub ended: u64,
}

impl Counters {
    /// Adds another table to this one.
    pub fn add(&mut self, other: &Counters) {
        self.transitions += other.transitions;
        self.turns += other.turns;
        for (mine, theirs) in [
            (&mut self.calls, &other.calls),
            (&mut self.spawns, &other.spawns),
            (&mut self.messages, &other.messages),
            (&mut self.outputs, &other.outputs),
        ] {
            for (k, n) in theirs {
                *mine.entry(k.clone()).or_default() += n;
            }
        }
        self.suspensions += other.suspensions;
        self.parks += other.parks;
        self.staged += other.staged;
        self.ended += other.ended;
    }
}

thread_local! {
    /// The table of this worker, while the run counts.
    static LOCAL: RefCell<Option<Counters>> = const { RefCell::new(None) };
}

/// Starts counting on this thread.
pub(crate) fn start() {
    LOCAL.with(|l| *l.borrow_mut() = Some(Counters::default()));
}

/// Counts on this thread, if it counts.
pub(crate) fn count(f: impl FnOnce(&mut Counters)) {
    LOCAL.with(|l| {
        if let Some(c) = l.borrow_mut().as_mut() {
            f(c);
        }
    });
}

/// What this thread counted; it counts no more.
pub(crate) fn take() -> Option<Counters> {
    LOCAL.with(|l| l.borrow_mut().take())
}
