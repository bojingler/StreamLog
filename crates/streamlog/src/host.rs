//! Who answers the requests of a program with the library module `host` (`lib/host.kl1`;
//! `docs/reference/host-protocol.md`, *Services of the host*): this machine (`streamlog_host`), or the host of a
//! test. Replies are inputs of the run (§3.2): delivered when the run waits, or as soon as the
//! requester receives with `--inputs eager`.

use crate::arrivals::Arrivals;
use crate::test_host::TestHost;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::Duration;
use streamlog_core::{Program, Term};
pub use streamlog_host::inside::server::{
    Grant, Host, HostConfig, SEED, Server, demand_of, draw, in_channel, out_channel, strings,
};

/// Whom a run asks: this machine, with what it is granted, or the host of a test.
#[derive(Clone)]
pub enum Served {
    Machine(HostConfig),
    Test(Arc<Mutex<TestHost>>),
}

impl Served {
    /// Who answers a program that includes the module `host`; `None` for any other. `arrivals` is
    /// where its news come.
    pub fn server(self, prog: &Program, arrivals: Arc<Arrivals>) -> Option<Box<dyn Server>> {
        match self {
            // Made for a program that includes the module (`TestHost::of`).
            Served::Test(test) => Some(Box::new(OfTest(test))),
            Served::Machine(config) => {
                Host::of(prog, config, arrivals).map(|host| Box::new(host) as Box<dyn Server>)
            }
        }
    }

    /// Whether this is the host of a test, whose talk with the program is no part of the trace.
    pub fn is_test(&self) -> bool {
        matches!(self, Served::Test(_))
    }
}

/// The host of a test in a run; whoever judges the test looks at it when the run is over.
struct OfTest(Arc<Mutex<TestHost>>);

impl OfTest {
    fn host(&self) -> MutexGuard<'_, TestHost> {
        self.0.lock().unwrap_or_else(PoisonError::into_inner)
    }
}

impl Server for OfTest {
    fn request(&mut self, prog: &Program, value: &Term) -> Option<String> {
        self.host().request(prog, value);
        None
    }

    fn take_ready(&mut self, _prog: &Program) -> Option<Term> {
        self.host().take_ready()
    }

    fn not_taken(&mut self, reply: Term) {
        self.host().not_taken(reply);
    }

    fn has_ready(&self) -> bool {
        self.host().has_ready()
    }

    /// In a test nobody waits for a time.
    fn next_due(&self) -> Option<Duration> {
        None
    }

    fn busy(&self) -> bool {
        self.host().busy()
    }

    /// The clock of a test goes on by itself.
    fn wait(&mut self, prog: &Program) -> bool {
        self.host().wait(prog);
        true
    }
}

/// What a server had to tell, as a line of standard error.
pub fn told(note: &str) -> String {
    match note.strip_prefix(SEED) {
        Some(seed) => format!("streamlog: {note} (--seed {seed} repeats them)\n"),
        None => format!("streamlog: {note}\n"),
    }
}
