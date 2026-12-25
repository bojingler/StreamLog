//! Who answers the requests of a program with the library module `host` (`lib/host.kl1`;
//! `docs/syntax.md`, *Services of the host*): this machine (`streamlog_host`), or the host of a
//! test. Replies are inputs of the run (§3.2): delivered when the run waits, or as soon as the
//! requester receives with `--inputs eager`.

use crate::arrivals::Arrivals;
use crate::test_host::TestHost;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::Duration;
use streamlog_core::{Program, Term};
pub use streamlog_host::inside::server::{
    Grant, Host, HostConfig, demand_of, draw, in_channel, out_channel, strings,
};

/// Whom a run asks: this machine, with what it is granted, or the host of a test.
#[derive(Clone)]
pub enum Served {
    Machine(HostConfig),
    Test(Arc<Mutex<TestHost>>),
}

/// Who answers the requests of a run: this machine, or the host of a test.
pub enum Answers {
    Machine(Box<Host>),
    Test(Arc<Mutex<TestHost>>),
}

fn lock(host: &Mutex<TestHost>) -> MutexGuard<'_, TestHost> {
    host.lock().unwrap_or_else(PoisonError::into_inner)
}

impl Answers {
    /// Who answers a program that includes the module `host`; `None` for any other. `arrivals` is
    /// where the run waits for its environment.
    pub fn of(prog: &Program, by: Served, arrivals: Arc<Arrivals>) -> Option<Answers> {
        match by {
            // Made for a program that includes the module (`TestHost::of`).
            Served::Test(test) => Some(Answers::Test(test)),
            Served::Machine(config) => {
                Host::of(prog, config, arrivals).map(|host| Answers::Machine(Box::new(host)))
            }
        }
    }

    /// Whether this is the host of a test, whose talk with the program is no part of the trace.
    pub fn is_test(&self) -> bool {
        matches!(self, Answers::Test(_))
    }

    /// [`Host::request`].
    pub fn request(&mut self, prog: &Program, value: &Term) -> Option<String> {
        match self {
            Answers::Machine(host) => host.request(prog, value),
            Answers::Test(host) => {
                lock(host).request(prog, value);
                None
            }
        }
    }

    /// [`Host::take_ready`].
    pub fn take_ready(&mut self, prog: &Program) -> Option<Term> {
        match self {
            Answers::Machine(host) => host.take_ready(prog),
            Answers::Test(host) => lock(host).take_ready(),
        }
    }

    /// [`Host::next_due`]; in a test nobody waits for a time.
    pub fn next_due(&self) -> Option<Duration> {
        match self {
            Answers::Machine(host) => host.next_due(),
            Answers::Test(_) => None,
        }
    }

    /// [`Host::busy`].
    pub fn busy(&self) -> bool {
        match self {
            Answers::Machine(host) => host.busy(),
            Answers::Test(host) => lock(host).busy(),
        }
    }

    /// Everything waits. The clock of a test goes on by itself; for this machine's the run has to
    /// wait, and this is `false`.
    pub fn wait(&mut self, prog: &Program) -> bool {
        match self {
            Answers::Machine(_) => false,
            Answers::Test(host) => {
                lock(host).wait(prog);
                true
            }
        }
    }
}
