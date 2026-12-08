//! The reference machine under the uncontrolled harness of specification §5.2: one run
//! under a seeded random scheduler. (Exhaustive exploration of every interleaving is in
//! [`crate::explore`]; this is the single-run form that every machine provides.)

use crate::explore::inspect;
use crate::machine::{Enabled, Machine, State};
use crate::validate::validate;
use streamlog_core::{FutState, Symbol, TaskId, Term};
use streamlog_harness::{Observation, Uncontrolled};

/// A run of a program on the reference machine, seen through the uncontrolled harness.
pub struct UncontrolledRun<'m, 'p> {
    machine: &'m Machine<'p>,
    pub state: State,
    rng: u64,
    halted: bool,
    /// Steps `observe` may take before it reports "no observation within budget".
    pub budget: usize,
    /// Whether configuration typing (§4.1) is checked after every transition.
    pub validating: bool,
}

impl<'m, 'p> UncontrolledRun<'m, 'p> {
    pub fn new(machine: &'m Machine<'p>, seed: u64) -> UncontrolledRun<'m, 'p> {
        UncontrolledRun {
            machine,
            state: machine.initial(),
            rng: seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1,
            halted: false,
            budget: 1_000_000,
            validating: true,
        }
    }

    fn random(&mut self, n: usize) -> usize {
        let mut x = self.rng;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.rng = x;
        (x % n as u64) as usize
    }

    fn check(&self, what: &str) -> Result<(), String> {
        if self.validating {
            validate(self.machine, &self.state)
                .map_err(|why| format!("configuration typing fails after {what}: {why}"))
        } else {
            Ok(())
        }
    }
}

impl Uncontrolled for UncontrolledRun<'_, '_> {
    fn observe(&mut self) -> Result<Observation, String> {
        if self.halted {
            return Err("the run has already halted".into());
        }
        for _ in 0..self.budget {
            if let Some(outcome) = self.machine.halt(&self.state) {
                self.halted = true;
                return Ok(Observation::Outcome(outcome));
            }
            let all = self.machine.enabled_all(&self.state);
            if let Some((id, Enabled::Stuck(why))) = all.iter().find(|(_, e)| matches!(e, Enabled::Stuck(_)))
            {
                return Err(format!("task {id} is stuck: {why}"));
            }
            let ready: Vec<&TaskId> =
                all.iter().filter(|(_, e)| matches!(e, Enabled::Step(_))).map(|(id, _)| id).collect();
            if ready.is_empty() {
                return Ok(Observation::Quiescent);
            }
            let actor = ready[self.random(ready.len())].clone();
            let fired = self.machine.step(&mut self.state, &actor, None)?;
            self.check(&format!("{:?} of task {actor}", fired.rule))?;
            if fired.label.is_visible() {
                return Ok(Observation::Event(fired.label));
            }
        }
        Err(format!("no observation within the budget of {} steps", self.budget))
    }

    fn input(&mut self, channel: &Symbol, value: &Term) -> Result<(), String> {
        let receivers: Vec<TaskId> = self
            .machine
            .enabled_all(&self.state)
            .into_iter()
            .filter(|(_, e)| matches!(e, Enabled::Input(c) if c == channel))
            .map(|(id, _)| id)
            .collect();
        if receivers.is_empty() {
            return Err(format!("no task is receiving on `{channel}`"));
        }
        let actor = receivers[self.random(receivers.len())].clone();
        self.machine.step(&mut self.state, &actor, Some(value))?;
        self.check(&format!("the input on `{channel}`"))
    }

    fn inspect(&self, future: &Symbol) -> Option<FutState> {
        inspect(&self.state, future)
    }
}
