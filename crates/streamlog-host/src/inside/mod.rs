//! What the command line of StreamLog takes from this crate and nobody is promised: it may change or go
//! with every version. The interface for hosts is what the crate's first page lists.

pub mod arrivals;
pub mod loading;
pub mod net;
pub mod server;

use crate::{Options, Program, Run, Value};

/// The settings of the runtime behind the options.
pub fn config(options: &mut Options) -> &mut streamlog_pim::Config {
    &mut options.config
}

/// The machine of a run.
pub fn machine(run: &Run) -> &streamlog_pim::Machine {
    run.machine()
}

/// The program as the checker left it.
pub fn program(program: &Program) -> &streamlog_core::Program {
    program.checked()
}

/// A value as a term of the core.
pub fn term(value: &Value) -> &streamlog_core::Term {
    &value.0
}

/// A term of the core as a value: ground, and without channels and futures.
pub fn value(term: streamlog_core::Term) -> Value {
    Value(term)
}
