//! What the command line of StreamLog takes from this crate and nobody is promised: it may change or go
//! with every version. The interface for hosts is what the crate's first page lists.

pub mod arrivals;
pub mod loading;
pub mod net;
pub mod server;

use crate::{Answers, Error, Event, Options, Program, Run, Value};
use arrivals::Arrivals;
use server::Server;
use std::sync::Arc;
use streamlog_core::{ErrorValue, Label, Term};

/// A program compiled, with the extensions of its predicates computed on a device.
#[derive(Clone)]
pub struct Compiled {
    pub code: Arc<streamlog_pim::code::Code>,
    /// The engine of the device for the bulk queries of its runs.
    pub engine: Arc<dyn streamlog_delta::Engine>,
    /// What the device could not do.
    pub note: Option<String>,
}

/// The settings of the runtime behind the options.
pub fn config(options: &mut Options) -> &mut streamlog_pim::Config {
    &mut options.config
}

/// A program that was loaded and checked otherwise, for its runs: it cannot be asked a query.
pub fn loaded(program: streamlog_core::Program, name: &str) -> Program {
    Program::of(program, name)
}

/// The answers of a program that was loaded with a query, whose variables are `vars`.
pub fn answers(program: &streamlog_core::Program, vars: Vec<String>) -> Result<Answers, Error> {
    Answers::of(streamlog_pim::load_asked(program).map_err(Error::Unready)?, vars)
}

/// The program as the checker left it.
pub fn program(program: &Program) -> &streamlog_core::Program {
    program.checked()
}

/// The program compiled for the device of the options, as a start does it.
pub fn compiled(program: &Program, device: Option<&str>) -> Result<Compiled, Error> {
    program.compiled(device)
}

/// Starts a program compiled before, with this server for the module `host` in place of the services of the options.
/// Without one, what the program sends on `host_out` is an output like any other. The news of its network come by
/// `arrivals`.
pub fn start(
    program: &Program,
    options: Options,
    compiled: Compiled,
    server: Option<Box<dyn Server>>,
    arrivals: &Arrivals,
) -> Run {
    Run::begin(program, options, compiled, server, arrivals)
}

/// The machine of a run.
pub fn machine(run: &Run) -> &streamlog_pim::Machine {
    run.machine()
}

/// A value as a term of the core.
pub fn term(value: &Value) -> &Term {
    &value.0
}

/// A term of the core as a value: ground, and without channels and futures.
pub fn value(term: Term) -> Value {
    Value(term)
}

/// The label of an event that is a step of the trace.
pub fn label(event: &Event) -> Option<Label> {
    let error = |value: &Value| ErrorValue::of_term(&value.0);
    Some(match event {
        Event::Output(c, v) => Label::Out(c.symbol().clone(), v.0.clone()),
        Event::Input(c, v) => Label::In(c.symbol().clone(), v.0.clone()),
        Event::Error(e) => Label::Err(error(e)?),
        Event::Caught(e) => Label::Caught(error(e)?),
        Event::Halted(crate::Outcome::Completed) => Label::Halt(streamlog_core::Outcome::Completed),
        Event::Halted(crate::Outcome::Deadlocked) => Label::Halt(streamlog_core::Outcome::Deadlocked),
        _ => return None,
    })
}
