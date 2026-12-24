//! PSI: the sequential reference machine of StreamLog. It executes the rules of
//! specification §3 literally, one rule per transition, and checks configuration typing
//! (§4.1) after every transition. It is the executable semantics of §6 item 8 and the
//! reference evaluator of §5.1; it is built to be obviously right, not to be fast.

pub mod account;
pub mod canon;
pub mod collect;
pub mod controlled;
pub mod explore;
pub mod ext;
pub mod fair;
pub mod instance;
pub mod machine;
pub mod replay;
pub mod report;
pub mod run;
pub mod search;
pub mod traces;
pub mod uncontrolled;
pub mod validate;

pub use controlled::ControlledRun;
pub use explore::{
    Coverage, Ending, Endless, Exploration, Move, RunEnd, Runs, Script, World, admits, check_script,
    every_run, every_run_in, every_run_with, inspect,
};
pub use machine::{Enabled, Fired, Group, GroupId, Machine, Mailbox, Message, Rule, State, Status, Task};
pub use report::{deadlock_report, interruption_report};
pub use run::{End, Environment, MAX_TASK_NESTING, Schedule, Silent, run, show_trace};
pub use uncontrolled::UncontrolledRun;
pub use validate::{task_typed, validate};
