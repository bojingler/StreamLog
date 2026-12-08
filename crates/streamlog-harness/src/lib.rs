//! The test harnesses of specification §5: scripts and cases shared by every machine.
//!
//! - [`script`]: scripts of the uncontrolled harness (§5.2) and required traces (§5.3).
//! - [`uncontrolled`]: the uncontrolled harness, with the interface a machine's test mode
//!   implements.
//! - [`controlled`]: the controlled harness of §5.1, likewise.
//! - [`record`]: the batch record and the test event sequence of a backend that batches.

pub mod controlled;
pub mod record;
pub mod script;
pub mod uncontrolled;

pub use controlled::{
    Controlled, Notification, Position, Run, Step, parse_controlled, run_default, run_script,
};
pub use record::{Batch, Entry, Query, Shape, ShapeFailure, SharedLog, TestLog, check_record, parse_queries};
pub use script::{Item, parse_event, parse_script};
pub use uncontrolled::{Observation, Uncontrolled, run_uncontrolled};
