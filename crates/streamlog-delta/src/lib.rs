//! Delta: the bulk engine of StreamLog. It evaluates the requests of `@gpu all` queries
//! against `ext(p)` (specification §3.6), in batches (§5), on a device.
//!
//! - [`request`]: what a task asks and what it gets back.
//! - [`engine`]: the interface of an evaluator of batches, and the evaluator over rows of
//!   terms that is the oracle for the others.
//! - [`batcher`]: staging, the flush policy (size, timeout, idleness), delivery, and the
//!   batch record of the test mode.
//! - [`device`]: the device contract of `docs/implementation/device-contract.md`, relational primitives over
//!   buffers of numbers, and the `cpu` device, the oracle for the others.
//! - [`cores`]: the `cores` device, the same primitives on every core of the machine.
//! - [`columnar`]: the engine that evaluates a batch through the primitives of a device.
//! - [`kernels`]: the kernels of the GPU devices, in one source for all of them.
//! - [`parallel`]: the primitives built from those kernels, over the launcher of a GPU
//!   API; and the launcher that runs the kernels on the host.
//! - [`datalog`]: `ext(p)` itself, computed bottom-up through the primitives of a device.
//! - [`demand`]: when only a part of an instance is computed, and [`restrict`], how: a recursion only for
//!   the constants that requests name, or that the rules above it bind.
//! - [`live`]: relations that follow their facts, corrected when some of these come or go, and [`follow`]: which instances are followed so
//!   from one set to the next.
//! - [`elements`]: the tables that calls of `member` make of sets, and how two sets differ.
//! - [`pace`]: what work costs on a device, and where of several it is finished first.
//! - [`conformance`]: the differential tests that a device must pass against `cpu`.
//!
//! The machine that runs the tasks decides what an answer does: the effect of a result
//! happens at the commit of its query and only there (§5.1).

mod apart;
pub mod batcher;
mod chains;
pub mod columnar;
pub mod conformance;
pub mod cores;
pub mod datalog;
pub mod demand;
pub mod device;
pub mod elements;
pub mod engine;
pub mod follow;
mod indexed;
pub mod kernels;
mod lists;
pub mod live;
mod lookups;
mod matrix;
pub mod pace;
pub mod parallel;
pub mod queued;
pub mod request;
pub mod restrict;
mod shelf;
pub mod tuples;
mod walk;

pub use batcher::{Batcher, Delivery, Policy};
pub use columnar::{ColumnEngine, Dictionary};
pub use cores::{Cores, Scoped, Workers};
pub use demand::Demand;
pub use device::{Cpu, Device, Joined, Multiplier, Products, TOO_LARGE, Together, WithProduct};
pub use engine::{
    Cache, Claim, Claimed, Computed, Engine, Instance, InstanceRules, Instances, Kept, RowEngine, Rows,
};
pub use follow::Follow;
pub use pace::{Pace, Trials, Work};
pub use parallel::{Host, Launcher, Parallel};
pub use queued::Queued;
pub use request::{Answer, Arg, Request, Template, answer};
pub use tuples::{Extensions, Tuples, tuple_cmp};
