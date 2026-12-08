//! The synchronization primitives of the runtime.
//!
//! In a normal build they are those of the standard library. Under `--cfg loom` they are
//! the instrumented ones of the `loom` model checker, which runs a test under every
//! interleaving of their operations (see `model.rs`). Everything the workers share goes
//! through this module, so that the model check covers the code that runs in production.

#[cfg(not(loom))]
pub use std::sync::{
    Condvar, Mutex, MutexGuard, RwLock,
    atomic::{AtomicBool, AtomicU64, Ordering},
};

#[cfg(loom)]
pub use loom::sync::{
    Condvar, Mutex, MutexGuard, RwLock,
    atomic::{AtomicBool, AtomicU64, Ordering},
};
