//! The synchronization primitives of the runtime.
//!
//! In a normal build they are those of the standard library. Under `--cfg loom` they are
//! the instrumented ones of the `loom` model checker, which runs a test under every
//! interleaving of their operations (see `model.rs`). Everything the workers share goes
//! through this module, so that the model check covers the code that runs in production.

#[cfg(not(loom))]
pub use std::sync::{
    Condvar, Mutex, MutexGuard, RwLock,
    atomic::{AtomicBool, AtomicU64, Ordering, fence},
};
#[cfg(not(loom))]
pub use std::thread_local;

#[cfg(loom)]
pub use loom::sync::{
    Condvar, Mutex, MutexGuard, RwLock,
    atomic::{AtomicBool, AtomicU64, Ordering, fence},
};
#[cfg(loom)]
pub use loom::thread_local;

#[cfg(loom)]
pub use loom::thread::yield_now as pause;
#[cfg(not(loom))]
pub use std::hint::spin_loop as pause;

/// A lock for what is held briefly and never waited for with a condition variable, such as a
/// future or a channel, of which there are millions. On macOS a `Mutex` of the standard library is
/// one of the system's, made and freed on the heap for each: to make one and lock it once takes
/// ten times as long as with an `RwLock`, which is a word (2026-12-24, M4 Max: 23.5 ns and 2.5 ns).
/// Under Linux they take the same time, and a `Mutex` is the smaller one.
#[cfg(any(loom, not(target_os = "macos")))]
pub type Latch<T> = Mutex<T>;
#[cfg(all(not(loom), target_os = "macos"))]
pub struct Latch<T>(RwLock<T>);

#[cfg(all(not(loom), target_os = "macos"))]
impl<T> Latch<T> {
    pub fn new(value: T) -> Latch<T> {
        Latch(RwLock::new(value))
    }
}

/// On a cache line of its own (two on x86, which fetches them in pairs), for what one worker
/// writes while others read or write what would lie beside it.
#[repr(align(128))]
#[derive(Default)]
pub struct Apart<T>(pub T);

impl<T> std::ops::Deref for Apart<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.0
    }
}

/// What can be locked for one holder. A panic of another holder does not make the data unusable
/// here.
pub trait Lock {
    type Guard<'a>
    where
        Self: 'a;
    fn guard(&self) -> Self::Guard<'_>;
}

impl<L: Lock> Lock for Apart<L> {
    type Guard<'a>
        = L::Guard<'a>
    where
        L: 'a;
    fn guard(&self) -> L::Guard<'_> {
        self.0.guard()
    }
}

impl<T> Lock for Mutex<T> {
    type Guard<'a>
        = MutexGuard<'a, T>
    where
        T: 'a;
    fn guard(&self) -> MutexGuard<'_, T> {
        self.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
    }
}

#[cfg(all(not(loom), target_os = "macos"))]
impl<T> Lock for Latch<T> {
    type Guard<'a>
        = std::sync::RwLockWriteGuard<'a, T>
    where
        T: 'a;
    fn guard(&self) -> Self::Guard<'_> {
        self.0.write().unwrap_or_else(std::sync::PoisonError::into_inner)
    }
}
