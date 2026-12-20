//! The memory limit of a process.
//!
//! A run of a StreamLog program may build terms and spawn tasks without bound, and Rust
//! cannot report a failed allocation: the process aborts. So a process that wants a limit
//! installs [`Counting`] as its global allocator, which counts the bytes in use, and sets
//! the limit with [`set_limit`]:
//!
//! ```text
//! #[global_allocator]
//! static MEMORY: streamlog_memory::Counting = streamlog_memory::Counting;
//! ```
//!
//! The limit works at two levels. When the bytes in use pass seven eighths of the limit,
//! [`exceeded`] says so, and the machines stop at their next safe point: the parallel
//! runtime with a resource stop, the reference machine with `End::Memory`. A single
//! transition may still allocate a great deal before that point is reached (printing a
//! term that shares its subterms, for instance), so at the limit itself every allocation
//! fails: the process aborts, or, if [`exit_at_limit`] was called, it writes a message and
//! exits with the status given, which is what the command line does (status 5, a resource
//! stop).
//!
//! What is counted is what the program asks of the allocator. The system allocator rounds
//! requests up and keeps some memory of its own, so the resident size of the process is
//! somewhat larger. Each thread counts locally and adds its count to the total every
//! 64 KiB, so the total may be off by that much per live thread; the counter costs no
//! shared write on most allocations. When a thread ends, what it has not yet added is added
//! (since 0.3.38): before, threads that came and went left their remainders behind, and a
//! device that started some 1,500 threads a round made the total drift by about 290 KB a
//! round with nothing allocated.
//!
//! Without [`Counting`] installed, nothing is counted and [`exceeded`] is always `false`.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::io::Write;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicIsize, Ordering};

/// The bytes in use, as far as the threads have reported them.
static IN_USE: AtomicIsize = AtomicIsize::new(0);
/// The limit, in bytes: an allocation that would pass it fails.
static LIMIT: AtomicIsize = AtomicIsize::new(isize::MAX);
/// Seven eighths of the limit: past it, [`exceeded`] is `true`.
static SOFT: AtomicIsize = AtomicIsize::new(isize::MAX);
/// Set once the process is exiting at the limit: from then on every allocation succeeds,
/// so that the message can be written and the process can end.
static EXITING: AtomicBool = AtomicBool::new(false);
/// What to do at the limit, if not to fail the allocation: the status and the message.
static AT_LIMIT: OnceLock<(i32, String)> = OnceLock::new();

/// How far a thread's own count may drift before it is added to the total.
const BATCH: isize = 64 << 10;

thread_local! {
    /// The bytes this thread allocated, less those it freed, not yet added to the total.
    static LOCAL: Cell<isize> = const { Cell::new(0) };
    /// Whether this thread's [`Flush`] is armed (see [`arm`]).
    static STATE: Cell<u8> = const { Cell::new(UNARMED) };
    /// Adds this thread's remainder to the total when the thread ends.
    static FLUSH: Flush = const { Flush };
}

/// The states of [`STATE`]. A thread starts `UNARMED`; its first count arms the flush,
/// `ARMING` while the destructor is registered (registering may allocate: those counts must
/// not arm it again); `FLUSHED` once the thread is ending, when every count goes to the
/// total at once.
const UNARMED: u8 = 0;
const ARMING: u8 = 1;
const ARMED: u8 = 2;
const FLUSHED: u8 = 3;

/// The thread-local whose destructor adds the thread's remainder to the total. The other
/// two thread-locals have no destructor, so they can be read from it and after it.
struct Flush;

impl Drop for Flush {
    fn drop(&mut self) {
        STATE.set(FLUSHED);
        IN_USE.fetch_add(LOCAL.replace(0), Ordering::Relaxed);
    }
}

/// Before a thread counts locally: arms its flush the first time. `false` once the thread
/// is ending, when the count goes to the total directly. A thread-local with a destructor
/// registers it at its first use, and on some systems the registration allocates, which
/// comes back here: in state `ARMING` that allocation is counted locally, without arming
/// again (std aborts when an allocator registers a destructor from within a registration).
fn local_counting() -> bool {
    match STATE.get() {
        UNARMED => {
            STATE.set(ARMING);
            let armed = FLUSH.try_with(|_| ()).is_ok();
            STATE.set(if armed { ARMED } else { FLUSHED });
            armed
        }
        FLUSHED => false,
        _ => true,
    }
}

/// The global allocator that counts. It passes every call on to the system allocator.
pub struct Counting;

/// Sets the limit, in bytes, or removes it (`None`). Only allocations made through
/// [`Counting`] are counted.
pub fn set_limit(bytes: Option<usize>) {
    let limit = bytes.map_or(isize::MAX, |b| isize::try_from(b).unwrap_or(isize::MAX));
    SOFT.store(limit - limit / 8, Ordering::Relaxed);
    LIMIT.store(limit, Ordering::Relaxed);
}

/// Sets the point past which [`exceeded`] is `true`, in bytes, instead of seven eighths of
/// the limit; call it after [`set_limit`]. A process that must not reach the limit itself,
/// where allocations fail, sets it well below: a single step of a machine may double the
/// memory in use.
pub fn set_soft_limit(bytes: usize) {
    SOFT.store(isize::try_from(bytes).unwrap_or(isize::MAX), Ordering::Relaxed);
}

/// The limit set by [`set_limit`], if any.
pub fn limit() -> Option<usize> {
    let limit = LIMIT.load(Ordering::Relaxed);
    (limit != isize::MAX).then_some(limit as usize)
}

/// At the limit, instead of failing the allocation (and aborting), write `message` and a
/// newline to standard error and exit with `status`. The first call decides.
pub fn exit_at_limit(status: i32, message: String) {
    let _ = AT_LIMIT.set((status, message));
}

/// The bytes in use, as the threads have reported them so far.
pub fn in_use() -> usize {
    IN_USE.load(Ordering::Relaxed).max(0) as usize
}

/// Whether the bytes in use have passed seven eighths of the limit (or the point set by
/// [`set_soft_limit`]). The machines check this at their safe points and stop.
pub fn exceeded() -> bool {
    IN_USE.load(Ordering::Relaxed) > SOFT.load(Ordering::Relaxed)
}

/// Counts an allocation of `size` bytes. `false` if it would pass the limit.
fn grow(size: usize) -> bool {
    let size = isize::try_from(size).unwrap_or(isize::MAX);
    if !local_counting() {
        let total = IN_USE.fetch_add(size, Ordering::Relaxed).saturating_add(size);
        if total <= LIMIT.load(Ordering::Relaxed) || EXITING.load(Ordering::Relaxed) {
            return true;
        }
        IN_USE.fetch_sub(size, Ordering::Relaxed);
        return false;
    }
    LOCAL.with(|local| {
        let pending = local.get().saturating_add(size);
        if pending < BATCH {
            local.set(pending);
            return true;
        }
        let total = IN_USE.fetch_add(pending, Ordering::Relaxed).saturating_add(pending);
        if total <= LIMIT.load(Ordering::Relaxed) || EXITING.load(Ordering::Relaxed) {
            local.set(0);
            return true;
        }
        // Over the limit: this allocation is not made, the earlier ones stay counted.
        IN_USE.fetch_sub(pending, Ordering::Relaxed);
        local.set(pending - size);
        false
    })
}

/// Counts the release of `size` bytes.
fn shrink(size: usize) {
    let size = isize::try_from(size).unwrap_or(isize::MAX);
    if !local_counting() {
        IN_USE.fetch_sub(size, Ordering::Relaxed);
        return;
    }
    LOCAL.with(|local| {
        let pending = local.get().saturating_sub(size);
        if pending > -BATCH {
            local.set(pending);
        } else {
            IN_USE.fetch_add(pending, Ordering::Relaxed);
            local.set(0);
        }
    });
}

/// An allocation of `size` bytes would pass the limit: exit if the process asked for it,
/// otherwise let the allocation fail.
fn at_limit(size: usize) {
    if let Some((status, message)) = AT_LIMIT.get() {
        EXITING.store(true, Ordering::Relaxed);
        let mut err = std::io::stderr();
        let _ = writeln!(err, "{message}");
        let _ = writeln!(err, "(an allocation of {size} bytes would have passed it)");
        std::process::exit(*status);
    }
}

// SAFETY: every method passes its arguments on to `System`, which implements `GlobalAlloc`,
// and returns what `System` returned, or null when the limit refuses the allocation, which
// the contract allows. The counting touches atomics and thread-local `Cell`s with constant
// initializers and no destructor, which do not allocate, and once per thread registers the
// destructor of `FLUSH`, guarded against coming back here (`local_counting`).
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if !grow(layout.size()) {
            at_limit(layout.size());
            return std::ptr::null_mut();
        }
        // SAFETY: the caller's guarantees for `layout` are those `System.alloc` needs.
        let ptr = unsafe { System.alloc(layout) };
        if ptr.is_null() {
            shrink(layout.size());
        }
        ptr
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        if !grow(layout.size()) {
            at_limit(layout.size());
            return std::ptr::null_mut();
        }
        // SAFETY: as in `alloc`.
        let ptr = unsafe { System.alloc_zeroed(layout) };
        if ptr.is_null() {
            shrink(layout.size());
        }
        ptr
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: `ptr` was allocated by this allocator, that is by `System`, with `layout`.
        unsafe { System.dealloc(ptr, layout) };
        shrink(layout.size());
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let old = layout.size();
        if new_size > old && !grow(new_size - old) {
            at_limit(new_size - old);
            return std::ptr::null_mut();
        }
        // SAFETY: `ptr` was allocated by `System` with `layout`, and the caller's
        // guarantees for `new_size` are those `System.realloc` needs.
        let new = unsafe { System.realloc(ptr, layout, new_size) };
        if new.is_null() {
            if new_size > old {
                shrink(new_size - old);
            }
        } else if new_size < old {
            shrink(old - new_size);
        }
        new
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[global_allocator]
    static MEMORY: Counting = Counting;

    /// One test, since the counter and the limit belong to the whole process.
    #[test]
    fn the_bytes_in_use_are_counted_and_the_limit_is_kept() {
        let before = in_use();
        let block = vec![1u8; 64 << 20];
        let during = in_use();
        assert!(during >= before + (63 << 20), "{before} then {during}");
        drop(block);
        let after = in_use();
        assert!(after < during - (63 << 20), "{during} then {after}");

        // What other threads allocate reaches the total.
        let blocks: Vec<Vec<u8>> = std::thread::scope(|s| {
            let handles: Vec<_> = (0..4).map(|_| s.spawn(|| vec![3u8; 8 << 20])).collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let threads = in_use();
        assert!(threads >= after + (31 << 20), "{after} then {threads}");
        drop(blocks);

        let base = in_use();
        set_limit(Some(base + (32 << 20)));
        assert_eq!(limit(), Some(base + (32 << 20)));
        assert!(!exceeded());
        // Past seven eighths: exceeded, and allocations still succeed.
        let most = vec![2u8; 29 << 20];
        assert!(exceeded());
        // Past the limit: the allocation fails, which `try_reserve` reports.
        let mut more: Vec<u8> = Vec::new();
        assert!(more.try_reserve_exact(8 << 20).is_err());
        drop(most);
        assert!(!exceeded());
        assert!(more.try_reserve_exact(8 << 20).is_ok());
        drop(more);
        set_soft_limit(in_use() + (1 << 20));
        assert!(!exceeded());
        let past = vec![4u8; 2 << 20];
        assert!(exceeded());
        drop(past);
        set_limit(None);
        assert_eq!(limit(), None);
    }
}
