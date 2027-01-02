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
//! What is counted is what the system's allocator takes for each block that the program asks for: it rounds the size up, and
//! may put something of its own before it. A cell of a list has 48 bytes and takes 64 of most systems, so a count of the
//! bytes asked for would miss a quarter of a long list (as it did until `1.0.0-beta.12`). The allocator also keeps
//! memory that was given back, so the resident size of the process is somewhat larger still. Each thread counts locally and adds its count to the total every
//! 64 KiB, so the total may be off by that much per live thread; the counter costs no
//! shared write on most allocations. When a thread ends, what it has not yet added is added
//! (since 0.3.38): before, threads that came and went left their remainders behind, and a
//! device that started some 1,500 threads a round made the total drift by about 290 KB a
//! round with nothing allocated.
//!
//! What a process holds in the memory of the machine by another way, as the buffers of a GPU that shares it, counts
//! while its [`Beside`] lives.
//!
//! Without [`Counting`] installed, nothing else is counted, and without a limit [`exceeded`] is always `false`.
//!
//! The crate also knows what a process can take from its machine: [`installed`], how much memory there is
//! for it, and [`processors`], how many threads it can run at once.

mod installed;
mod pages;
mod processors;

pub use installed::installed;
pub use pages::{give_back, large_pages};
pub use processors::processors;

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
    /// The bytes this thread allocated, less those it freed, not yet added to the total:
    /// within [`BATCH`] of 0. Or one of [`UNARMED`] and [`FLUSHED`], which lie so far outside
    /// that the one comparison every count makes sends them to the slow path. One
    /// thread-local for both, since finding one is most of what counting costs.
    static LOCAL: Cell<isize> = const { Cell::new(UNARMED) };
    /// Adds this thread's remainder to the total when the thread ends.
    static FLUSH: Flush = const { Flush };
}

/// The thread has not counted yet: its first count registers [`FLUSH`]'s destructor.
const UNARMED: isize = 1 << (isize::BITS - 2);
/// The thread is ending and its remainder is added: every count goes to the total at once.
const FLUSHED: isize = UNARMED + 1;

/// The thread-local whose destructor adds the thread's remainder to the total. [`LOCAL`] has
/// no destructor, so it can be used from this one and after it.
struct Flush;

impl Drop for Flush {
    fn drop(&mut self) {
        IN_USE.fetch_add(LOCAL.replace(FLUSHED), Ordering::Relaxed);
    }
}

/// Whether `count` is a thread's own count that need not go to the total yet.
#[inline]
fn local(count: isize) -> bool {
    (-BATCH..BATCH).contains(&count)
}

/// Adds `change` to the thread's own count, if the thread counts for itself and stays within
/// the batch. `UNARMED` or `FLUSHED` with a change could come near 0 only by a block of a
/// quarter of the address space, which there is with 32 bits, so there the count before the
/// change is looked at too.
#[inline]
fn count(change: isize) -> bool {
    LOCAL.with(|own| {
        let after = own.get().wrapping_add(change);
        let within = local(after) && (cfg!(target_pointer_width = "64") || local(own.get()));
        if within {
            own.set(after);
        }
        within
    })
}

/// The count of a thread that counts for itself, or `None` once the thread is ending. The
/// first call of a thread registers the destructor of [`FLUSH`]. On some systems that
/// allocates, which comes back here: the count is 0 by then, so that allocation is counted
/// as any other and does not register again (std aborts when an allocator registers a
/// destructor from within a registration).
fn own_count() -> Option<isize> {
    if LOCAL.get() == UNARMED {
        LOCAL.set(0);
        if FLUSH.try_with(|_| ()).is_err() {
            IN_USE.fetch_add(LOCAL.replace(FLUSHED), Ordering::Relaxed);
        }
    }
    Some(LOCAL.get()).filter(|own| *own != FLUSHED)
}

/// The bytes that the system's allocator takes for a block of `size` bytes: multiples of 16, and besides Apple's with 8
/// bytes before each block and 32 in all at least, as in the GNU C library. (Those of other systems differ a little.)
#[inline]
fn taken(size: usize) -> usize {
    if cfg!(target_vendor = "apple") {
        size.next_multiple_of(16)
    } else {
        (size + 8).next_multiple_of(16).max(32)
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

/// Bytes of the machine's memory that the process holds and did not get from [`Counting`]: they are in use while this
/// lives. Nothing is refused here; who takes much asks for the [`room`] first.
#[derive(Debug)]
pub struct Beside(isize);

impl Beside {
    pub fn new(bytes: usize) -> Beside {
        let bytes = isize::try_from(bytes).unwrap_or(isize::MAX);
        IN_USE.fetch_add(bytes, Ordering::Relaxed);
        Beside(bytes)
    }
}

impl Drop for Beside {
    fn drop(&mut self) {
        IN_USE.fetch_sub(self.0, Ordering::Relaxed);
    }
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

/// The bytes that may still be taken before [`exceeded`] says so. `None` if there is no limit.
/// Who is about to take a great deal at once, and can do without, asks here first.
pub fn room() -> Option<usize> {
    let soft = SOFT.load(Ordering::Relaxed);
    // Without a limit it is seven eighths of the largest number, or all of it.
    let limited = soft < isize::MAX - isize::MAX / 8;
    limited.then(|| usize::try_from(soft - IN_USE.load(Ordering::Relaxed)).unwrap_or(0))
}

/// Counts an allocation that takes `size` bytes more. `false` if it would pass the limit.
#[inline]
fn grow(size: usize) -> bool {
    // A layout's size is at most `isize::MAX`.
    count(size as isize) || grow_total(size as isize)
}

/// Counts an allocation that the thread's own count does not take.
#[cold]
#[inline(never)]
fn grow_total(size: isize) -> bool {
    let own = own_count();
    // The thread's first count: it may fit now.
    if own.is_some() && count(size) {
        return true;
    }
    let pending = own.unwrap_or(0).saturating_add(size);
    let total = IN_USE.fetch_add(pending, Ordering::Relaxed).saturating_add(pending);
    if total <= LIMIT.load(Ordering::Relaxed) || EXITING.load(Ordering::Relaxed) {
        if own.is_some() {
            LOCAL.set(0);
        }
        return true;
    }
    // Over the limit: this allocation is not made, the earlier ones stay counted.
    IN_USE.fetch_sub(pending, Ordering::Relaxed);
    false
}

/// Counts the release of `size` bytes.
#[inline]
fn shrink(size: usize) {
    if !count(-(size as isize)) {
        shrink_total(size as isize);
    }
}

/// Counts a release that the thread's own count does not take.
#[cold]
#[inline(never)]
fn shrink_total(size: isize) {
    let own = own_count();
    if own.is_some() && count(-size) {
        return;
    }
    IN_USE.fetch_add(own.unwrap_or(0) - size, Ordering::Relaxed);
    if own.is_some() {
        LOCAL.set(0);
    }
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
// the contract allows. The counting touches atomics and a thread-local `Cell` with a constant
// initializer and no destructor, which do not allocate, and once per thread registers the
// destructor of `FLUSH`, guarded against coming back here (`own_count`).
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if !grow(taken(layout.size())) {
            at_limit(layout.size());
            return std::ptr::null_mut();
        }
        // SAFETY: the caller's guarantees for `layout` are those `System.alloc` needs.
        let ptr = unsafe { System.alloc(layout) };
        if ptr.is_null() {
            shrink(taken(layout.size()));
        } else if layout.size() >= pages::LARGE {
            large_pages(ptr, layout.size());
        }
        ptr
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        if !grow(taken(layout.size())) {
            at_limit(layout.size());
            return std::ptr::null_mut();
        }
        // SAFETY: as in `alloc`.
        let ptr = unsafe { System.alloc_zeroed(layout) };
        if ptr.is_null() {
            shrink(taken(layout.size()));
        } else if layout.size() >= pages::LARGE {
            large_pages(ptr, layout.size());
        }
        ptr
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: `ptr` was allocated by this allocator, that is by `System`, with `layout`.
        unsafe { System.dealloc(ptr, layout) };
        shrink(taken(layout.size()));
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let (old, new_taken) = (taken(layout.size()), taken(new_size));
        if new_taken > old && !grow(new_taken - old) {
            at_limit(new_size - layout.size());
            return std::ptr::null_mut();
        }
        // SAFETY: `ptr` was allocated by `System` with `layout`, and the caller's
        // guarantees for `new_size` are those `System.realloc` needs.
        let new = unsafe { System.realloc(ptr, layout, new_size) };
        if new.is_null() {
            if new_taken > old {
                shrink(new_taken - old);
            }
        } else if new_taken < old {
            shrink(old - new_taken);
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
        // Many small blocks, with what the allocator takes for each; when they grow or go, that goes along.
        let before = in_use();
        // (Fewer under Miri, which interprets every one of them.)
        let count = if cfg!(miri) { 1 << 12 } else { 1 << 20 };
        let mut cells: Vec<Vec<u8>> = (0..count).map(|_| Vec::with_capacity(48)).collect();
        let of_cells = count * (size_of::<Vec<u8>>() + taken(48));
        assert!(in_use().abs_diff(before + of_cells) < 1 << 20, "{before} then {}", in_use());
        cells.iter_mut().for_each(|cell| cell.reserve_exact(100));
        let of_cells = count * (size_of::<Vec<u8>>() + taken(100));
        assert!(in_use().abs_diff(before + of_cells) < 1 << 20, "{before} then {}", in_use());
        cells.iter_mut().for_each(Vec::shrink_to_fit);
        drop(cells);
        assert!(in_use().abs_diff(before) < 1 << 20, "{before} then {}", in_use());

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
        let left = room().expect("there is a limit");
        assert!((27 << 20..=28 << 20).contains(&left), "{left}");
        // Past seven eighths: exceeded, and allocations still succeed.
        let most = vec![2u8; 29 << 20];
        assert!(exceeded());
        assert_eq!(room(), Some(0));
        // Past the limit: the allocation fails, which `try_reserve` reports.
        let mut more: Vec<u8> = Vec::new();
        assert!(more.try_reserve_exact(8 << 20).is_err());
        drop(most);
        assert!(!exceeded());
        assert!(more.try_reserve_exact(8 << 20).is_ok());
        more = Vec::new();
        set_soft_limit(in_use() + (1 << 20));
        assert!(!exceeded());
        let past = vec![4u8; 2 << 20];
        assert!(exceeded());
        drop(past);
        // What is held by another way counts while it is held.
        let base = in_use();
        set_limit(Some(base + (32 << 20)));
        let beside = Beside::new(30 << 20);
        assert!(exceeded() && in_use() >= base + (30 << 20));
        assert!(more.try_reserve_exact(8 << 20).is_err());
        drop(beside);
        assert!(!exceeded() && in_use() < base + (1 << 20));
        assert!(more.try_reserve_exact(8 << 20).is_ok());
        drop(more);
        set_limit(None);
        assert_eq!((limit(), room()), (None, None));
    }
}
