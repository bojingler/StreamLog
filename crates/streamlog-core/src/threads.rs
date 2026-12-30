//! Work on many items at once, on several threads: for what a program is loaded with, which may be
//! tables of millions of rows, and for the matrices of the bulk engine. The results are in the order
//! of the items, whatever the number of threads, and few items are worked through on the caller's
//! thread.
//!
//! The threads are those of the pool that the process names ([`use_pool`]), or else threads that are
//! started for the work and end with it. To start thirty of them takes about a millisecond on a
//! machine with many cores, longer than a round of a recursion may take.

use std::sync::{Arc, Mutex, OnceLock, PoisonError};

/// Threads that stay.
pub trait Pool: Send + Sync {
    /// Calls `part(0)`, …, `part(n - 1)`, as many of them at the same time as there are threads, and
    /// returns when every call has returned; then a panic of a part is passed on. The calling thread
    /// takes parts too, so that a part may call this again.
    fn run(&self, n: usize, part: &(dyn Fn(usize) + Sync));

    /// Says that the `bytes` bytes from `start` on were just taken from the allocator, and that parts
    /// will write them from one end to the other. Nothing is read or written.
    fn new_memory(&self, start: *const u8, bytes: usize) {
        let _ = (start, bytes);
    }
}

static POOL: OnceLock<fn() -> Arc<dyn Pool>> = OnceLock::new();

/// From now on work is done by the threads of this pool, which `pool` gives; it is first asked when
/// there is work for several threads. The first call in a process decides.
pub fn use_pool(pool: fn() -> Arc<dyn Pool>) {
    let _ = POOL.set(pool);
}

/// The pool of [`use_pool`], if there is one.
pub fn pool() -> Option<Arc<dyn Pool>> {
    POOL.get().map(|pool| pool())
}

/// The fewest items a thread is started for: below that, starting it takes longer.
const PART: usize = 1 << 15;

/// The most threads. The work is reading memory, and more of them wait for it rather than for a
/// core: on a Threadripper of 64 cores four threads read 160 GB a second and all of them 184, and to
/// load ten million rows took as long with 32 threads as with 128, which used almost four times the
/// processors' time (2026-12-26).
const THREADS: usize = 32;

/// The parts that so many items are worth cutting into.
pub fn parts_for(items: usize) -> usize {
    if items < 2 * PART {
        return 1;
    }
    let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
    (items / PART).min(cores).min(THREADS)
}

/// What `f` makes of each piece of work, in their order, as many of them at the same time as there
/// are threads. A panic is passed on.
pub fn at_once<W: Send, R: Send>(work: impl IntoIterator<Item = W>, f: impl Fn(W) -> R + Sync) -> Vec<R> {
    let mut work = work.into_iter();
    let (Some(first), second) = (work.next(), work.next()) else { return Vec::new() };
    let Some(second) = second else { return vec![f(first)] };
    if let Some(pool) = POOL.get() {
        return on(&*pool(), [first, second].into_iter().chain(work), f);
    }
    std::thread::scope(|s| {
        let f = &f;
        let others: Vec<_> = [second].into_iter().chain(work).map(|w| s.spawn(move || f(w))).collect();
        let mut results = vec![f(first)];
        for other in others {
            results.push(other.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)));
        }
        results
    })
}

/// As [`parts_for`], for items of which some take much longer than others: more parts than there are
/// threads, if a pool hands them out.
pub fn uneven_parts_for(items: usize) -> usize {
    let parts = parts_for(items);
    if parts == 1 || POOL.get().is_none() {
        return parts;
    }
    let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
    (items / (PART / 8)).min(4 * cores).max(parts)
}

fn on<W: Send, R: Send>(pool: &dyn Pool, work: impl Iterator<Item = W>, f: impl Fn(W) -> R + Sync) -> Vec<R> {
    // Each part takes its work from its place and leaves there what came of it.
    let places: Vec<Mutex<(Option<W>, Option<R>)>> = work.map(|w| Mutex::new((Some(w), None))).collect();
    pool.run(places.len(), &|k| {
        let at = || places[k].lock().unwrap_or_else(PoisonError::into_inner);
        let work = at().0.take();
        let result = work.map(&f);
        at().1 = result;
    });
    let result =
        |place: Mutex<(Option<W>, Option<R>)>| place.into_inner().unwrap_or_else(PoisonError::into_inner).1;
    places.into_iter().map(|place| result(place).expect("every part has run")).collect()
}

/// What `f` makes of the parts of the items, in their order. `f` gets the place of the first item
/// of its part.
pub fn in_parts<T: Sync, R: Send>(items: &[T], f: impl Fn(usize, &[T]) -> R + Sync) -> Vec<R> {
    let size = items.len().div_ceil(parts_for(items.len())).max(1);
    at_once(items.chunks(size).enumerate(), |(k, part)| f(k * size, part))
}

/// As [`in_parts`], for items that lie in several stretches of about the same length: each part gets some of them.
pub fn in_parts_of<T: Sync, R: Send>(stretches: &[&[T]], f: impl Fn(&[&[T]]) -> R + Sync) -> Vec<R> {
    if let [whole] = stretches {
        return in_parts(whole, |_, part| f(&[part]));
    }
    let items = stretches.iter().map(|stretch| stretch.len()).sum();
    at_once(stretches.chunks(stretches.len().div_ceil(parts_for(items)).max(1)), f)
}

/// As [`in_parts`], for items to be written.
pub fn fill_parts<T: Send, R: Send>(items: &mut [T], f: impl Fn(usize, &mut [T]) -> R + Sync) -> Vec<R> {
    let size = items.len().div_ceil(parts_for(items.len())).max(1);
    at_once(items.chunks_mut(size).enumerate(), |(k, part)| f(k * size, part))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    /// Runs the last part first, all on this thread, and counts them.
    struct Backwards(AtomicUsize);

    impl Pool for Backwards {
        fn run(&self, n: usize, part: &(dyn Fn(usize) + Sync)) {
            self.0.fetch_add(n, Ordering::Relaxed);
            (0..n).rev().for_each(part);
        }
    }

    #[test]
    fn a_pool_does_the_work_and_the_results_are_in_their_order() {
        let pool = Backwards(AtomicUsize::new(0));
        let words = ["a", "bc", "", "def"].map(String::from);
        let lengths = on(&pool, words.into_iter(), |word| (word.len(), word));
        assert_eq!(lengths.iter().map(|(n, _)| *n).collect::<Vec<_>>(), [1, 2, 0, 3]);
        assert_eq!(lengths[3].1, "def");
        assert_eq!(pool.0.into_inner(), 4);
    }

    #[test]
    fn parts_are_in_their_order() {
        let items: Vec<usize> = (0..200_000).collect();
        let parts = in_parts(&items, |start, part| (start, part.to_vec()));
        assert!(parts.iter().all(|(start, part)| part.first() == Some(start)));
        assert!(parts.into_iter().flat_map(|(_, part)| part).eq(items.iter().copied()));
        // In one stretch, in some, and in more than there are threads.
        for size in [items.len(), 70_000, 300] {
            let stretches: Vec<&[usize]> = items.chunks(size).collect();
            let parts = in_parts_of(&stretches, |part| part.concat());
            assert!(parts.into_iter().flatten().eq(items.iter().copied()), "stretches of {size}");
        }
        let mut written = vec![0; items.len()];
        fill_parts(&mut written, |start, piece| {
            piece.iter_mut().enumerate().for_each(|(i, out)| *out = start + i);
        });
        assert_eq!(written, items);
    }
}
