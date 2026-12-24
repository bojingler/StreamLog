//! Work on many items at once, on threads of its own: for what a program is loaded with, which
//! may be tables of millions of rows. The results are in the order of the items, whatever the
//! number of threads, and few items are worked through on the caller's thread.

/// The fewest items a thread is started for: below that, starting it takes longer.
const PART: usize = 1 << 15;

/// The most threads. The work is reading memory, and more of them wait for it rather than for a
/// core.
const THREADS: usize = 32;

/// The parts that so many items are worth cutting into.
pub fn parts_for(items: usize) -> usize {
    if items < 2 * PART {
        return 1;
    }
    let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
    (items / PART).min(cores).min(THREADS)
}

/// What `f` makes of each piece of work, in their order, each on a thread of its own: the first
/// on this one.
pub fn at_once<W: Send, R: Send>(work: impl IntoIterator<Item = W>, f: impl Fn(W) -> R + Sync) -> Vec<R> {
    let mut work = work.into_iter();
    let (Some(first), second) = (work.next(), work.next()) else { return Vec::new() };
    let Some(second) = second else { return vec![f(first)] };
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

/// What `f` makes of the parts of the items, in their order. `f` gets the place of the first item
/// of its part.
pub fn in_parts<T: Sync, R: Send>(items: &[T], f: impl Fn(usize, &[T]) -> R + Sync) -> Vec<R> {
    let size = items.len().div_ceil(parts_for(items.len())).max(1);
    at_once(items.chunks(size).enumerate(), |(k, part)| f(k * size, part))
}

/// As [`in_parts`], for items to be written.
pub fn fill_parts<T: Send, R: Send>(items: &mut [T], f: impl Fn(usize, &mut [T]) -> R + Sync) -> Vec<R> {
    let size = items.len().div_ceil(parts_for(items.len())).max(1);
    at_once(items.chunks_mut(size).enumerate(), |(k, part)| f(k * size, part))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parts_are_in_their_order() {
        let items: Vec<usize> = (0..200_000).collect();
        let parts = in_parts(&items, |start, part| (start, part.to_vec()));
        assert!(parts.iter().all(|(start, part)| part.first() == Some(start)));
        assert!(parts.into_iter().flat_map(|(_, part)| part).eq(items.iter().copied()));
        let mut written = vec![0; items.len()];
        fill_parts(&mut written, |start, piece| {
            piece.iter_mut().enumerate().for_each(|(i, out)| *out = start + i);
        });
        assert_eq!(written, items);
    }
}
