//! The memory of buffers that were dropped, used again from step to step: by `cores`
//! ([`crate::cores`]) and by the GPUs ([`crate::queued`]).
//!
//! Every primitive writes its results into new buffers, and a round of an evaluation makes some
//! thirty of them or more. So a buffer that is dropped goes on the shelf, and the next one of about its size
//! takes it, with whatever is written there.
//!
//! The device needs hardly more memory for it: before new memory is taken, the shelf gives
//! back, the oldest first, what would bring the memory of all buffers and of the shelf above
//! the most that the buffers ever needed at one time, and an eighth of that. (A GPU with memory of its
//! own may keep as much again: nobody else needs it, and to give it back takes time.) When an
//! evaluation or a batch is done ([`crate::Device::rest`]), all but [`KEPT`] goes back.

use std::collections::VecDeque;

/// The bytes that may stay on the shelf when nothing is computed.
pub(crate) const KEPT: usize = 4 << 20;

/// What a device may hold beyond what it needs, as a part of that: an eighth, if its memory is that of the machine.
pub(crate) const BEYOND: usize = 8;

/// The elements to ask the system for when `n` are needed: an eighth more at most. A
/// relation that still grows by a little in every round then fits where it was before
/// the last. What is not used of new memory is not touched either.
pub(crate) fn rounded(n: usize) -> usize {
    n.next_multiple_of(1 << (n / 8).max(1).ilog2())
}

#[derive(Debug)]
pub(crate) struct Shelf<S> {
    /// The memory of dropped buffers with its bytes, the one dropped last at the end.
    pub spares: VecDeque<(usize, S)>,
    /// The bytes on the shelf.
    pub spare: usize,
    /// The bytes of the memory that buffers have, and those they asked for, now and at most
    /// since the last [`Shelf::rest`].
    pub lent: usize,
    pub asked: usize,
    pub most: usize,
}

impl<S> Default for Shelf<S> {
    fn default() -> Self {
        Shelf { spares: VecDeque::new(), spare: 0, lent: 0, asked: 0, most: 0 }
    }
}

impl<S> Shelf<S> {
    /// Takes from the shelf, the oldest first, what is above `keep` bytes. Whoever gets it drops it
    /// when the shelf is no longer locked.
    pub fn above(&mut self, keep: usize) -> Vec<S> {
        let mut given = Vec::new();
        while self.spare > keep {
            let Some((bytes, old)) = self.spares.pop_front() else { break };
            self.spare -= bytes;
            given.push(old);
        }
        given
    }

    /// A buffer needs `asked` bytes: the smallest spare that is large enough, but none that is more than
    /// twice too large, among those that are `of_kind`; with its bytes.
    pub fn ask(&mut self, asked: usize, of_kind: impl Fn(&S) -> bool) -> Option<(usize, S)> {
        self.asked += asked;
        self.most = self.most.max(self.asked);
        let fits = |(bytes, spare): &(usize, S)| (asked..=2 * asked).contains(bytes) && of_kind(spare);
        let found = self.spares.iter().enumerate().filter(|(_, s)| fits(s)).map(|(i, s)| (s.0, i)).min();
        let (bytes, spare) = self.spares.remove(found?.1)?;
        self.spare -= bytes;
        self.lent += bytes;
        Some((bytes, spare))
    }

    /// New memory of `bytes` is taken for a buffer that asked: what has to be given back before, so that there
    /// is no more than was needed at one time and the part `1 / beyond` of that.
    pub fn new_memory(&mut self, bytes: usize, beyond: usize) -> Vec<S> {
        self.lent += bytes;
        let room = (self.most + self.most / beyond).saturating_sub(self.lent);
        self.above(room)
    }

    /// The memory of `bytes` of a buffer that asked for `asked` left, and does not come back.
    pub fn left(&mut self, bytes: usize, asked: usize) {
        self.asked -= asked;
        self.lent -= bytes;
    }

    /// The memory of a buffer that is dropped.
    pub fn give(&mut self, bytes: usize, spare: S, asked: usize) {
        self.left(bytes, asked);
        self.spare += bytes;
        self.spares.push_back((bytes, spare));
    }

    /// Nothing is computed any more: what goes back.
    pub fn rest(&mut self) -> Vec<S> {
        self.most = self.asked;
        self.above(KEPT)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_memory_has_room_for_an_eighth_more_at_most() {
        for n in (0..100).chain([1000, 4096, 100_000, 5_100_800, 1 << 28, (1 << 28) + 1]) {
            assert!((n..=n + n / 8).contains(&rounded(n)), "{n}");
        }
    }
}
