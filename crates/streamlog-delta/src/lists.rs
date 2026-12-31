//! Lists of numbers that grow, very many of them: one for each constant or each key, most with a few numbers.
//!
//! With a piece of memory for each list, the threads that fill them wait for each other in the allocator of the process: on Linux, with 128 threads,
//! nine tenths of a run were that. So the lists of a block have one store, which one thread at a time enlarges. A list that is full goes to the
//! end of the store with more room than it needs ([`room`]), and what it leaves is given back when the store would have to grow and much of it
//! is empty.
//!
//! In a large recursion these lists are most of what it holds, so they may not take much more than their numbers.

/// Where a list stands in the store of its block: there it has [`room`] for so many numbers. (There are as many as constants, so
/// it has 12 bytes and not 16: the place is in two halves.)
#[derive(Clone, Copy, Debug, Default)]
struct Span {
    at: [u32; 2],
    len: u32,
}

impl Span {
    fn new(at: usize, len: usize) -> Span {
        Span { at: [at as u32, (at as u64 >> 32) as u32], len: len as u32 }
    }

    #[inline]
    fn range(self) -> std::ops::Range<usize> {
        let at = (u64::from(self.at[0]) | u64::from(self.at[1]) << 32) as usize;
        at..at + self.len as usize
    }
}

/// For how many numbers a list of `len` has room: the next power of two, or the middle between two of them.
#[inline]
fn room(len: usize) -> usize {
    len.next_multiple_of(1 << (len / 2).max(1).ilog2())
}

/// Some lists with one store.
#[derive(Clone, Debug, Default)]
pub(crate) struct Block {
    spans: Vec<Span>,
    store: Vec<u32>,
    /// The numbers in all lists.
    count: usize,
}

impl Block {
    pub fn len(&self) -> usize {
        self.spans.len()
    }

    /// The numbers in all lists.
    pub fn count(&self) -> usize {
        self.count
    }

    #[inline]
    pub fn get(&self, i: usize) -> &[u32] {
        &self.store[self.spans[i].range()]
    }

    pub fn each(&self) -> impl Iterator<Item = &[u32]> {
        (0..self.len()).map(|i| self.get(i))
    }

    /// One more list, with these numbers.
    pub fn add(&mut self, numbers: impl ExactSizeIterator<Item = u32>) {
        self.spans.push(Span::default());
        self.extend(self.spans.len() - 1, numbers);
    }

    /// Puts the numbers at the end of a list.
    #[inline]
    pub fn extend(&mut self, i: usize, numbers: impl ExactSizeIterator<Item = u32>) {
        let more = numbers.len();
        let len = self.spans[i].len as usize;
        if room(len) < len + more {
            self.make_room(i, len + more);
        }
        let span = &mut self.spans[i];
        let end = span.range().end;
        self.store[end..end + more].iter_mut().zip(numbers).for_each(|(place, number)| *place = number);
        span.len += more as u32;
        self.count += more;
    }

    /// Room in a list for so many numbers, more than it has room for.
    fn make_room(&mut self, i: usize, numbers: usize) {
        let room_for = room(numbers);
        if self.store.len() + room_for > self.store.capacity() {
            if self.store.len() > self.count + self.count / 2 {
                self.pack(room_for);
            } else {
                self.store.reserve_exact(room_for.max(self.store.len() / 4));
            }
        }
        let own = self.spans[i].range();
        // The last list of the store stays where it is.
        let end = self.store.len();
        let at = if own.start + room(own.len()) == end {
            own.start
        } else {
            self.store.extend_from_within(own.clone());
            end
        };
        self.store.resize(at + room_for, 0);
        self.spans[i] = Span::new(at, own.len());
    }

    /// The lists one after the other in a new store, which has so much room behind them.
    fn pack(&mut self, behind: usize) {
        let all: usize = self.spans.iter().map(|span| room(span.len as usize)).sum();
        let mut store = Vec::with_capacity(all + behind.max(all / 4));
        for span in &mut self.spans {
            let own = span.range();
            *span = Span::new(store.len(), own.len());
            let end = store.len() + room(own.len());
            store.extend_from_slice(&self.store[own]);
            store.resize(end, 0);
        }
        self.store = store;
    }

    /// Each list ascending.
    pub fn sort(&mut self) {
        self.spans.iter().for_each(|span| self.store[span.range()].sort_unstable());
    }
}

/// The blocks that very many lists are cut into, at most.
const BLOCKS: usize = 1024;

/// Lists for the numbers from 0 on, in blocks of as many lists each: a power of two.
#[derive(Clone, Debug, Default)]
pub(crate) struct Lists {
    shift: u32,
    pub blocks: Vec<Block>,
}

impl Lists {
    /// How many of `n` lists are in each block but the last.
    pub fn in_each(n: usize) -> usize {
        n.div_ceil(BLOCKS).next_power_of_two()
    }

    /// As many empty lists.
    pub fn empty(n: usize) -> Lists {
        let block = |k: usize| {
            let lists = Lists::in_each(n).min(n - k * Lists::in_each(n));
            Block { spans: vec![Span::default(); lists], ..Block::default() }
        };
        Lists::of(n, (0..n.div_ceil(Lists::in_each(n))).map(block).collect())
    }

    /// How many lists are in each block but the last.
    pub fn in_each_block(&self) -> usize {
        1 << self.shift
    }

    /// These blocks of [`Lists::in_each`] lists.
    pub fn of(n: usize, blocks: Vec<Block>) -> Lists {
        Lists { shift: Lists::in_each(n).trailing_zeros(), blocks }
    }

    #[inline]
    pub fn get(&self, i: usize) -> &[u32] {
        self.blocks[i >> self.shift].get(i & ((1 << self.shift) - 1))
    }

    /// The numbers in all lists.
    pub fn count(&self) -> usize {
        self.blocks.iter().map(Block::count).sum()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::conformance::Rng;

    #[test]
    fn lists_with_one_store_are_as_those_with_a_store_each() {
        let mut packed = 0;
        for seed in 0..200 {
            let rng = &mut Rng::new(seed);
            let n = 1 + rng.below(40);
            let mut block = Block::default();
            (0..n).for_each(|_| block.add([].into_iter()));
            let mut each: Vec<Vec<u32>> = vec![Vec::new(); n];
            for step in 0..rng.below(600) {
                let numbers: Vec<u32> =
                    (0..rng.below(4) * rng.below(5)).map(|k| (step * 100 + k) as u32).collect();
                if rng.below(50) == 0 {
                    block.add(numbers.iter().copied());
                    each.push(numbers);
                } else {
                    let i = rng.below(each.len()) * usize::from(rng.below(3) > 0);
                    let before = block.store.len();
                    block.extend(i, numbers.iter().copied());
                    each[i].extend(numbers);
                    packed += usize::from(block.store.len() < before);
                }
                assert_eq!(block.count(), each.iter().map(Vec::len).sum::<usize>(), "seed {seed}");
                // What lists have left is given back.
                assert!(block.store.len() <= 4 * block.count() + 40, "seed {seed}: {}", block.store.len());
            }
            assert!(block.each().eq(each.iter().map(|list| &list[..])), "seed {seed}");
            block.sort();
            each.iter_mut().for_each(|list| list.sort_unstable());
            assert!(block.each().eq(each.iter().map(|list| &list[..])), "seed {seed}, sorted");
        }
        assert!(packed > 50, "{packed}");
    }

    #[test]
    fn a_list_has_room_for_its_numbers_and_for_half_as_many_at_most() {
        let rooms: Vec<usize> = (0..18).map(room).collect();
        assert_eq!(rooms, [0, 1, 2, 3, 4, 6, 6, 8, 8, 12, 12, 12, 12, 16, 16, 16, 16, 24]);
        for len in 1..100_000 {
            let room_for = room(len);
            assert!(
                room_for >= len && 2 * room_for <= 3 * len && room(room_for) == room_for,
                "{len}: {room_for}"
            );
        }
    }

    #[test]
    fn a_place_beyond_32_bits_is_kept() {
        for at in [0, 7, u32::MAX as usize, 1 << 32, (5 << 32) + 3] {
            assert_eq!(Span::new(at, 9).range(), at..at + 9);
        }
        assert_eq!(size_of::<Span>(), 12);
    }

    #[test]
    fn a_list_is_found_in_its_block() {
        for (n, in_each) in [(0, 1), (1, 1), (1024, 1), (1025, 2), (3000, 4), (5000, 8)] {
            assert_eq!(Lists::in_each(n), in_each);
            let numbers: Vec<usize> = (0..n).collect();
            let block = |some: &[usize]| {
                let mut block = Block::default();
                some.iter().for_each(|i| block.add([*i as u32, 7].into_iter()));
                block
            };
            let lists = Lists::of(n, numbers.chunks(in_each).map(block).collect());
            assert!(lists.blocks.len() <= BLOCKS && lists.count() == 2 * n);
            assert!((0..n).all(|i| lists.get(i) == [i as u32, 7]));
        }
    }
}
