//! Lists of numbers that grow, very many of them: one for each constant or each key, most with a few numbers.
//!
//! With a piece of memory for each list, the threads that fill them wait for each other in the allocator of the process: on Linux, with 128 threads,
//! nine tenths of a run were that. So the lists of a block have one store, which one thread at a time enlarges. A list that is full goes to the
//! end of the store with room for as many numbers again, and what it leaves is given back when the store would have to grow and is half empty.

/// Where a list stands in the store of its block, and for how many numbers it has room there.
#[derive(Clone, Copy, Debug, Default)]
struct Span {
    at: usize,
    len: u32,
    room: u32,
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
        let Span { at, len, .. } = self.spans[i];
        &self.store[at..at + len as usize]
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
        if ((self.spans[i].room - self.spans[i].len) as usize) < more {
            self.make_room(i, more);
        }
        let span = &mut self.spans[i];
        let end = span.at + span.len as usize;
        self.store[end..end + more].iter_mut().zip(numbers).for_each(|(place, number)| *place = number);
        span.len += more as u32;
        self.count += more;
    }

    /// Room for so many more numbers in a list, and for as many as it has.
    fn make_room(&mut self, i: usize, more: usize) {
        let len = self.spans[i].len as usize;
        let room = (len + more).max(2 * len);
        if self.store.len() + room > self.store.capacity() && self.store.len() > 2 * self.count {
            self.pack();
        }
        let Span { at, room: before, .. } = self.spans[i];
        // The last list of the store stays where it is.
        let end = self.store.len();
        let at = if at + before as usize == end {
            at
        } else {
            self.store.extend_from_within(at..at + len);
            end
        };
        self.store.resize(at + room, 0);
        self.spans[i] = Span { at, len: len as u32, room: room as u32 };
    }

    /// The lists one after the other in a new store.
    fn pack(&mut self) {
        let mut store = Vec::with_capacity(self.count + self.count / 2);
        for span in &mut self.spans {
            let at = store.len();
            store.extend_from_slice(&self.store[span.at..span.at + span.len as usize]);
            *span = Span { at, len: span.len, room: span.len };
        }
        self.store = store;
    }

    /// Each list ascending.
    pub fn sort(&mut self) {
        for Span { at, len, .. } in &self.spans {
            self.store[*at..*at + *len as usize].sort_unstable();
        }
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
                assert!(block.store.len() <= 5 * block.count() + 40, "seed {seed}: {}", block.store.len());
            }
            assert!(block.each().eq(each.iter().map(|list| &list[..])), "seed {seed}");
            block.sort();
            each.iter_mut().for_each(|list| list.sort_unstable());
            assert!(block.each().eq(each.iter().map(|list| &list[..])), "seed {seed}, sorted");
        }
        assert!(packed > 50, "{packed}");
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
