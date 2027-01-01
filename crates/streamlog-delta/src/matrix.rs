//! Bit matrices on the host: what the dense plan of `ext(p)` ([`crate::datalog::Dense`]) keeps
//! between its products, and the products that are not worth a device.
//!
//! A matrix of `n` columns is `n` rows of `w = ⌈n/32⌉` elements, laid out as `Device::product`
//! takes it. A relation that is multiplied again and again and has fewer pairs than its matrix
//! has elements is kept as a list of its bits ([`List`]) instead: a product then looks at the bits
//! and at nothing else.
//!
//! Between two rounds only the rows are looked at that a round adds to ([`Sum`]): the last rounds of
//! a long recursion change a few rows of a large matrix.
//!
//! Large matrices are worked on by several threads, each on rows of its own; the results do not
//! depend on their number.

use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use streamlog_core::threads::{at_once, parts_for, uneven_parts_for};

/// So many elements of a matrix are worth one item of [`parts_for`]: they are looked at in the
/// order in which they lie, many at a time.
pub(crate) const ELEMENTS: usize = 8;

/// `n` rows of `w` elements.
pub(crate) struct Bits {
    pub n: usize,
    pub w: usize,
    pub data: Vec<u32>,
}

/// `f` on some rows at a time of a matrix, of another one, and of what there is for each row, on
/// as many threads as it is worth to look at so many elements. `f` gets the place of the first row.
/// A few rows may hold most of the bits, so there are more parts than threads: with as many parts as
/// threads, 5 of 32 were at work on average in a graph of friendships.
fn by_rows<T: Send>(
    a: &mut Bits,
    b: Option<&mut Bits>,
    each: &mut [T],
    elements: usize,
    f: impl Fn(usize, &mut [u32], &mut [u32], &mut [T]) + Sync,
) {
    let rows = a.n.div_ceil(uneven_parts_for(elements / ELEMENTS)).max(1);
    let size = rows * a.w.max(1);
    let mut others = b.map(|b| b.data.chunks_mut(size));
    let parts = a.data.chunks_mut(size).zip(each.chunks_mut(rows)).enumerate();
    let parts = parts.map(|(k, (part, each))| {
        let other = others.as_mut().and_then(Iterator::next).unwrap_or_default();
        (k * rows, part, other, each)
    });
    at_once(parts.collect::<Vec<_>>(), |(first, a, b, each)| f(first, a, b, each));
}

/// The places of the bits of a row, ascending.
fn places(row: &[u32]) -> impl Iterator<Item = usize> {
    row.iter().enumerate().flat_map(|(e, word)| {
        let mut bits = *word;
        std::iter::from_fn(move || {
            (bits != 0).then(|| {
                let place = e * 32 + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                place
            })
        })
    })
}

impl Bits {
    pub fn empty(n: usize) -> Bits {
        let w = n.div_ceil(32);
        Bits { n, w, data: vec![0; n * w] }
    }

    #[cfg(test)]
    pub fn of(n: usize, pairs: impl Iterator<Item = (usize, usize)>) -> Bits {
        let mut m = Bits::empty(n);
        pairs.for_each(|(i, j)| m.data[i * m.w + j / 32] |= 1 << (j % 32));
        m
    }

    /// The matrix of a relation over the domain, from its two columns, the first ascending.
    pub fn of_relation(domain: &Domain, (first, second): (&[u32], &[u32])) -> Bits {
        let mut m = Bits::empty(domain.constants.len());
        let w = m.w;
        // Parts of about as many pairs, each with whole rows of the matrix.
        let size = first.len().div_ceil(parts_for(first.len())).max(1);
        let mut parts = Vec::new();
        let mut rows = &mut m.data[..];
        let (mut from, mut row) = (0, 0);
        while from < first.len() {
            let last = first[(from + size - 1).min(first.len() - 1)];
            let end = from + first[from..].partition_point(|c| *c <= last);
            let after = domain.place(last) + 1;
            let (part, others) = std::mem::take(&mut rows).split_at_mut((after - row) * w);
            rows = others;
            parts.push((row, part, &first[from..end], &second[from..end]));
            (from, row) = (end, after);
        }
        at_once(parts, |(row, data, first, second)| {
            for (i, j) in domain.pairs((first, second)) {
                data[(i - row) * w + j / 32] |= 1 << (j % 32);
            }
        });
        m
    }

    pub fn has(&self, i: usize, j: usize) -> bool {
        self.data[i * self.w + j / 32] >> (j % 32) & 1 == 1
    }

    pub fn row(&self, i: usize) -> &[u32] {
        &self.data[i * self.w..(i + 1) * self.w]
    }

    /// How many bits each row has.
    pub fn rows(&self) -> Vec<u64> {
        (0..self.n).map(|i| count(self.row(i))).collect()
    }

    /// The counts of 32 columns are added up at once, as binary numbers of `PLACES` places: one
    /// word holds the same place of all 32. Before they could overflow they are added to the sums.
    fn columns_added(&self) -> Vec<u64> {
        const PLACES: usize = 8;
        let mut counts = vec![0u64; self.w * 32];
        let mut places = vec![0u32; PLACES * self.w];
        for rows in self.data.chunks(((1 << PLACES) - 1) * self.w) {
            places.fill(0);
            let mut carry = vec![0u32; self.w];
            for row in rows.chunks_exact(self.w) {
                carry.copy_from_slice(row);
                for place in places.chunks_exact_mut(self.w) {
                    for (sum, carry) in place.iter_mut().zip(&mut carry) {
                        (*sum, *carry) = (*sum ^ *carry, *sum & *carry);
                    }
                }
            }
            for (p, place) in places.chunks_exact(self.w).enumerate() {
                for (word, counts) in place.iter().zip(counts.chunks_exact_mut(32)) {
                    counts.iter_mut().enumerate().for_each(|(j, n)| *n += u64::from(word >> j & 1) << p);
                }
            }
        }
        counts.truncate(self.n);
        counts
    }

    /// The matrix with rows and columns exchanged.
    pub fn transposed(&self) -> Bits {
        let mut out = Bits::empty(self.n);
        let w = self.w.max(1);
        // Blocks of 32 rows and 32 columns, so a part has whole blocks of rows.
        let blocks = self.w.div_ceil(parts_for(self.data.len() / ELEMENTS)).max(1);
        at_once(out.data.chunks_mut(blocks * 32 * w).enumerate(), |(k, part)| {
            for (r, rows) in part.chunks_mut(32 * w).enumerate() {
                let r = k * blocks + r;
                for c in 0..w {
                    let mut block = [0; 32];
                    let lines = self.data.iter().skip(c * 32 * w + r).step_by(w);
                    block.iter_mut().zip(lines).for_each(|(x, y)| *x = *y);
                    transpose(&mut block);
                    rows.iter_mut().skip(c).step_by(w).zip(block).for_each(|(x, y)| *x = y);
                }
            }
        });
        out
    }

    /// The set bits `(i, j)`, row by row and each row in ascending order, as the constants
    /// `domain[i]` and `domain[j]`: a column of the first ones and one of the second. `counts` are
    /// the bits of the rows.
    pub fn pairs(&self, domain: &[u32], counts: &[u64], mut first: &mut [u32], mut second: &mut [u32]) {
        // Parts of about as many pairs, each with whole rows.
        let size = first.len().div_ceil(parts_for(first.len())).max(1);
        let mut parts = Vec::new();
        let (mut from, mut pairs) = (0, 0);
        for (i, count) in counts.iter().enumerate() {
            pairs += *count as usize;
            if pairs >= size || i + 1 == self.n {
                let (a, others) = std::mem::take(&mut first).split_at_mut(pairs);
                first = others;
                let (b, others) = std::mem::take(&mut second).split_at_mut(pairs);
                second = others;
                parts.push((from..i + 1, a, b));
                (from, pairs) = (i + 1, 0);
            }
        }
        at_once(parts, |(rows, first, second)| {
            let mut k = 0;
            for i in rows {
                let start = k;
                for (word, constants) in self.row(i).iter().zip(domain.chunks(32)) {
                    if *word == u32::MAX {
                        second[k..k + 32].copy_from_slice(constants);
                        k += 32;
                        continue;
                    }
                    let mut bits = *word;
                    while bits != 0 {
                        second[k] = constants[bits.trailing_zeros() as usize];
                        k += 1;
                        bits &= bits - 1;
                    }
                }
                first[start..k].fill(domain[i]);
            }
        });
    }
}

/// The sum of the products of a round. A round may add to a few rows of a large matrix only: no
/// step looks at the others.
pub(crate) struct Sum {
    pub bits: Bits,
    /// How many bits each row has; while products are added, one for a row that something was
    /// added to.
    pub counts: Vec<u64>,
}

impl Sum {
    pub fn of(bits: Bits) -> Sum {
        Sum { counts: bits.rows(), bits }
    }

    pub fn empty(n: usize) -> Sum {
        Sum { bits: Bits::empty(n), counts: vec![0; n] }
    }

    /// The places of the bits of row `i`, ascending.
    pub fn places(&self, i: usize) -> impl Iterator<Item = usize> + '_ {
        places(if self.counts[i] > 0 { self.bits.row(i) } else { &[] })
    }

    /// How many of the `ones` bits each column has.
    pub fn columns(&self, ones: usize) -> Vec<u64> {
        // From about one bit in eight on, to add whole words is less work than to look at the bits.
        if ones / 4 > self.bits.data.len() { self.bits.columns_added() } else { self.columns_by_bits() }
    }

    fn columns_by_bits(&self) -> Vec<u64> {
        let mut counts = vec![0; self.bits.n];
        (0..self.bits.n).flat_map(|i| self.places(i)).for_each(|j| counts[j] += 1);
        counts
    }

    fn filled(&self) -> usize {
        self.counts.iter().filter(|c| **c > 0).count()
    }

    /// Removes every bit.
    pub fn clear(&mut self) {
        let elements = self.filled() * self.bits.w;
        let w = self.bits.w.max(1);
        by_rows(&mut self.bits, None, &mut self.counts, elements, |_, rows, _, counts| {
            for (row, count) in rows.chunks_exact_mut(w).zip(counts).filter(|(_, count)| **count > 0) {
                row.fill(0);
                *count = 0;
            }
        });
    }

    /// Adds the bits of a matrix.
    pub fn add(&mut self, other: &[u32]) {
        let (w, elements) = (self.bits.w, self.bits.data.len());
        by_rows(&mut self.bits, None, &mut self.counts, elements, |first, rows, _, counts| {
            rows.iter_mut().zip(&other[first * w..]).for_each(|(x, y)| *x |= y);
            counts.fill(1);
        });
    }

    /// Adds the product of a matrix and `b`: to each row the rows of `b` whose places `row` gives,
    /// `ones` of them altogether that are not empty.
    pub fn add_product<I: Iterator<Item = usize>>(
        &mut self,
        row: impl Fn(usize) -> I + Sync,
        ones: usize,
        b: &Sum,
    ) {
        let w = self.bits.w.max(1);
        by_rows(&mut self.bits, None, &mut self.counts, ones.saturating_mul(w), |first, rows, _, counts| {
            for (i, (out, count)) in rows.chunks_exact_mut(w).zip(counts).enumerate() {
                if add_rows(out, row(first + i), b) {
                    *count = 1;
                }
            }
        });
    }

    /// Adds the bits of a matrix with rows and columns exchanged.
    pub fn add_transposed(&mut self, other: &Bits) {
        self.add(&other.transposed().data);
    }

    /// A whole round, row by row: what the rules add, without what is `known`, which gets it too. This
    /// matrix has a round that is past, and `new` the last one. `apart` is how many rules, the first
    /// ones, don't give a constant with itself. Each row is written when all that it is made of has just
    /// been looked at, so the matrices are gone through once, where the steps one after the other go
    /// through them eight times.
    ///
    /// The result is how many rows the joins of the next round find.
    pub fn round(
        &mut self,
        known: &mut Sum,
        new: &Sum,
        rules: &[Adding<'_>],
        apart: usize,
        elements: usize,
    ) -> u64 {
        let (n, w) = (self.bits.n, self.bits.w.max(1));
        let rows = n.div_ceil(uneven_parts_for(elements / ELEMENTS)).max(1);
        let known = known.bits.data.chunks_mut(rows * w).zip(known.counts.chunks(rows));
        let parts = self.bits.data.chunks_mut(rows * w).zip(self.counts.chunks_mut(rows)).zip(known);
        let joined = at_once(parts.enumerate(), |(part, ((out, counts), (known, held)))| {
            let mut middle = vec![0; w];
            let mut joined = 0;
            let of_known = known.chunks_exact_mut(w).zip(held);
            let of_out = out.chunks_exact_mut(w).zip(counts);
            for (r, ((out, count), (known, held))) in of_out.zip(of_known).enumerate() {
                let i = part * rows + r;
                if *count > 0 {
                    out.fill(0);
                    *count = 0;
                }
                // Nothing is new in a row that has every bit.
                if *held == n as u64 {
                    continue;
                }
                let mut any = false;
                for (k, rule) in rules.iter().enumerate() {
                    any |= match rule.adds {
                        Adds::Rows(e) => add_rows(out, e.row(i), new),
                        Adds::Through(f) => {
                            new.counts[i] > 0 && {
                                add_through(out, new.bits.row(i), f);
                                true
                            }
                        }
                        Adds::RowsThrough(e, f) => {
                            add_rows(&mut middle, e.row(i), new) && {
                                add_through(out, &middle, f);
                                middle.fill(0);
                                true
                            }
                        }
                    };
                    if k + 1 == apart {
                        out[i / 32] &= !(1 << (i % 32));
                    }
                }
                if !any {
                    continue;
                }
                *count = settled(out, known);
                if *count > 0 {
                    let met = |rule: &Adding<'_>| {
                        let ends = rule.right.map_or(*count, |right| places(out).map(|j| right[j]).sum());
                        rule.left.map_or(1, |left| left[i]) * ends
                    };
                    joined += rules.iter().map(met).sum::<u64>();
                }
            }
            joined
        });
        joined.into_iter().sum()
    }

    /// Counts the bits of the rows that something was added to; how many there are.
    pub fn count(&mut self) -> usize {
        let elements = self.filled() * self.bits.w;
        let w = self.bits.w.max(1);
        by_rows(&mut self.bits, None, &mut self.counts, elements, |_, rows, _, counts| {
            for (row, added) in rows.chunks_exact(w).zip(counts).filter(|(_, count)| **count > 0) {
                *added = count(row);
            }
        });
        self.counts.iter().sum::<u64>() as usize
    }

    /// Adds the product of `a`, which has `ones` bits, and a matrix with few of them.
    pub fn add_listed(&mut self, a: &Sum, ones: usize, b: &List) {
        let w = self.bits.w.max(1);
        // Each bit of the product is a place somewhere in a row, and no element looked at in order.
        let looked = ones.saturating_mul(b.places.len()) / self.bits.n.max(1);
        let elements = (ones + looked).saturating_mul(ELEMENTS);
        by_rows(&mut self.bits, None, &mut self.counts, elements, |first, rows, _, counts| {
            for (i, (out, count)) in rows.chunks_exact_mut(w).zip(counts).enumerate() {
                for j in a.places(first + i).flat_map(|k| b.row(k)) {
                    out[j / 32] |= 1 << (j % 32);
                    *count = 1;
                }
            }
        });
    }

    /// Removes the pairs of a constant with itself.
    pub fn clear_diagonal(&mut self) {
        let w = self.bits.w;
        (0..self.bits.n).for_each(|i| self.bits.data[i * w + i / 32] &= !(1 << (i % 32)));
    }

    /// The rows that a join finds which meets the pair `(i, j)` `left[i] · right[j]` times, over all bits.
    pub fn joined(&self, left: &[u64], right: &[u64]) -> u64 {
        let ones = self.counts.iter().sum::<u64>() as usize;
        let rows = self.bits.n.div_ceil(uneven_parts_for(ones)).max(1);
        let sums = at_once(left.chunks(rows).enumerate(), |(k, left)| {
            let of = |i: usize| self.places(i).map(|j| right[j]).sum::<u64>();
            left.iter().enumerate().filter(|(_, l)| **l > 0).map(|(i, l)| l * of(k * rows + i)).sum::<u64>()
        });
        sums.into_iter().sum()
    }

    /// Takes out of the sum the bits that `known` has, and adds the others to `known`.
    pub fn settle(&mut self, known: &mut Bits) {
        let elements = 2 * self.filled() * self.bits.w;
        let w = self.bits.w.max(1);
        by_rows(&mut self.bits, Some(known), &mut self.counts, elements, |_, new, known, counts| {
            let rows = new.chunks_exact_mut(w).zip(known.chunks_exact_mut(w)).zip(counts);
            for ((new, known), added) in rows.filter(|(_, count)| **count > 0) {
                *added = settled(new, known);
            }
        });
    }
}

/// Adds to a row the rows of `b` with these numbers; whether there was one that is not empty.
fn add_rows(out: &mut [u32], rows: impl Iterator<Item = usize>, b: &Sum) -> bool {
    let mut from = rows.filter(|k| b.counts[*k] > 0).map(|k| b.bits.row(k));
    let mut any = false;
    // Four rows at a time, so that the sum is written less often.
    while let Some(p) = from.next() {
        any = true;
        match (from.next(), from.next(), from.next()) {
            (Some(q), Some(s), Some(t)) => {
                for ((((x, p), q), s), t) in out.iter_mut().zip(p).zip(q).zip(s).zip(t) {
                    *x |= p | q | s | t;
                }
            }
            (q, s, _) => {
                for y in [Some(p), q, s].into_iter().flatten() {
                    out.iter_mut().zip(y).for_each(|(x, y)| *x |= y);
                }
            }
        }
    }
    any
}

/// Adds to a row, for each bit of another one, the bits that the list has in the row of its place.
fn add_through(out: &mut [u32], row: &[u32], list: &List) {
    for j in places(row).flat_map(|k| list.row(k)) {
        out[j / 32] |= 1 << (j % 32);
    }
}

/// Takes out of a row the bits that `known` has, and adds the others to `known`; how many these are.
fn settled(new: &mut [u32], known: &mut [u32]) -> u64 {
    for (x, k) in new.iter_mut().zip(&mut *known) {
        *x &= !*k;
        *k |= *x;
    }
    count(new)
}

/// How many bits the elements have.
fn count(row: &[u32]) -> u64 {
    row.iter().map(|word| u64::from(word.count_ones())).sum()
}

/// Exchanges the rows and the columns of 32 rows of 32 bits, bit 0 the first column: halves of
/// rows that lie across from each other are exchanged, then halves of these, down to single bits.
fn transpose(block: &mut [u32; 32]) {
    let mut half = 16;
    let mut low = 0x0000_FFFFu32;
    while half > 0 {
        let mut i = 0;
        while i < 32 {
            let other = (block[i] >> half ^ block[i + half]) & low;
            block[i] ^= other << half;
            block[i + half] ^= other;
            // The next row whose place has a zero where `half` has its bit.
            i = (i + half + 1) & !half;
        }
        half /= 2;
        low ^= low << half;
    }
}

/// What a recursive rule adds in a round, with relations of few pairs.
#[derive(Clone, Copy)]
pub(crate) enum Adds<'m> {
    /// `E · Δ`
    Rows(&'m List),
    /// `Δ · F`
    Through(&'m List),
    /// `E · Δ · F`
    RowsThrough(&'m List, &'m List),
}

/// A recursive rule of a round that is computed row by row ([`Sum::round`]). The joins meet a new pair
/// `(i, j)` `left[i] · right[j]` times, and once for a side that is not given.
pub(crate) struct Adding<'m> {
    pub adds: Adds<'m>,
    pub left: Option<&'m [u64]>,
    pub right: Option<&'m [u64]>,
}

/// The bits of a matrix with few of them, row by row.
pub(crate) struct List {
    /// Where the bits of each row begin in `places`, and where the last row ends.
    starts: Vec<usize>,
    places: Vec<u32>,
}

impl List {
    /// The list of these bits, in any order. A sum of products needs each only once. One that comes
    /// several times is in it as often.
    pub fn of(n: usize, pairs: impl Iterator<Item = (usize, usize)> + Clone) -> List {
        let mut starts = vec![0; n + 1];
        pairs.clone().for_each(|(i, _)| starts[i + 1] += 1);
        (0..n).for_each(|i| starts[i + 1] += starts[i]);
        let mut places = vec![0; starts[n]];
        let mut next = starts.clone();
        for (i, j) in pairs {
            places[next[i]] = j as u32;
            next[i] += 1;
        }
        List { starts, places }
    }

    /// The same by all threads, of pairs that come in parts, one part after the other: the places of a row are in their order.
    pub fn of_parts<P: Iterator<Item = (usize, usize)> + Clone + Send>(n: usize, parts: Vec<P>) -> List {
        if parts.len() < 2 {
            return List::of(n, parts.into_iter().flatten());
        }
        // The rows are cut into blocks. First the pairs of each block are brought together, those of each part where they belong.
        let shift = n.div_ceil(4 * parts.len()).next_power_of_two().trailing_zeros();
        let blocks = n.div_ceil(1 << shift);
        let counts = at_once(parts.iter().cloned(), |part| {
            let mut counts = vec![0; blocks];
            part.for_each(|(i, _)| counts[i >> shift] += 1);
            counts
        });
        let in_block: Vec<usize> = (0..blocks).map(|b| counts.iter().map(|counts| counts[b]).sum()).collect();
        let count = in_block.iter().sum();
        let mut pairs = vec![0u64; count];
        let mut room: Vec<Vec<&mut [u64]>> = counts.iter().map(|_| Vec::with_capacity(blocks)).collect();
        let mut left = &mut pairs[..];
        for b in 0..blocks {
            for (counts, room) in counts.iter().zip(&mut room) {
                let (own, others) = std::mem::take(&mut left).split_at_mut(counts[b]);
                room.push(own);
                left = others;
            }
        }
        at_once(parts.into_iter().zip(room), |(part, mut room)| {
            let mut next = vec![0; blocks];
            for (i, j) in part {
                let b = i >> shift;
                room[b][next[b]] = (i as u64) << 32 | j as u64;
                next[b] += 1;
            }
        });
        // Then each block puts its own into the rows.
        let (mut starts, mut places) = (vec![0; n + 1], vec![0; count]);
        starts[n] = count;
        let (mut from, mut pairs_left, mut places_left) = (0, &pairs[..], &mut places[..]);
        let work = starts[..n].chunks_mut(1 << shift).zip(&in_block).map(|(starts, count)| {
            let (pairs, others) = pairs_left.split_at(*count);
            pairs_left = others;
            let (places, others) = std::mem::take(&mut places_left).split_at_mut(*count);
            places_left = others;
            from += count;
            (from - count, starts, pairs, places)
        });
        at_once(work.collect::<Vec<_>>(), |(from, starts, pairs, places)| {
            let row = |pair: u64| (pair >> 32) as usize & ((1 << shift) - 1);
            let mut next = vec![0; starts.len()];
            pairs.iter().for_each(|pair| next[row(*pair)] += 1);
            let mut sum = 0;
            for (start, next) in starts.iter_mut().zip(&mut next) {
                *start = from + sum;
                sum += std::mem::replace(next, sum);
            }
            for pair in pairs {
                let next = &mut next[row(*pair)];
                places[*next] = *pair as u32;
                *next += 1;
            }
        });
        List { starts, places }
    }

    /// Its pairs the other way round, in parts of about as many.
    pub fn exchanged(&self) -> Vec<impl Iterator<Item = (usize, usize)> + Clone + Send + '_> {
        let parts = parts_for(self.len());
        // Each part but the last ends with the row before which so many pairs are.
        let end = |k: usize| self.starts.partition_point(|start| *start < k * self.len() / parts);
        let ends: Vec<usize> = (0..parts).map(end).chain([self.rows()]).collect();
        let rows = ends.windows(2).map(|ends| ends[0]..ends[1]);
        rows.map(|rows| rows.flat_map(|i| self.row(i).map(move |j| (j, i)))).collect()
    }

    /// How many pairs it has.
    pub fn len(&self) -> usize {
        self.places.len()
    }

    pub fn rows(&self) -> usize {
        self.starts.len() - 1
    }

    pub fn slice(&self, i: usize) -> &[u32] {
        &self.places[self.starts[i]..self.starts[i + 1]]
    }

    /// The places of the bits of row `i`.
    pub fn row(&self, i: usize) -> impl Iterator<Item = usize> + Clone + '_ {
        self.slice(i).iter().map(|k| *k as usize)
    }
}

/// Where a rule would derive the pair of a constant with itself, which it is not to derive: the joins
/// don't count these pairs, and a product has them.
pub(crate) enum Loops {
    /// Once for each of these pairs that the last round added.
    Closed(Vec<(usize, usize)>),
    /// Once for each pair that the last round added from a place in a row of the first list to one in
    /// the same row of the second.
    Between(List, List),
    /// Twice for each pair that the last round added and whose reverse is known: once in each order of
    /// the two atoms.
    Reversed,
}

impl Loops {
    /// How many there are, if the last round added the bits of `new`, and `known` has all.
    pub fn count(&self, new: &Sum, known: &Sum) -> u64 {
        let n = new.bits.n;
        // `f` of each part of `0..items`, which have about `looked` bits to look at.
        let sum = |items: usize, looked: usize, f: &(dyn Fn(usize) -> u64 + Sync)| -> u64 {
            let size = items.div_ceil(uneven_parts_for(looked)).max(1);
            let parts = (0..items).step_by(size).map(|from| from..items.min(from + size));
            at_once(parts, |part| part.map(f).sum::<u64>()).into_iter().sum()
        };
        match self {
            Loops::Closed(pairs) => sum(pairs.len(), pairs.len(), &|k| {
                let (i, j) = pairs[k];
                u64::from(new.bits.has(i, j))
            }),
            Loops::Between(first, second) => {
                let looked = (0..n).map(|x| first.row(x).size_hint().0 * second.row(x).size_hint().0).sum();
                sum(n, looked, &|x| {
                    let ends = second.row(x);
                    let filled = first.row(x).filter(|u| new.counts[*u] > 0);
                    filled.map(|u| ends.clone().filter(|v| new.bits.has(u, *v)).count() as u64).sum()
                })
            }
            Loops::Reversed => {
                let ones = new.counts.iter().sum::<u64>() as usize;
                2 * sum(n, ones, &|i| new.places(i).filter(|j| known.bits.has(*j, i)).count() as u64)
            }
        }
    }
}

/// The constants of a dense component, ascending, and where each of them stands.
pub(crate) struct Domain {
    pub constants: Vec<u32>,
    /// The place of every code from the least constant on, if the codes lie close enough together.
    places: Vec<u32>,
}

impl Domain {
    /// The constants among these codes.
    pub fn of<'p>(codes: impl Iterator<Item = &'p [u32]> + Clone) -> Domain {
        let count = codes.clone().map(<[_]>::len).sum::<usize>();
        let size = count.div_ceil(parts_for(count)).max(1);
        let parts = || codes.clone().flat_map(|codes| codes.chunks(size));
        let bounds = |codes: &[u32]| codes.iter().fold((u32::MAX, 0), |(l, m), c| (l.min(*c), m.max(*c)));
        let bounds = at_once(parts(), bounds).into_iter();
        let (least, most) = bounds.fold((u32::MAX, 0), |(l, m), (least, most)| (l.min(least), m.max(most)));
        // Ranks of a dictionary do. Numbers may be far apart.
        if count > 0 && ((most - least) as usize) < 4 * count {
            let there: Vec<AtomicBool> = (least..=most).map(|_| AtomicBool::new(false)).collect();
            at_once(parts(), |codes| {
                for code in codes {
                    // Most are there already, and what is only read the threads need not take from each other.
                    let there = &there[(code - least) as usize];
                    if !there.load(Relaxed) {
                        there.store(true, Relaxed);
                    }
                }
            });
            let mut constants = Vec::new();
            let place = |(code, there): (u32, AtomicBool)| {
                let place = constants.len() as u32;
                if there.into_inner() {
                    constants.push(code);
                }
                place
            };
            let places = (least..=most).zip(there).map(place).collect();
            return Domain { constants, places };
        }
        let sorted = |codes: &[u32]| {
            let mut constants = codes.to_vec();
            constants.sort_unstable();
            constants.dedup();
            constants
        };
        // Several stretches that ascend: that is what this way of sorting is made for.
        let mut constants = at_once(parts(), sorted).concat();
        constants.sort();
        constants.dedup();
        Domain { constants, places: Vec::new() }
    }

    /// The place of a constant of the domain.
    pub fn place(&self, code: u32) -> usize {
        if self.places.is_empty() {
            return self.constants.binary_search(&code).expect("a constant of the domain");
        }
        self.places[(code - self.constants[0]) as usize] as usize
    }

    /// The places of the pairs of two columns of constants of the domain.
    pub fn pairs<'a>(
        &'a self,
        (first, second): (&'a [u32], &'a [u32]),
    ) -> impl Iterator<Item = (usize, usize)> + Clone + 'a {
        first.iter().zip(second).map(|(a, b)| (self.place(*a), self.place(*b)))
    }

    /// The same in parts, one for each thread.
    pub fn parts<'a>(
        &'a self,
        (first, second): (&'a [u32], &'a [u32]),
    ) -> Vec<impl Iterator<Item = (usize, usize)> + Clone + Send + 'a> {
        let size = first.len().div_ceil(parts_for(first.len())).max(1);
        first.chunks(size).zip(second.chunks(size)).map(|columns| self.pairs(columns)).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::conformance::Rng;

    type Pairs = Vec<(usize, usize)>;

    /// Random matrices of every density, with sizes on both sides of a word and of the number of
    /// rows whose bits are added up before the sums overflow, and some that take several threads.
    fn matrices() -> Vec<(usize, Pairs, String)> {
        let rng = &mut Rng::new(7);
        let mut out = Vec::new();
        for n in [1, 31, 32, 33, 64, 254, 255, 256, 300, 600, 4200] {
            for percent in if n < 1000 { &[0, 1, 10, 50, 99, 100][..] } else { &[0, 1] }.iter().copied() {
                let mut set = Vec::new();
                (0..n).for_each(|i| set.extend((0..n).filter(|_| rng.chance(percent)).map(|j| (i, j))));
                out.push((n, set, format!("n = {n}, {percent} %")));
            }
        }
        out
    }

    fn exchanged(set: &[(usize, usize)]) -> impl Iterator<Item = (usize, usize)> + Clone + '_ {
        set.iter().map(|&(i, j)| (j, i))
    }

    #[test]
    fn rows_columns_and_pairs_of_a_matrix() {
        for (n, set, what) in matrices() {
            let m = Bits::of(n, set.iter().copied());
            let (mut rows, mut columns) = (vec![0; n], vec![0; n]);
            set.iter().for_each(|&(i, j)| (rows[i], columns[j]) = (rows[i] + 1, columns[j] + 1));
            assert_eq!(m.rows(), rows, "{what}");
            assert_eq!(m.columns_added(), columns, "{what}");
            let constants: Vec<u32> = (0..n as u32).map(|i| 5 + 3 * i).collect();
            let (mut first, mut second) = (vec![0; set.len()], vec![0; set.len()]);
            m.pairs(&constants, &rows, &mut first, &mut second);
            let expected = set.iter().map(|&(i, j)| (constants[i], constants[j]));
            assert!(first.into_iter().zip(second).eq(expected), "{what}");
            assert_eq!(m.transposed().data, Bits::of(n, exchanged(&set)).data, "{what}");
            let m = Sum::of(m);
            assert_eq!(m.columns_by_bits(), columns, "{what}");
            assert_eq!(m.columns(set.len()), columns, "{what}");
            assert!((0..n).flat_map(|i| m.places(i).map(move |j| (i, j))).eq(set.iter().copied()), "{what}");
        }
    }

    #[test]
    fn a_list_has_the_bits_of_its_matrix() {
        for (n, set, what) in matrices() {
            let list = List::of(n, set.iter().copied());
            assert!((0..n).flat_map(|i| list.row(i).map(move |j| (i, j))).eq(set.iter().copied()), "{what}");
            // Given in the order of the columns, each row has its places ascending all the same.
            let list = List::of(n, exchanged(&set));
            let m = Sum::of(Bits::of(n, exchanged(&set)));
            assert!((0..n).all(|i| list.row(i).eq(m.places(i))), "{what}");
        }
    }

    /// In parts, of any lengths and some of them empty, and with pairs that come several times; and the other way round.
    #[test]
    fn a_list_of_pairs_in_parts_is_that_of_all_of_them() {
        let listed =
            |list: &List| -> Vec<Vec<usize>> { (0..list.rows()).map(|i| list.row(i).collect()).collect() };
        for seed in 0..300 {
            let rng = &mut Rng::new(seed);
            let n = [1, 2, 7, 64, 1000, 5000][rng.below(6)];
            let count = rng.below(4) * rng.below(900);
            let pairs: Pairs = (0..count).map(|_| (rng.below(n), rng.below(n))).collect();
            let mut ends: Vec<usize> = (0..rng.below(9)).map(|_| rng.below(count + 1)).collect();
            ends.extend([0, count]);
            ends.sort_unstable();
            let parts: Vec<_> = ends.windows(2).map(|e| pairs[e[0]..e[1]].iter().copied()).collect();
            let (list, whole) = (List::of_parts(n, parts), List::of(n, pairs.iter().copied()));
            assert_eq!(listed(&list), listed(&whole), "seed {seed}");
            let other = List::of_parts(n, list.exchanged());
            let expected = List::of(n, (0..n).flat_map(|i| whole.row(i).map(move |j| (j, i))));
            assert_eq!(listed(&other), listed(&expected), "seed {seed}");
        }
        assert_eq!(List::of_parts(3, Vec::<std::iter::Empty<(usize, usize)>>::new()).len(), 0);
    }

    /// So many pairs that several threads have a part of them.
    #[test]
    fn many_pairs_are_listed_and_numbered_by_several_threads() {
        for (n, far) in [(1, 1), (90, 1), (50_000, 1), (50_000, 40_000)] {
            let rng = &mut Rng::new(n as u64);
            let code = |i: usize| 5 + (i * far) as u32;
            let mut pairs: Vec<(u32, u32)> =
                (0..300_000).map(|_| (code(rng.below(n)), code(rng.below(n)))).collect();
            pairs.sort_unstable();
            let (first, second): (Vec<u32>, Vec<u32>) = pairs.iter().copied().unzip();
            let domain = Domain::of([&first[..], &second[..]].into_iter());
            let mut constants = [&first[..], &second[..]].concat();
            constants.sort_unstable();
            constants.dedup();
            assert!(domain.constants == constants, "{n}");
            assert!(constants.iter().enumerate().all(|(i, code)| domain.place(*code) == i), "{n}");
            let parts = domain.parts((&first, &second));
            assert!(std::thread::available_parallelism().map_or(1, |p| p.get()) < 2 || parts.len() > 1);
            let size = constants.len();
            let (list, whole) =
                (List::of_parts(size, parts), List::of(size, domain.pairs((&first, &second))));
            assert!((0..size).all(|i| list.slice(i) == whole.slice(i)), "{n}");
            let other = List::of_parts(size, list.exchanged());
            let turned = List::of(size, domain.pairs((&first, &second)).map(|(i, j)| (j, i)));
            assert!((0..size).all(|i| other.slice(i) == turned.slice(i)), "{n}");
        }
    }

    /// Bits that are known are taken out, the others are known afterwards; a product is added to
    /// what is there; and a sum that is cleared is as a new one.
    #[test]
    fn sums_are_settled_multiplied_and_cleared() {
        let of_size = |n| matrices().into_iter().filter(move |m| m.0 == n).collect::<Vec<_>>();
        for n in [1, 31, 33, 256, 300, 4200] {
            let some = of_size(n);
            for (a, b) in some.iter().flat_map(|a| some.iter().map(move |b| (a, b))) {
                let what = format!("{} and {}", a.2, b.2);
                let (x, y) = (Bits::of(n, a.1.iter().copied()), Bits::of(n, b.1.iter().copied()));
                let (mut new, mut known) = (Sum::empty(n), Sum::empty(n));
                new.add(&x.data);
                assert_eq!(new.bits.data, x.data, "{what}");
                known.add(&y.data);
                let mut known = known.bits;
                new.settle(&mut known);
                let both = x.data.iter().zip(&y.data);
                assert!(new.bits.data.iter().copied().eq(both.clone().map(|(x, y)| x & !y)), "{what}");
                assert!(known.data.iter().copied().eq(both.map(|(x, y)| x | y)), "{what}");
                assert_eq!(new.counts, new.bits.rows(), "{what}");

                let list = List::of(n, a.1.iter().copied());
                let mut product = vec![0; x.data.len()];
                crate::device::product_rows(&x.data, &y.data, n, 0, &mut product);
                let (x, y) = (Sum::of(x), Sum::of(y));
                let (left, right) = ((0..n as u64).map(|i| i % 5), (0..n as u64).map(|j| j % 7));
                let met = a.1.iter().map(|&(i, j)| (i as u64 % 5) * (j as u64 % 7)).sum::<u64>();
                assert_eq!(x.joined(&left.collect::<Vec<_>>(), &right.collect::<Vec<_>>()), met, "{what}");
                let listed = List::of(n, b.1.iter().copied());
                let there = new.bits.data.clone();
                let mut sum = new;
                for way in 0..3 {
                    match way {
                        0 => sum.add_product(|i| list.row(i), a.1.len(), &y),
                        1 => sum.add_product(|i| x.places(i), a.1.len(), &y),
                        _ => sum.add_listed(&x, a.1.len(), &listed),
                    }
                    if way > 0 {
                        let mut counted = Sum {
                            bits: Bits { data: sum.bits.data.clone(), ..sum.bits },
                            counts: sum.counts.clone(),
                        };
                        assert_eq!(counted.count() as u64, sum.bits.rows().iter().sum::<u64>(), "{what}");
                        assert_eq!(counted.counts, sum.bits.rows(), "{what}");
                    }
                    let found = sum.bits.data.iter().copied();
                    let there = if way == 0 { &there[..] } else { &vec![0; there.len()] };
                    assert!(found.eq(product.iter().zip(there).map(|(c, d)| c | d)), "{what}");
                    let mut nothing = Bits::empty(n);
                    sum.settle(&mut nothing);
                    assert_eq!(sum.counts, sum.bits.rows(), "{what}");
                    assert_eq!(nothing.data, sum.bits.data, "{what}");
                    sum.clear();
                    assert!(sum.bits.data.iter().all(|x| *x == 0) && sum.counts == vec![0; n], "{what}");
                }
            }
        }
    }

    /// A relation given by its columns, whose first one ascends, has the matrix of its pairs, also
    /// where its rows are cut into parts for several threads.
    #[test]
    fn the_matrix_of_a_relation() {
        for (n, set, what) in matrices() {
            let constants: Vec<u32> = (0..n as u32).map(|i| 5 + 3 * i).collect();
            let domain = Domain::of(std::iter::once(&constants[..]));
            let column = |of: fn(&(usize, usize)) -> usize| set.iter().map(|p| constants[of(p)]).collect();
            let (first, second): (Vec<u32>, Vec<u32>) = (column(|p| p.0), column(|p| p.1));
            let m = Bits::of_relation(&domain, (&first, &second));
            assert!(m.data == Bits::of(n, set.iter().copied()).data, "{what}");
        }
    }

    /// Codes that lie close together and codes far apart, the least and the greatest among them.
    #[test]
    fn the_domain_of_relations_and_the_places_in_it() {
        let far = |c: u32| c * 1000 + 7;
        for code in [|c| c, |c| c + 90, far, |c| if c == 3 { u32::MAX - 1 } else { c }] as [fn(u32) -> u32; 4]
        {
            let relations: [[&[u32]; 2]; 3] = [[&[3, 4, 3], &[9, 3, 5]], [&[], &[]], [&[9, 1], &[9, 0]]];
            let coded =
                relations.map(|r| r.map(|column| column.iter().map(|c| code(*c)).collect::<Vec<_>>()));
            let domain = Domain::of(coded.iter().flatten().map(Vec::as_slice));
            let mut constants: Vec<u32> = [0, 1, 3, 4, 5, 9].map(code).to_vec();
            constants.sort_unstable();
            assert_eq!(domain.constants, constants);
            // The table of places only where the codes lie close together: it is as long as their range.
            let range = constants[constants.len() - 1] - constants[0];
            assert_eq!(domain.places.len(), if range == 9 { 10 } else { 0 });
            for [first, second] in &coded {
                let placed = domain.pairs((first, second)).map(|(i, j)| (constants[i], constants[j]));
                assert!(placed.eq(first.iter().copied().zip(second.iter().copied())));
            }
        }
        assert!(Domain::of(std::iter::once(&[][..])).constants.is_empty());
    }
}
