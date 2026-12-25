//! `cores`: the primitives of the device contract on every core of the machine.
//!
//! Every primitive returns what [`Cpu`](crate::Cpu) returns, bit for bit; only the way
//! there differs. The work of a primitive is cut into consecutive parts, at most one per
//! thread and none with less work than the *grain*. The parts run at the same time on the
//! device's [`Workers`]: scoped threads of the standard library started for the step, unless
//! others are given (`streamlog-devices` gives a pool of threads that live as long as the
//! process). Every element of a result is written by the part that owns it, so the result
//! does not depend on the order in which the parts finish. A step with less work than four
//! grains is done on the calling thread alone, where handing out parts would cost more than
//! it saves.
//!
//! The memory of a buffer that is dropped serves a later one (`Stock`). So a new buffer is
//! full of what was there before, and every step writes every element of its result.
//!
//! Where a CPU does better with another algorithm than a GPU, this device uses it. The
//! contract fixes results, not algorithms:
//!
//! - `sort` sorts *packed keys* (the columns of a row and its index in one integer, for
//!   tables of up to three columns) by a merge sort: the parts are sorted side by side, then
//!   merged in pairs, each round cut among all threads (see `split`), unless they already
//!   ascend one after another: the rows of a batch do, and the keys of many joins. A table
//!   of four columns or more is sorted by comparing rows.
//! - `join` sorts `b` once and finds the rows of `b` equal to each row of `a` by binary
//!   search; `difference` searches `b`, which arrives sorted, the same way.
//! - `scan` and `compact` count per part first, then write per part.

use crate::device::{
    ANY, CONST, Device, HEAD, Head, NONE, Res, affordable, aggregate, arith_of, check_arith, check_reduce,
    check_tests, last_mask, need, operand_of, passes, request_of,
};
use std::cmp::Ordering;
use std::collections::VecDeque;
use std::ops::{Deref, DerefMut, Range};
use std::sync::atomic::{AtomicBool, Ordering as AtomicOrdering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

/// The work of an element that is only read or copied: the unit of the costs by which a step
/// is cut into parts.
const LIGHT: usize = 1;

/// What runs the parts of a step of [`Cores`].
pub trait Workers: Send + Sync + std::fmt::Debug {
    /// Calls `part(0)`, …, `part(n - 1)`, as many of them at the same time as there are
    /// threads, and returns when every call has returned; then a panic of a part is passed
    /// on. Part 0 may run on the calling thread.
    fn run(&self, n: usize, part: &(dyn Fn(usize) + Sync));

    /// Says that the `bytes` bytes from `start` on were just taken from the system's allocator
    /// for a buffer, which the parts of a step will write from one end to the other. Workers
    /// that know how to ask the system for such memory in large pages do so here. Nothing is
    /// read or written.
    fn new_memory(&self, start: *const u8, bytes: usize) {
        let _ = (start, bytes);
    }
}

/// Threads of the standard library, started for a step and ended with it, part 0 on the
/// calling thread: the workers of [`Cores`] when no others are given.
#[derive(Clone, Copy, Debug, Default)]
pub struct Scoped;

impl Workers for Scoped {
    fn run(&self, n: usize, part: &(dyn Fn(usize) + Sync)) {
        if n <= 1 {
            (0..n).for_each(part);
            return;
        }
        std::thread::scope(|s| {
            let others: Vec<_> = (1..n).map(|k| s.spawn(move || part(k))).collect();
            part(0);
            for handle in others {
                handle.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic));
            }
        });
    }
}

/// The threads that the process keeps for all such work, if it has some
/// ([`streamlog_core::threads::use_pool`]), else [`Scoped`].
#[derive(Clone, Copy, Debug, Default)]
struct Kept;

impl Workers for Kept {
    fn run(&self, n: usize, part: &(dyn Fn(usize) + Sync)) {
        match streamlog_core::threads::pool() {
            Some(pool) if n > 1 => pool.run(n, part),
            _ => Scoped.run(n, part),
        }
    }

    fn new_memory(&self, start: *const u8, bytes: usize) {
        if let Some(pool) = streamlog_core::threads::pool() {
            pool.new_memory(start, bytes);
        }
    }
}

/// The elements of a buffer: codes, or the packed rows of a sort.
trait Element: Copy + Default + Send + Sync + 'static {
    /// What tests find where a primitive reads an element that was never written.
    const UNWRITTEN: Self;
    fn shelve(data: Vec<Self>) -> Spare;
    fn on(spare: &mut Spare) -> Option<&mut Vec<Self>>;
}

macro_rules! element {
    ($t:ty, $kind:ident) => {
        impl Element for $t {
            // No code, no flag and no index.
            const UNWRITTEN: $t = 0xDEAD_BEEF;
            fn shelve(data: Vec<$t>) -> Spare {
                Spare::$kind(data)
            }
            fn on(spare: &mut Spare) -> Option<&mut Vec<$t>> {
                if let Spare::$kind(data) = spare { Some(data) } else { None }
            }
        }
    };
}
element!(u32, Codes);
element!(u64, Narrow);
element!(u128, Wide);

/// Memory that no buffer uses, by the type of its elements.
#[derive(Debug)]
enum Spare {
    Codes(Vec<u32>),
    Narrow(Vec<u64>),
    Wide(Vec<u128>),
}

impl Spare {
    fn bytes(&self) -> usize {
        match self {
            Spare::Codes(data) => size_of_val(&data[..]),
            Spare::Narrow(data) => size_of_val(&data[..]),
            Spare::Wide(data) => size_of_val(&data[..]),
        }
    }
}

/// The memory of the buffers of a device, used again from step to step.
///
/// Every primitive writes its results into new buffers, and a round of an evaluation makes
/// some thirty of them. Taken from the system's allocator each time, large ones are mapped
/// and unmapped anew: the system clears every page and hands it out at its first use, one
/// fault each, under a lock that all threads share: some 200,000 faults for a closure of
/// five million rows. So a buffer that is dropped goes on the shelf, and the next one of
/// about its size takes it, with whatever is written there. In a closure this saves only
/// a part of the faults, for the relation grows and needs larger memory in every round.
///
/// The device needs hardly more memory for it: before new memory is taken, the shelf gives
/// back, the oldest first, what would bring the memory of all buffers and of the shelf above
/// the most that the buffers ever needed at one time, and an eighth of that. When an
/// evaluation or a batch is done ([`Device::rest`]), all but [`Stock::KEPT`] goes back.
#[derive(Debug)]
struct Stock {
    shelf: Mutex<Shelf>,
    /// Who is told of new memory.
    workers: Arc<dyn Workers>,
}

#[derive(Debug, Default)]
struct Shelf {
    /// The memory of dropped buffers, the one dropped last at the end.
    spares: VecDeque<Spare>,
    /// The bytes on the shelf.
    spare: usize,
    /// The bytes of the memory that buffers have, and those they asked for, now and at most
    /// since the last [`Stock::rest`].
    lent: usize,
    asked: usize,
    most: usize,
}

impl Shelf {
    /// Takes from the shelf, the oldest first, what is above `keep` bytes.
    fn above(&mut self, keep: usize) -> Vec<Spare> {
        let mut given = Vec::new();
        while self.spare > keep {
            let Some(old) = self.spares.pop_front() else { break };
            self.spare -= old.bytes();
            given.push(old);
        }
        given
    }
}

impl Stock {
    /// Smaller buffers, in bytes, are left to the system's allocator, which has them at hand.
    const SMALL: usize = 1 << 16;
    /// What may stay on the shelf when nothing is computed.
    const KEPT: usize = 4 << 20;

    fn lock(&self) -> MutexGuard<'_, Shelf> {
        self.shelf.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The elements to ask the system for when `n` are needed: an eighth more at most. A
    /// relation that still grows by a little in every round then fits where it was before
    /// the last. What is not used of new memory is not touched either.
    fn rounded(n: usize) -> usize {
        n.next_multiple_of(1 << (n / 8).max(1).ilog2())
    }

    /// Memory for `n` elements, whose contents are whatever was there before.
    fn take<T: Element>(self: &Arc<Self>, n: usize) -> Memory<T> {
        let mut data = if n * size_of::<T>() < Stock::SMALL {
            vec![T::default(); n]
        } else {
            self.shelved(n).unwrap_or_else(|size| {
                let new = vec![T::default(); size];
                self.workers.new_memory(new.as_ptr().cast(), size_of_val(&new[..]));
                new
            })
        };
        if cfg!(debug_assertions) {
            data[..n].fill(T::UNWRITTEN);
        }
        Memory { data, len: n, stock: self.clone() }
    }

    /// The elements as memory of this stock, which goes back to it.
    fn adopt<T: Element>(self: &Arc<Self>, data: Vec<T>) -> Memory<T> {
        let bytes = size_of_val(&data[..]);
        if bytes >= Stock::SMALL {
            let mut shelf = self.lock();
            shelf.asked += bytes;
            shelf.most = shelf.most.max(shelf.asked);
            shelf.lent += bytes;
        }
        Memory { len: data.len(), data, stock: self.clone() }
    }

    /// Memory from the shelf for `n` elements, or how many to ask the system for.
    fn shelved<T: Element>(&self, n: usize) -> Result<Vec<T>, usize> {
        let asked = n * size_of::<T>();
        let mut shelf = self.lock();
        shelf.asked += asked;
        shelf.most = shelf.most.max(shelf.asked);
        // The smallest that is large enough, but none that is more than twice too large.
        let fits = |spare: &mut Spare| T::on(spare).map(|v| v.len()).filter(|len| (n..=2 * n).contains(len));
        let found = shelf.spares.iter_mut().enumerate().filter_map(|(i, s)| Some((fits(s)?, i))).min();
        if let Some(mut spare) = found.and_then(|(_, i)| shelf.spares.remove(i)) {
            let bytes = spare.bytes();
            shelf.spare -= bytes;
            shelf.lent += bytes;
            return T::on(&mut spare).map(std::mem::take).ok_or(n);
        }
        let size = Stock::rounded(n);
        shelf.lent += size * size_of::<T>();
        let room = (shelf.most + shelf.most / 8).saturating_sub(shelf.lent);
        let given = shelf.above(room);
        // Given back before new memory is taken, and not under the lock.
        drop(shelf);
        drop(given);
        Err(size)
    }

    /// Puts the memory of a buffer of `n` elements, which is dropped, on the shelf.
    fn give<T: Element>(&self, data: Vec<T>, n: usize) {
        let asked = n * size_of::<T>();
        if asked < Stock::SMALL {
            return;
        }
        let spare = T::shelve(data);
        let mut shelf = self.lock();
        shelf.asked -= asked;
        shelf.lent -= spare.bytes();
        shelf.spare += spare.bytes();
        shelf.spares.push_back(spare);
    }

    /// Gives back all but [`Stock::KEPT`] of what lies on the shelf.
    fn rest(&self) {
        let mut shelf = self.lock();
        shelf.most = shelf.asked;
        let given = shelf.above(Stock::KEPT);
        drop(shelf);
        drop(given);
    }
}

/// Elements in memory of a stock, which it goes back to.
struct Memory<T: Element> {
    /// The elements are the first `len`; behind them may be more memory.
    data: Vec<T>,
    len: usize,
    stock: Arc<Stock>,
}

impl<T: Element> Memory<T> {
    /// Its elements, which don't go back to the stock.
    fn leave(mut self) -> Vec<T> {
        let mut data = std::mem::take(&mut self.data);
        let asked = std::mem::take(&mut self.len);
        if asked * size_of::<T>() >= Stock::SMALL {
            let mut shelf = self.stock.lock();
            shelf.asked -= asked * size_of::<T>();
            shelf.lent -= size_of_val(&data[..]);
        }
        data.truncate(asked);
        data
    }
}

impl<T: Element> Deref for Memory<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.data[..self.len]
    }
}

impl<T: Element> DerefMut for Memory<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        &mut self.data[..self.len]
    }
}

impl<T: Element> Drop for Memory<T> {
    fn drop(&mut self) {
        self.stock.give(std::mem::take(&mut self.data), self.len);
    }
}

/// A buffer of [`Cores`].
pub struct Block(Memory<u32>);

impl Deref for Block {
    type Target = [u32];
    fn deref(&self) -> &[u32] {
        &self.0
    }
}

/// The reference primitives, on several threads.
#[derive(Clone, Debug)]
pub struct Cores {
    threads: usize,
    grain: usize,
    workers: Arc<dyn Workers>,
    stock: Arc<Stock>,
}

impl Cores {
    /// The smallest part of a primitive by default, in elements that are only copied; of
    /// elements that cost more, as many fewer.
    pub const GRAIN: usize = 1 << 15;
    /// The fewest grains of work that are handed out in parts.
    const WORTH: usize = 4;

    /// One thread per core of the machine, those that the process keeps if it does
    /// ([`streamlog_core::threads::use_pool`]), and the default grain.
    pub fn new() -> Cores {
        Cores::with_workers(streamlog_memory::processors(), Cores::GRAIN, Arc::new(Kept))
    }

    /// At most `threads` threads, and parts of at least `grain` elements. The tests use a
    /// small grain, which cuts even a short input into as many parts as there are threads.
    pub fn with(threads: usize, grain: usize) -> Cores {
        Cores::with_workers(threads, grain, Arc::new(Scoped))
    }

    /// As [`Cores::with`], with the parts of every step run by `workers`.
    pub fn with_workers(threads: usize, grain: usize, workers: Arc<dyn Workers>) -> Cores {
        let stock = Arc::new(Stock { shelf: Mutex::default(), workers: workers.clone() });
        Cores { threads: threads.max(1), grain: grain.max(1), workers, stock }
    }

    pub fn threads(&self) -> usize {
        self.threads
    }

    /// Memory of the device's stock, whose contents are whatever was there before: a step
    /// writes every element of what it takes.
    fn take<T: Element>(&self, n: usize) -> Memory<T> {
        self.stock.take(n)
    }

    /// The length of a part of `n` elements, each of them `cost` times the work of copying
    /// one; every part has it but the last. With less work than [`Cores::WORTH`] grains there
    /// is one part: to wake others and to wait for them would take about as long.
    ///
    /// Every thread more makes the parts shorter and the start and end of the step longer, for it is
    /// woken and it sleeps again under locks that all share. The sum is least when the parts are as
    /// many as the square root of the work over what one thread more costs, about a third of a grain.
    /// So 16 threads work at 85 grains and more, and 128 at 5,500. With as many parts as grains,
    /// a closure on 128 threads took the same time and twice the time of the processors.
    fn size(&self, n: usize, cost: usize) -> usize {
        let work = n.saturating_mul(cost);
        let grains = work / self.grain;
        let useful = work.checked_div(self.grain / 3).map_or(usize::MAX, usize::isqrt);
        let parts = if grains < Cores::WORTH { 1 } else { grains.min(useful).min(self.threads) };
        n.div_ceil(parts).max(1)
    }

    /// The parts of `0..n`, in order.
    fn ranges(&self, n: usize, cost: usize) -> Vec<Range<usize>> {
        if n == 0 {
            return std::iter::once(0..0).collect();
        }
        let size = self.size(n, cost);
        (0..n).step_by(size).map(|start| start..(start + size).min(n)).collect()
    }

    /// Part `k` of one step gets piece `k`; the parts run at the same time on the workers.
    fn each<P: Send>(&self, pieces: Vec<P>, f: impl Fn(usize, P) + Sync) {
        if pieces.len() <= 1 {
            pieces.into_iter().for_each(|piece| f(0, piece));
            return;
        }
        let slots: Vec<Mutex<Option<P>>> = pieces.into_iter().map(|piece| Mutex::new(Some(piece))).collect();
        self.workers.run(slots.len(), &|k| {
            let piece = slots[k].lock().unwrap_or_else(PoisonError::into_inner).take();
            f(k, piece.expect("every piece is taken once"));
        });
    }

    /// `f` on every part of `0..n`; the results in the order of the parts.
    fn map<T: Send, F: Fn(Range<usize>) -> T + Sync>(&self, n: usize, cost: usize, f: F) -> Vec<T> {
        let ranges = self.ranges(n, cost);
        let results: Vec<Mutex<Option<T>>> = ranges.iter().map(|_| Mutex::new(None)).collect();
        self.each(ranges, |k, range| {
            *results[k].lock().unwrap_or_else(PoisonError::into_inner) = Some(f(range));
        });
        results
            .into_iter()
            .map(|r| {
                r.into_inner().unwrap_or_else(PoisonError::into_inner).expect("every part has its result")
            })
            .collect()
    }

    /// `f` on consecutive pieces of `out`, with the index of the first element of each.
    fn fill<T: Send, F: Fn(usize, &mut [T]) + Sync>(&self, out: &mut [T], cost: usize, f: F) {
        let size = self.size(out.len(), cost);
        if size >= out.len() {
            f(0, out);
            return;
        }
        self.each(out.chunks_mut(size).collect(), |k, piece| f(k * size, piece));
    }

    /// [`Cores::fill`] over two outputs of the same length, cut alike.
    fn fill2<A: Send, B: Send, F>(&self, a: &mut [A], b: &mut [B], cost: usize, f: F)
    where
        F: Fn(usize, &mut [A], &mut [B]) + Sync,
    {
        debug_assert_eq!(a.len(), b.len());
        let size = self.size(a.len(), cost);
        if size >= a.len() {
            f(0, a, b);
            return;
        }
        self.each(a.chunks_mut(size).zip(b.chunks_mut(size)).collect(), |k, (x, y)| f(k * size, x, y));
    }

    /// `f` on consecutive pieces of `out` of the given lengths, with the number of each.
    fn fill_lengths<T: Send, F: Fn(usize, &mut [T]) + Sync>(&self, out: &mut [T], lengths: &[usize], f: F) {
        debug_assert_eq!(out.len(), lengths.iter().sum::<usize>());
        if lengths.len() == 1 {
            f(0, out);
            return;
        }
        let mut pieces = Vec::with_capacity(lengths.len());
        let mut rest = out;
        for len in lengths {
            let (piece, tail) = std::mem::take(&mut rest).split_at_mut(*len);
            rest = tail;
            pieces.push(piece);
        }
        self.each(pieces, f);
    }

    /// `f` on the parts of the rows of a table of `m` rows, column after column in `out`:
    /// each part gets the index of its first row and its piece of every column.
    fn fill_columns<F: Fn(usize, &mut [&mut [u32]]) + Sync>(
        &self,
        out: &mut [u32],
        m: usize,
        cost: usize,
        f: F,
    ) {
        if m == 0 {
            return;
        }
        let size = self.size(m, cost);
        let mut parts: Vec<Vec<&mut [u32]>> = (0..m.div_ceil(size)).map(|_| Vec::new()).collect();
        for column in out.chunks_mut(m) {
            for (k, piece) in column.chunks_mut(size).enumerate() {
                parts[k].push(piece);
            }
        }
        self.each(parts, |k, mut part| f(k * size, &mut part));
    }

    /// The elements in the order of `cmp`, which must be a total order without ties: the
    /// parts are sorted side by side, then merged in pairs, round after round, every thread
    /// writing its own piece of each round.
    fn sort_by<T, C>(&self, mut v: Memory<T>, cmp: C) -> Memory<T>
    where
        T: Element,
        C: Fn(&T, &T) -> Ordering + Sync,
    {
        let mut runs = self.ranges(v.len(), 16);
        if runs.len() == 1 {
            v.sort_unstable_by(&cmp);
            return v;
        }
        self.fill(&mut v, 16, |_, piece| piece.sort_unstable_by(&cmp));
        // Much of what is sorted ascends already, and then the runs do so one after another.
        if runs.windows(2).all(|r| cmp(&v[r[0].end - 1], &v[r[1].start]) != Ordering::Greater) {
            return v;
        }
        let mut other = self.take(v.len());
        while runs.len() > 1 {
            let merged: Vec<Range<usize>> = runs.chunks(2).map(|p| p[0].start..p[p.len() - 1].end).collect();
            let (from, pairs, merged_ref, cmp) = (&v, &runs, &merged, &cmp);
            // Every thread writes its own piece of the result, whichever merges it falls
            // into: a merge of two long runs is shared by many threads, so the last rounds
            // are not left to one or two of them.
            self.fill(&mut other, 4, |start, piece| {
                let end = start + piece.len();
                let first = merged_ref.partition_point(|m| m.end <= start);
                for (k, m) in merged_ref.iter().enumerate().skip(first) {
                    if m.start >= end {
                        break;
                    }
                    let (lo, hi) = (start.max(m.start), end.min(m.end));
                    let out = &mut piece[lo - start..hi - start];
                    match &pairs[2 * k..pairs.len().min(2 * k + 2)] {
                        [one] => {
                            out.copy_from_slice(&from[lo - m.start + one.start..hi - m.start + one.start])
                        }
                        [a, b] => {
                            let (a, b) = (&from[a.clone()], &from[b.clone()]);
                            let (i, j) = (split(a, b, lo - m.start, cmp), split(a, b, hi - m.start, cmp));
                            merge(&a[i..j], &b[lo - m.start - i..hi - m.start - j], out, cmp);
                        }
                        _ => unreachable!("a round merges runs in pairs"),
                    }
                }
            });
            std::mem::swap(&mut v, &mut other);
            runs = merged;
        }
        v
    }

    /// The rows of a table in sorted order.
    fn order(&self, table: &[u32], rows: usize, cols: usize) -> Res<Sorted> {
        let packing = self.packing(table, rows, cols);
        let bits = packing.key + packing.index;
        // What is sorted is there twice, since runs are merged from one place to another, and
        // then the numbers of the rows.
        let element = match bits {
            0..=64 => 2,
            65..=128 => 4,
            _ => 1,
        };
        affordable(self, rows, cols, 2 * element + 1)?;
        Ok(match bits {
            0..=64 => Sorted::Narrow(self.packed(table, rows, &packing), packing),
            65..=128 => Sorted::Wide(self.packed(table, rows, &packing), packing),
            _ => {
                let mut indices = self.take(rows);
                self.fill(&mut indices, LIGHT, |start, piece| {
                    piece.iter_mut().zip(start as u32..).for_each(|(slot, i)| *slot = i);
                });
                Sorted::Rows(self.sort_by(indices, |a, b| {
                    compare(table, rows, *a as usize, table, rows, *b as usize, cols).then(a.cmp(b))
                }))
            }
        })
    }

    /// The bits that the columns of a table need.
    fn packing(&self, table: &[u32], rows: usize, cols: usize) -> Packing {
        let bits = |x: u32| u32::BITS - x.leading_zeros();
        let columns: Vec<u32> = (0..cols)
            .map(|c| {
                let column = &table[c * rows..(c + 1) * rows];
                let all = self.map(rows, LIGHT, |r| column[r].iter().fold(0, |all, x| all | x));
                bits(all.into_iter().fold(0, |all, x| all | x))
            })
            .collect();
        Packing { key: columns.iter().sum(), index: bits(rows.saturating_sub(1) as u32), columns }
    }

    /// The packed keys of the rows, sorted. The index in the low bits breaks ties, so
    /// equal rows keep their order.
    fn packed<P: Packed>(&self, table: &[u32], rows: usize, packing: &Packing) -> Memory<P> {
        let mut keys = self.take(rows);
        self.fill(&mut keys, 2, |start, piece| {
            for (k, p) in piece.iter_mut().enumerate() {
                let key = packing.columns.iter().enumerate();
                let key = key.fold(P::default(), |p, (c, bits)| p.push(*bits, table[c * rows + start + k]));
                *p = key.push(packing.index, (start + k) as u32);
            }
        });
        self.sort_by(keys, P::cmp)
    }
}

impl Default for Cores {
    fn default() -> Cores {
        Cores::new()
    }
}

/// Merges two sorted runs into `out`; on a tie, the element of `a` comes first.
fn merge<T: Copy, C: Fn(&T, &T) -> Ordering>(a: &[T], b: &[T], out: &mut [T], cmp: &C) {
    let (mut i, mut j) = (0, 0);
    for slot in out.iter_mut() {
        if j == b.len() || (i < a.len() && cmp(&a[i], &b[j]) != Ordering::Greater) {
            *slot = a[i];
            i += 1;
        } else {
            *slot = b[j];
            j += 1;
        }
    }
}

/// How many elements of `a` are among the first `k` elements that [`merge`] writes from the
/// sorted runs `a` and `b` ([`cross`]).
fn split<T, C: Fn(&T, &T) -> Ordering>(a: &[T], b: &[T], k: usize, cmp: &C) -> usize {
    cross(a.len(), b.len(), k, |i, j| cmp(&a[i], &b[j]) != Ordering::Greater)
}

/// The point where the path of a merge crosses the `k`-th diagonal: how many of the first
/// `k` elements come from the first of two sorted runs of `n` and `m` elements. The merge
/// takes element `i` of the first before element `j` of the second exactly when
/// `before(i, j)`, that is, when it is not greater, so the answer is the largest `i` for which
/// that holds of `i - 1` and `k - i`; with the same rule on ties, the merges of the pieces
/// between two such points are, together, the merge of the whole.
fn cross(n: usize, m: usize, k: usize, before: impl Fn(usize, usize) -> bool) -> usize {
    let (mut low, mut high) = (k.saturating_sub(m), k.min(n));
    while low < high {
        let i = low + (high - low).div_ceil(2);
        if before(i - 1, k - i) {
            low = i;
        } else {
            high = i - 1;
        }
    }
    low
}

/// The first index in `from..to` for which `less` does not hold, or `to`; `less` holds of a
/// first part of the range. Steps of growing width from `from`, then halving: few probes
/// if the answer is near.
fn gallop(from: usize, to: usize, less: impl Fn(usize) -> bool) -> usize {
    let (mut low, mut high, mut step) = (from, to, 1);
    while low < high {
        let probe = (low + step - 1).min(high - 1);
        if !less(probe) {
            high = probe;
            break;
        }
        (low, step) = (probe + 1, 2 * step);
    }
    while low < high {
        let middle = low + (high - low) / 2;
        if less(middle) {
            low = middle + 1;
        } else {
            high = middle;
        }
    }
    low
}

/// Row `i` of the table `x` of `xr` rows against row `j` of the table `y` of `yr` rows,
/// lexicographically over `cols` columns.
fn compare(x: &[u32], xr: usize, i: usize, y: &[u32], yr: usize, j: usize, cols: usize) -> Ordering {
    for c in 0..cols {
        match x[c * xr + i].cmp(&y[c * yr + j]) {
            Ordering::Equal => {}
            other => return other,
        }
    }
    Ordering::Equal
}

/// How a row of a table and its index are put into one integer: each column in as many bits
/// as its greatest element needs, the first highest, and the index lowest. Numeric order is then
/// the lexicographic order of the rows, equal rows by index. Codes are numbered from zero
/// without gaps, so a few columns fit into 64 bits unless there are very many constants.
struct Packing {
    columns: Vec<u32>,
    /// The sum of the bits of the columns.
    key: u32,
    index: u32,
}

/// An integer that holds a packed row.
trait Packed: Element + Ord {
    /// The number with `x` put behind it in `bits` bits, which are at least those of `x` and
    /// at most 32.
    fn push(self, bits: u32, x: u32) -> Self;
    /// The number without its lowest `bits` bits, which are at most 32.
    fn above(self, bits: u32) -> Self;
    /// The lowest `bits` bits, which are at most 32.
    fn below(self, bits: u32) -> u32;
}

impl Packed for u64 {
    fn push(self, bits: u32, x: u32) -> u64 {
        (self << bits) | u64::from(x)
    }
    fn above(self, bits: u32) -> u64 {
        self >> bits
    }
    fn below(self, bits: u32) -> u32 {
        (self & ((1 << bits) - 1)) as u32
    }
}

impl Packed for u128 {
    fn push(self, bits: u32, x: u32) -> u128 {
        (self << bits) | u128::from(x)
    }
    fn above(self, bits: u32) -> u128 {
        self >> bits
    }
    fn below(self, bits: u32) -> u32 {
        (self & ((1 << bits) - 1)) as u32
    }
}

/// The rows of a table in sorted order.
enum Sorted {
    Narrow(Memory<u64>, Packing),
    Wide(Memory<u128>, Packing),
    /// Rows that do not fit into 128 bits with their index: the row indices.
    Rows(Memory<u32>),
}

impl Sorted {
    /// The index of the `k`-th row in sorted order.
    fn index(&self, k: usize) -> u32 {
        match self {
            Sorted::Narrow(v, p) => v[k].below(p.index),
            Sorted::Wide(v, p) => v[k].below(p.index),
            Sorted::Rows(v) => v[k],
        }
    }

    /// Where the rows equal to row `i` of `a` (`n` rows) are, in sorted order: the first
    /// position and how many. `b` (`m` rows) is the table that was sorted.
    fn equal(&self, b: &[u32], m: usize, a: &[u32], n: usize, i: usize, cols: usize) -> (usize, usize) {
        fn run<P: Packed>(v: &[P], packing: &Packing, a: &[u32], n: usize, i: usize) -> (usize, usize) {
            let mut key = P::default();
            for (c, bits) in packing.columns.iter().enumerate() {
                let x = a[c * n + i];
                // No element of the column of `b` needs as many bits.
                if u32::BITS - x.leading_zeros() > *bits {
                    return (0, 0);
                }
                key = key.push(*bits, x);
            }
            let low = v.partition_point(|p| p.above(packing.index) < key);
            (low, v[low..].partition_point(|p| p.above(packing.index) == key))
        }
        match self {
            Sorted::Narrow(v, packing) => run(v, packing, a, n, i),
            Sorted::Wide(v, packing) => run(v, packing, a, n, i),
            Sorted::Rows(v) => {
                let low = v.partition_point(|j| compare(b, m, *j as usize, a, n, i, cols) == Ordering::Less);
                let len = v[low..]
                    .partition_point(|j| compare(b, m, *j as usize, a, n, i, cols) == Ordering::Equal);
                (low, len)
            }
        }
    }
}

impl Device for Cores {
    type Buffer = Block;

    fn name(&self) -> &str {
        "cores"
    }

    /// What lies on the shelf is taken first, or given back.
    fn room(&self) -> Option<usize> {
        streamlog_memory::room().map(|room| room + self.stock.lock().spare)
    }

    fn upload(&self, data: &[u32]) -> Res<Block> {
        let mut out = self.take(data.len());
        self.fill(&mut out, LIGHT, |start, piece| piece.copy_from_slice(&data[start..start + piece.len()]));
        Ok(Block(out))
    }

    fn download(&self, buffer: &Block, len: usize) -> Res<Vec<u32>> {
        need("download", buffer, len)?;
        let mut out = vec![0; len];
        self.fill(&mut out, LIGHT, |start, piece| piece.copy_from_slice(&buffer[start..start + piece.len()]));
        Ok(out)
    }

    fn upload_vec(&self, data: Vec<u32>) -> Res<Block> {
        Ok(Block(self.stock.adopt(data)))
    }

    fn download_vec(&self, buffer: Block, len: usize) -> Res<Vec<u32>> {
        need("download", &buffer, len)?;
        // Memory from the shelf may be much larger than what is in it: that is not given away.
        if buffer.0.data.len() - len > len / 8 {
            return self.download(&buffer, len);
        }
        let mut data = buffer.0.leave();
        data.truncate(len);
        Ok(data)
    }

    fn assemble(&self, parts: &[(&Block, usize, usize)]) -> Res<Block> {
        // Where each range begins in the result.
        let (mut starts, mut total) = (Vec::with_capacity(parts.len()), 0);
        for (buffer, start, len) in parts {
            need("assemble", buffer, start + len)?;
            starts.push(total);
            total += len;
        }
        let mut out = self.take(total);
        self.fill(&mut out, LIGHT, |first, piece| {
            let mut done = 0;
            // The last range that begins at or before the piece, and those after it.
            let from = starts.partition_point(|s| *s <= first).saturating_sub(1);
            for ((buffer, start, len), at) in parts[from..].iter().zip(&starts[from..]) {
                if done == piece.len() {
                    break;
                }
                let skip = first + done - at;
                let count = (len - skip).min(piece.len() - done);
                piece[done..done + count].copy_from_slice(&buffer[start + skip..][..count]);
                done += count;
            }
        });
        Ok(Block(out))
    }

    fn matches(&self, store: &Block, plan: &Block, pairs: usize) -> Res<Block> {
        let requests = plan.first().copied().unwrap_or(0) as usize;
        need("matches", plan, 1 + HEAD * requests)?;
        let mut counted = 0;
        for r in 0..requests {
            let head = Head::read(plan, r);
            if head.pair_start != counted {
                return Err(format!("matches: request {r} does not start at pair {counted}"));
            }
            counted += head.rows;
        }
        if counted != pairs {
            return Err(format!("matches: the plan has {counted} pairs, not {pairs}"));
        }
        let mut flags = self.take(pairs);
        self.fill(&mut flags, 4, |start, piece| {
            if piece.is_empty() {
                return;
            }
            let mut r = request_of(plan, start);
            let mut head = Head::read(plan, r);
            for (k, flag) in piece.iter_mut().enumerate() {
                let pair = start + k;
                while pair >= head.pair_start + head.rows {
                    r += 1;
                    head = Head::read(plan, r);
                }
                let i = head.row_start + (pair - head.pair_start);
                let fits = (0..head.arity).all(|j| {
                    let entry = &plan[head.pattern + 3 * j..head.pattern + 3 * j + 3];
                    let here = store[entry[0] as usize + i];
                    match entry[1] {
                        ANY => true,
                        CONST => here == entry[2],
                        _ => here == store[entry[2] as usize + i],
                    }
                });
                *flag = u32::from(fits);
            }
        });
        Ok(Block(flags))
    }

    fn scan(&self, x: &Block, n: usize) -> Res<(Block, usize)> {
        need("scan", x, n)?;
        let x = &x[..n];
        let sums = self.map(n, LIGHT, |r| x[r].iter().map(|v| u64::from(*v)).sum::<u64>());
        let total: u64 = sums.iter().sum();
        if total >= u64::from(NONE) {
            return Err("scan: the total does not fit in 32 bits".into());
        }
        let mut bases = Vec::with_capacity(sums.len());
        let mut sum = 0;
        for s in &sums {
            bases.push(sum);
            sum += s;
        }
        let size = self.size(n, LIGHT);
        let mut out = self.take(n);
        self.fill(&mut out, LIGHT, |start, piece| {
            let mut sum = bases[start / size];
            for (slot, v) in piece.iter_mut().zip(&x[start..]) {
                *slot = sum as u32;
                sum += u64::from(*v);
            }
        });
        Ok((Block(out), total as usize))
    }

    /// Ignores `positions`, as `cpu` does: each part counts its own flags.
    fn compact(&self, flags: &Block, positions: &Block, n: usize, total: usize) -> Res<Block> {
        need("compact", flags, n)?;
        need("compact", positions, n)?;
        let flags = &flags[..n];
        let counts = self.map(n, 2, |r| flags[r].iter().filter(|f| **f != 0).count());
        let set: usize = counts.iter().sum();
        if set != total {
            return Err(format!("compact: {set} flags are set, not {total}"));
        }
        let ranges = self.ranges(n, 2);
        let mut out = self.take(total);
        self.fill_lengths(&mut out, &counts, |k, piece| {
            let r = ranges[k].clone();
            let indices = r.filter(|i| flags[*i] != 0);
            for (slot, i) in piece.iter_mut().zip(indices) {
                *slot = i as u32;
            }
        });
        Ok(Block(out))
    }

    fn project(&self, store: &Block, plan: &Block, pairs: &Block, found: usize, width: usize) -> Res<Block> {
        need("project", pairs, found)?;
        let mut out = self.take((1 + width) * found);
        self.fill_columns(&mut out, found, 8, |start, columns| {
            for k in 0..columns[0].len() {
                let pair = pairs[start + k] as usize;
                let r = request_of(plan, pair);
                let head = Head::read(plan, r);
                let row = head.row_start + (pair - head.pair_start);
                columns[0][k] = r as u32;
                for (w, column) in columns[1..].iter_mut().enumerate() {
                    column[k] =
                        if w < head.width { store[plan[head.projection + w] as usize + row] } else { 0 };
                }
            }
        });
        Ok(Block(out))
    }

    fn gather(&self, table: &Block, rows: usize, cols: usize, index: &Block, m: usize) -> Res<Block> {
        need("gather", table, rows * cols)?;
        need("gather", index, m)?;
        let index = &index[..m];
        if cols > 0 {
            let outside = self.map(m, LIGHT, |r| index[r].iter().copied().find(|i| *i as usize >= rows));
            if let Some(i) = outside.into_iter().flatten().next() {
                return Err(format!("gather: index {i} in a table of {rows} rows"));
            }
        }
        let mut out = self.take(cols * m);
        self.fill_columns(&mut out, m, 2 * cols, |start, columns| {
            for (j, column) in columns.iter_mut().enumerate() {
                let from = &table[j * rows..(j + 1) * rows];
                for (slot, i) in column.iter_mut().zip(&index[start..]) {
                    *slot = from[*i as usize];
                }
            }
        });
        Ok(Block(out))
    }

    fn sort(&self, table: &Block, rows: usize, cols: usize) -> Res<Block> {
        need("sort", table, rows * cols)?;
        let sorted = self.order(table, rows, cols)?;
        let mut out = self.take(rows);
        self.fill(&mut out, LIGHT, |start, piece| {
            for (k, slot) in piece.iter_mut().enumerate() {
                *slot = sorted.index(start + k);
            }
        });
        Ok(Block(out))
    }

    fn unique(&self, table: &Block, rows: usize, cols: usize) -> Res<Block> {
        need("unique", table, rows * cols)?;
        let mut out = self.take(rows);
        self.fill(&mut out, 4, |start, piece| {
            for (k, flag) in piece.iter_mut().enumerate() {
                let i = start + k;
                *flag =
                    u32::from(i == 0 || compare(table, rows, i, table, rows, i - 1, cols) != Ordering::Equal);
            }
        });
        Ok(Block(out))
    }

    /// `b` is sorted once; each row of `a` finds its run of equal rows by binary search,
    /// and the pairs are written in parts of equal length, each finding its first row of
    /// `a` by binary search in the offsets.
    fn join(&self, a: &Block, n: usize, b: &Block, m: usize, cols: usize) -> Res<(Block, Block, usize)> {
        need("join", a, n * cols)?;
        need("join", b, m * cols)?;
        if n == 0 || m == 0 {
            return Ok((Block(self.take(0)), Block(self.take(0)), 0));
        }
        let sorted = self.order(b, m, cols)?;
        let (mut starts, mut counts) = (self.take::<u32>(n), self.take::<u32>(n));
        self.fill2(&mut starts, &mut counts, 32, |start, s, c| {
            for (k, (s, c)) in s.iter_mut().zip(c).enumerate() {
                let (low, len) = sorted.equal(b, m, a, n, start + k, cols);
                (*s, *c) = (low as u32, len as u32);
            }
        });
        let counts = Block(counts);
        let pairs: u64 =
            self.map(n, LIGHT, |r| counts[r].iter().map(|c| u64::from(*c)).sum::<u64>()).iter().sum();
        if pairs >= u64::from(NONE) {
            return Err("join: the result does not fit in 32 bits".into());
        }
        let (offsets, total) = self.scan(&counts, n)?;
        affordable(self, total, 2, 2)?;
        let (mut left, mut right) = (self.take(total), self.take(total));
        self.fill2(&mut left, &mut right, 2, |start, l, r| {
            if l.is_empty() {
                return;
            }
            // The last row of `a` whose pairs start at or before `start`.
            let mut i = offsets.partition_point(|o| *o as usize <= start) - 1;
            for (k, (l, r)) in l.iter_mut().zip(r).enumerate() {
                let t = start + k;
                while t >= (offsets[i] + counts[i]) as usize {
                    i += 1;
                }
                *l = i as u32;
                *r = sorted.index(starts[i] as usize + (t - offsets[i] as usize));
            }
        });
        Ok((Block(left), Block(right), total))
    }

    /// Each piece of `a` walks along `b` from where the row before it belongs: the rows of `a`
    /// usually ascend too, and then neighbours are close to each other in `b`.
    fn difference(&self, a: &Block, n: usize, b: &Block, m: usize, cols: usize) -> Res<Block> {
        need("difference", a, n * cols)?;
        need("difference", b, m * cols)?;
        let mut out = self.take(n);
        self.fill(&mut out, 16, |start, piece| {
            let mut at = 0;
            for (k, flag) in piece.iter_mut().enumerate() {
                let less = |j: usize| compare(b, m, j, a, n, start + k, cols) == Ordering::Less;
                at = if at == 0 || less(at - 1) { gallop(at, m, less) } else { gallop(0, at, less) };
                let there = at < m && compare(b, m, at, a, n, start + k, cols) == Ordering::Equal;
                *flag = u32::from(!there);
            }
        });
        Ok(Block(out))
    }

    /// Every thread writes its own piece of the result, from where the merge crosses its
    /// start. Between two rows of `b` the rows of `a` are copied as they lie, so a small `b`
    /// costs little more than the copy.
    fn merge(&self, a: &Block, n: usize, b: &Block, m: usize, cols: usize) -> Res<Block> {
        need("merge", a, n * cols)?;
        need("merge", b, m * cols)?;
        let before = |i: usize, j: usize| compare(a, n, i, b, m, j, cols) != Ordering::Greater;
        let mut out = self.take(cols * (n + m));
        self.fill_columns(&mut out, n + m, 2 * cols, |start, columns| {
            let len = columns.first().map_or(0, |c| c.len());
            let (mut i, last) = (cross(n, m, start, before), cross(n, m, start + len, before));
            let mut at = 0;
            let mut copy = |from: &[u32], rows: usize, first: usize, count: usize| {
                for (c, column) in columns.iter_mut().enumerate() {
                    column[at..at + count].copy_from_slice(&from[c * rows + first..][..count]);
                }
                at += count;
            };
            for j in start - i..start + len - last {
                let next = gallop(i, last, |i| before(i, j));
                copy(a, n, i, next - i);
                copy(b, m, j, 1);
                i = next;
            }
            copy(a, n, i, last - i);
        });
        Ok(Block(out))
    }

    fn filter(&self, table: &Block, rows: usize, cols: usize, tests: &[u32]) -> Res<Block> {
        need("filter", table, rows * cols)?;
        check_tests(tests, cols)?;
        let mut out = self.take(rows);
        self.fill(&mut out, 4, |start, piece| {
            for (k, flag) in piece.iter_mut().enumerate() {
                *flag = u32::from(passes(table, rows, tests, start + k));
            }
        });
        Ok(Block(out))
    }

    fn reduce(
        &self,
        table: &Block,
        rows: usize,
        cols: usize,
        keys: usize,
        op: u32,
        value: usize,
    ) -> Res<(Block, usize)> {
        need("reduce", table, rows * cols)?;
        check_reduce(cols, keys, op, value)?;
        let first = |i: usize| i == 0 || compare(table, rows, i, table, rows, i - 1, keys) != Ordering::Equal;
        let starts = self.map(rows, 4, |r| r.filter(|i| first(*i)).collect::<Vec<usize>>()).concat();
        let groups = starts.len();
        let mut out = self.take((keys + 1) * groups);
        let over = AtomicBool::new(false);
        // A group costs as much as it has rows, on average.
        self.fill_columns(&mut out, groups, 4 * rows.div_ceil(groups.max(1)), |first, columns| {
            for k in 0..columns[0].len() {
                let g = first + k;
                let (start, end) = (starts[g], starts.get(g + 1).copied().unwrap_or(rows));
                for (j, key) in columns[..keys].iter_mut().enumerate() {
                    key[k] = table[j * rows + start];
                }
                let elements = (start..end).map(|i| table[value * rows + i]);
                match aggregate(op, end - start, elements) {
                    Some(element) => columns[keys][k] = element,
                    None => over.store(true, AtomicOrdering::Relaxed),
                }
            }
        });
        if over.into_inner() {
            return Err("reduce: a count or a sum does not fit in 32 bits".into());
        }
        Ok((Block(out), groups))
    }

    fn arith(
        &self,
        table: &Block,
        rows: usize,
        cols: usize,
        op: u32,
        operands: &[u32],
    ) -> Res<(Block, Block)> {
        need("arith", table, rows * cols)?;
        check_arith(cols, op, operands)?;
        let (mut results, mut flags) = (self.take(rows), self.take(rows));
        self.fill2(&mut results, &mut flags, 4, |first, results, flags| {
            for (k, (result, flag)) in results.iter_mut().zip(flags.iter_mut()).enumerate() {
                let i = first + k;
                let (a, b) =
                    (operand_of(table, rows, operands, 0, i), operand_of(table, rows, operands, 1, i));
                (*result, *flag) = match arith_of(op, a, b) {
                    Ok(Some(e)) => (e, 1),
                    Ok(None) => (0, 0),
                    Err(_) => (0, 2),
                };
            }
        });
        if self.map(rows, LIGHT, |r| flags[r].contains(&2)).contains(&true) {
            return Err("arith: a result does not fit in 32 bits".into());
        }
        Ok((Block(results), Block(flags)))
    }

    /// Whole rows of the result in each part, so that no element is written by two threads.
    fn product(&self, a: &Block, b: &Block, n: usize) -> Res<Block> {
        let w = n.div_ceil(32);
        need("product", a, n * w)?;
        need("product", b, n * w)?;
        let mut out = self.take(n * w);
        if w == 0 {
            return Ok(Block(out));
        }
        // A row of the result ORs a row of `b` for every bit of its own: `w` elements each.
        let per = self.size(n, n * w);
        self.each(out.chunks_mut(per * w).collect(), |k, piece| products_of(a, b, n, k * per, piece));
        Ok(Block(out))
    }

    /// The elements of the first matrix are looked at, and for every bit a row of the second is
    /// joined, some eight elements at once.
    fn product_work(&self, n: usize, ones: usize) -> f64 {
        let w = n.div_ceil(32) as f64;
        n as f64 * w + ones as f64 * (4.0 + w / 8.0)
    }

    fn rest(&self) {
        self.stock.rest();
    }
}

/// As [`product_rows`](crate::device::product_rows), from bit to bit instead of over every column,
/// four rows of `b` at a time, and no further once every bit is set.
fn products_of(a: &[u32], b: &[u32], n: usize, first: usize, out: &mut [u32]) {
    let w = n.div_ceil(32);
    let row_of = |k: usize| &b[k * w..(k + 1) * w];
    'rows: for (r, row) in out.chunks_exact_mut(w).enumerate() {
        row.fill(0);
        let (mut some, mut waiting) = ([0; 4], 0);
        // How many rows of `b` are in it, and how many there will be when it is looked at again.
        let (mut joined, mut look) = (0, 32);
        let bits = &a[(first + r) * w..(first + r + 1) * w];
        for (e, word) in bits.iter().enumerate() {
            let mut bits = if e + 1 == w { word & last_mask(n) } else { *word };
            while bits != 0 {
                some[waiting] = e * 32 + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                waiting += 1;
                if waiting == some.len() {
                    waiting = 0;
                    let [p, q, s, t] = some.map(row_of);
                    for ((((x, p), q), s), t) in row.iter_mut().zip(p).zip(q).zip(s).zip(t) {
                        *x |= p | q | s | t;
                    }
                    joined += 4;
                    if joined == look {
                        look *= 2;
                        row[w - 1] &= last_mask(n);
                        if row[w - 1] == last_mask(n) && row[..w - 1].iter().all(|x| *x == u32::MAX) {
                            continue 'rows;
                        }
                    }
                }
            }
        }
        for k in &some[..waiting] {
            row.iter_mut().zip(row_of(*k)).for_each(|(x, y)| *x |= y);
        }
        row[w - 1] &= last_mask(n);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::conformance::Rng;

    fn stock() -> Arc<Stock> {
        Arc::new(Stock { shelf: Mutex::default(), workers: Arc::new(Scoped) })
    }

    /// Runs nothing and writes down the new memory it is told of.
    #[derive(Debug, Default)]
    struct Told(Mutex<Vec<(usize, usize)>>);

    impl Workers for Told {
        fn run(&self, n: usize, part: &(dyn Fn(usize) + Sync)) {
            (0..n).for_each(part);
        }

        fn new_memory(&self, start: *const u8, bytes: usize) {
            self.0.lock().unwrap().push((start.addr(), bytes));
        }
    }

    #[test]
    fn the_workers_are_told_of_new_memory_and_not_of_what_is_used_again() {
        let told = Arc::new(Told::default());
        let device = Cores::with_workers(2, 1, told.clone());
        let first = device.take::<u64>(100_000);
        let (at, bytes) = told.0.lock().unwrap()[0];
        assert_eq!(at, first.as_ptr().addr());
        assert_eq!(bytes, Stock::rounded(100_000) * 8);
        drop(first);
        drop(device.take::<u64>(99_000));
        // Too small for the shelf, and so for large pages.
        drop(device.take::<u32>(100));
        assert_eq!(told.0.lock().unwrap().len(), 1);
        drop(device.take::<u32>(100_000));
        assert_eq!(told.0.lock().unwrap().len(), 2);
    }

    #[test]
    fn a_buffer_takes_the_memory_of_one_that_was_dropped() {
        let stock = stock();
        let first = stock.take::<u32>(100_000);
        let at = first.as_ptr();
        // It is in use: the next one has memory of its own.
        assert_ne!(stock.take::<u32>(100_000).as_ptr(), at);
        drop(stock.take::<u32>(300_000));
        drop(first);
        // A little more and a good deal less than before fit; more than twice too large does not,
        // nor does memory for elements of another size.
        assert_eq!(stock.take::<u32>(100_001).as_ptr(), at);
        assert_eq!(stock.take::<u32>(60_000).len(), 60_000);
        assert_ne!(stock.take::<u32>(20_000).as_ptr(), at);
        assert_ne!(stock.take::<u64>(50_000).as_ptr().addr(), at.addr());
        // Small ones do not come from the shelf and do not go there.
        let shelved = stock.lock().spares.len();
        drop(stock.take::<u32>(1000));
        assert_eq!(stock.take::<u32>(0).len(), 0);
        assert_eq!(stock.lock().spares.len(), shelved);
    }

    #[test]
    fn a_buffer_is_made_of_a_vector_and_a_vector_of_a_buffer_where_they_are() {
        let device = Cores::with(2, 1);
        let counts = || {
            let shelf = device.stock.lock();
            (shelf.lent, shelf.asked)
        };
        for n in [0, 10, 100_000] {
            let data: Vec<u32> = (0..n).collect();
            let at = data.as_ptr();
            let buffer = device.upload_vec(data).unwrap();
            assert_eq!(buffer.as_ptr(), at);
            let back = device.download_vec(buffer, n as usize).unwrap();
            assert_eq!(back.as_ptr(), at);
            assert!(back.into_iter().eq(0..n));
            assert_eq!(counts(), (0, 0), "{n} elements that came and left");
        }
        // One that came goes to the shelf like any other; what has more memory than an eighth above
        // what is asked for stays, and a copy leaves.
        let buffer = device.upload_vec((0..100_000).collect()).unwrap();
        let at = buffer.as_ptr();
        assert_eq!(device.download_vec(buffer, 50_000).unwrap(), (0..50_000).collect::<Vec<u32>>());
        assert_eq!(counts(), (0, 0));
        assert_eq!(device.take::<u32>(90_000).as_ptr(), at);
        assert!(device.download_vec(device.upload(&[1, 2]).unwrap(), 3).is_err());
    }

    #[test]
    fn the_shelf_holds_little_more_than_was_needed_at_one_time() {
        let stock = stock();
        let rng = &mut Rng::new(5);
        let mut held: Vec<Memory<u32>> = Vec::new();
        let mut wide: Vec<Memory<u64>> = Vec::new();
        let mut most = 0;
        for _ in 0..1000 {
            let there = |shelf: &Shelf| shelf.lent + shelf.spare;
            let before = there(&stock.lock());
            let below = 1 << (17 + rng.below(4));
            let n = Stock::SMALL + rng.below(below);
            match rng.below(6) {
                0 | 1 => held.push(stock.take(n)),
                2 => wide.push(stock.take(n)),
                3 if !wide.is_empty() => drop(wide.swap_remove(rng.below(wide.len()))),
                4 | 5 if !held.is_empty() => drop(held.swap_remove(rng.below(held.len()))),
                _ => {}
            }
            let asked: usize = held.iter().map(|b| 4 * b.len()).sum::<usize>()
                + wide.iter().map(|b| 8 * b.len()).sum::<usize>();
            most = most.max(asked);
            let shelf = stock.lock();
            assert_eq!((shelf.asked, shelf.most), (asked, most));
            assert_eq!(shelf.spare, shelf.spares.iter().map(Spare::bytes).sum::<usize>());
            let lent = held.iter().map(|b| 4 * b.data.len()).sum::<usize>()
                + wide.iter().map(|b| 8 * b.data.len()).sum::<usize>();
            assert_eq!(shelf.lent, lent);
            // Only new memory makes it more, and then nothing lies there that it could do without.
            if there(&shelf) > before {
                assert!(shelf.spare == 0 || there(&shelf) <= most + most / 8);
            }
        }
        stock.rest();
        assert!(stock.lock().spare <= Stock::KEPT);
        held.clear();
        wide.clear();
        stock.rest();
        let shelf = stock.lock();
        assert!(shelf.spare <= Stock::KEPT);
        assert_eq!((shelf.asked, shelf.lent, shelf.most), (0, 0, 0));
    }

    #[test]
    fn a_result_that_does_not_fit_is_found_in_every_part() {
        use crate::device::{ADD, CODE, COLUMN, SUM, ZERO};
        let device = Cores::with(5, 1);
        let rows = 23;
        // One group per row, whose number fits, but not its sum with one more, or two of them.
        for at in 0..rows {
            let mut numbers = vec![ZERO + 1; rows];
            numbers[at] = NONE - 1;
            let table = device.upload(&numbers).unwrap();
            let sums = device.arith(&table, rows, 1, ADD, &[COLUMN, 0, CODE, ZERO + 1]);
            assert!(sums.is_err_and(|why| why.contains("32 bits")), "arith, row {at}");
            let keys = (0..2 * rows as u32).map(|i| i / 2);
            let twice = numbers.iter().flat_map(|n| [*n, *n]);
            let table = device.upload(&keys.chain(twice).collect::<Vec<_>>()).unwrap();
            let sums = device.reduce(&table, 2 * rows, 2, 1, SUM, 1);
            assert!(sums.is_err_and(|why| why.contains("32 bits")), "reduce, group {at}");
        }
    }

    /// However an evaluation ends, hardly any memory stays on the shelf: neither that of the
    /// steps nor that of the tables, which are dropped last. The same after a batch.
    #[test]
    fn an_evaluation_gives_its_memory_back() {
        use crate::datalog::{Atom, Rule, Rules, Slot, evaluate_within};
        use crate::{Arg, ColumnEngine, Engine, Request};
        use streamlog_core::{Symbol, Term};
        // One buffer of a column of `p` alone is larger than what may be kept.
        const ROWS: usize = 600_000;
        const { assert!(4 * 2 * ROWS > Stock::KEPT) };
        let atom = |p: &str, x, y| Atom {
            pred: Symbol::new(p),
            args: vec![Slot::Var(x), Slot::Var(y)],
            negated: false,
            aggregate: None,
        };
        let numbers: Vec<_> =
            (0..ROWS as i64).map(|i| vec![Term::int(2 * i), Term::int(2 * i + 1)]).collect();
        let mut rules = Rules::default();
        rules.tables.insert(Symbol::new("e"), numbers.clone().into());
        rules.arity.extend([(Symbol::new("e"), 2), (Symbol::new("p"), 2)]);
        rules.rules.push(Rule { head: atom("p", 0, 1), body: vec![atom("e", 0, 1)] });
        rules.rules.push(Rule { head: atom("p", 1, 0), body: vec![atom("e", 0, 1)] });
        // The rows of `p` are twice those of `e`: the second limit is found on the device.
        for (limit, fits) in [(2 * ROWS, true), (2 * ROWS - 1, false)] {
            let device = Cores::with(3, 1);
            assert_eq!(evaluate_within(&device, &rules, limit).is_ok(), fits, "limit {limit}");
            let shelf = device.stock.lock();
            assert_eq!((shelf.asked, shelf.lent), (0, 0), "limit {limit}: a buffer is in use");
            assert!(shelf.spare <= Stock::KEPT, "limit {limit}: {} bytes are kept", shelf.spare);
        }
        let device = Cores::with(3, 1);
        let ext = [(Symbol::new("e"), numbers.into())].into_iter().collect();
        let engine = ColumnEngine::new(device.clone(), &ext).unwrap();
        let all =
            Request { pred: Symbol::new("e"), args: vec![Arg::Var(0), Arg::Var(1)], project: vec![0, 1] };
        assert_eq!(engine.evaluate(&[all]).unwrap()[0].len(), ROWS);
        let spare = device.stock.lock().spare;
        assert!(spare <= Stock::KEPT, "{spare} bytes are kept after a batch");
    }

    #[test]
    fn more_threads_take_part_the_more_work_there_is() {
        let parts = |threads: usize, grain: usize, n: usize, cost: usize| {
            let device = Cores::with(threads, grain);
            let ranges = device.ranges(n, cost);
            assert_eq!(ranges.iter().map(ExactSizeIterator::len).sum::<usize>(), n);
            ranges.len()
        };
        let grain = Cores::GRAIN;
        assert_eq!(parts(128, grain, 3 * grain, 1), 1);
        assert_eq!(parts(128, grain, 4 * grain, 1), 3);
        assert_eq!(parts(128, grain, 2 * grain, 2), 3);
        assert_eq!(parts(16, grain, 86 * grain, 1), 16);
        assert_eq!(parts(128, grain, 86 * grain, 1), 16);
        assert_eq!(parts(128, grain, 1000 * grain, 1), 54);
        assert_eq!(parts(128, grain, 60 * grain, 100), 128);
        // With a small grain, as the tests use it, a short input is cut for every thread.
        assert_eq!(parts(16, 1, 23, 1), 12);
        assert_eq!(parts(5, 2, 23, 1), 5);
    }

    #[test]
    fn new_memory_has_room_for_an_eighth_more_at_most() {
        for n in (0..100).chain([1000, 4096, 100_000, 5_100_800, 1 << 28, (1 << 28) + 1]) {
            assert!((n..=n + n / 8).contains(&Stock::rounded(n)), "{n}");
        }
    }
}
