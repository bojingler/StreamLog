//! `cores`: the primitives of the device contract on every core of the machine.
//!
//! Every primitive returns what [`Cpu`](crate::Cpu) returns, bit for bit; only the way
//! there differs. The work of a primitive is cut into consecutive parts, at most one per
//! thread and none smaller than the *grain*. The parts run at the same time on the device's
//! [`Workers`]: scoped threads of the standard library started for the step, unless others
//! are given (`streamlog-devices` gives a pool of threads that live as long as the
//! process). Every element of a result is written by the part that owns it, so the result
//! does not depend on the order in which the parts finish. An input smaller than the grain
//! is done on the calling thread alone, where handing out parts would cost more than it
//! saves.
//!
//! Where a CPU does better with another algorithm than a GPU, this device uses it. The
//! contract fixes results, not algorithms:
//!
//! - `sort` sorts *packed keys* (the columns of a row and its index in one integer, for
//!   tables of up to three columns) by a merge sort: the parts are sorted side by side, then
//!   merged in pairs, each round cut among all threads (see `split`). A table of four
//!   columns or more is sorted by comparing rows.
//! - `join` sorts `b` once and finds the rows of `b` equal to each row of `a` by binary
//!   search; `difference` searches `b`, which arrives sorted, the same way.
//! - `scan` and `compact` count per part first, then write per part.

use crate::device::{
    ANY, CONST, Device, HEAD, Head, NONE, Res, aggregate, arith_of, check_arith, check_reduce, check_tests,
    group_starts, need, operand_of, passes, product_rows, request_of,
};
use std::cmp::Ordering;
use std::ops::Range;
use std::sync::{Arc, Mutex, PoisonError};

/// What runs the parts of a step of [`Cores`].
pub trait Workers: Send + Sync + std::fmt::Debug {
    /// Calls `part(0)`, …, `part(n - 1)`, as many of them at the same time as there are
    /// threads, and returns when every call has returned; then a panic of a part is passed
    /// on. Part 0 may run on the calling thread.
    fn run(&self, n: usize, part: &(dyn Fn(usize) + Sync));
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

/// The reference primitives, on several threads.
#[derive(Clone, Debug)]
pub struct Cores {
    threads: usize,
    grain: usize,
    workers: Arc<dyn Workers>,
}

impl Cores {
    /// The smallest part of a primitive, in elements, by default.
    pub const GRAIN: usize = 1 << 15;

    /// One thread per core of the machine, and the default grain.
    pub fn new() -> Cores {
        Cores::with(std::thread::available_parallelism().map_or(1, |n| n.get()), Cores::GRAIN)
    }

    /// At most `threads` threads, and parts of at least `grain` elements. The tests use a
    /// small grain, which cuts even a short input into as many parts as there are threads.
    pub fn with(threads: usize, grain: usize) -> Cores {
        Cores::with_workers(threads, grain, Arc::new(Scoped))
    }

    /// As [`Cores::with`], with the parts of every step run by `workers`.
    pub fn with_workers(threads: usize, grain: usize, workers: Arc<dyn Workers>) -> Cores {
        Cores { threads: threads.max(1), grain: grain.max(1), workers }
    }

    pub fn threads(&self) -> usize {
        self.threads
    }

    /// The length of a part of `n` elements; every part has it but the last.
    fn size(&self, n: usize) -> usize {
        let parts = (n / self.grain).clamp(1, self.threads);
        n.div_ceil(parts).max(1)
    }

    /// The parts of `0..n`, in order.
    fn ranges(&self, n: usize) -> Vec<Range<usize>> {
        if n == 0 {
            return std::iter::once(0..0).collect();
        }
        let size = self.size(n);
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
    fn map<T: Send, F: Fn(Range<usize>) -> T + Sync>(&self, n: usize, f: F) -> Vec<T> {
        let ranges = self.ranges(n);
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
    fn fill<T: Send, F: Fn(usize, &mut [T]) + Sync>(&self, out: &mut [T], f: F) {
        let size = self.size(out.len());
        if size >= out.len() {
            f(0, out);
            return;
        }
        self.each(out.chunks_mut(size).collect(), |k, piece| f(k * size, piece));
    }

    /// [`Cores::fill`] over two outputs of the same length, cut alike.
    fn fill2<A: Send, B: Send, F>(&self, a: &mut [A], b: &mut [B], f: F)
    where
        F: Fn(usize, &mut [A], &mut [B]) + Sync,
    {
        debug_assert_eq!(a.len(), b.len());
        let size = self.size(a.len());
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
    fn fill_columns<F: Fn(usize, &mut [&mut [u32]]) + Sync>(&self, out: &mut [u32], m: usize, f: F) {
        if m == 0 {
            return;
        }
        let size = self.size(m);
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
    fn sort_by<T, C>(&self, mut v: Vec<T>, cmp: C) -> Vec<T>
    where
        T: Copy + Send + Sync,
        C: Fn(&T, &T) -> Ordering + Sync,
    {
        let mut runs = self.ranges(v.len());
        if runs.len() == 1 {
            v.sort_unstable_by(&cmp);
            return v;
        }
        self.fill(&mut v, |_, piece| piece.sort_unstable_by(&cmp));
        let mut other = v.clone();
        while runs.len() > 1 {
            let merged: Vec<Range<usize>> = runs.chunks(2).map(|p| p[0].start..p[p.len() - 1].end).collect();
            let (from, pairs, merged_ref, cmp) = (&v, &runs, &merged, &cmp);
            // Every thread writes its own piece of the result, whichever merges it falls
            // into: a merge of two long runs is shared by many threads, so the last rounds
            // are not left to one or two of them.
            self.fill(&mut other, |start, piece| {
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
    fn order(&self, table: &[u32], rows: usize, cols: usize) -> Sorted {
        let packing = self.packing(table, rows, cols);
        match packing.key + packing.index {
            0..=64 => Sorted::Narrow(self.packed(table, rows, &packing), packing),
            65..=128 => Sorted::Wide(self.packed(table, rows, &packing), packing),
            _ => {
                let indices = (0..rows as u32).collect();
                Sorted::Rows(self.sort_by(indices, |a, b| {
                    compare(table, rows, *a as usize, table, rows, *b as usize, cols).then(a.cmp(b))
                }))
            }
        }
    }

    /// The bits that the columns of a table need.
    fn packing(&self, table: &[u32], rows: usize, cols: usize) -> Packing {
        let bits = |x: u32| u32::BITS - x.leading_zeros();
        let columns: Vec<u32> = (0..cols)
            .map(|c| {
                let column = &table[c * rows..(c + 1) * rows];
                let all = self.map(rows, |r| column[r].iter().fold(0, |all, x| all | x));
                bits(all.into_iter().fold(0, |all, x| all | x))
            })
            .collect();
        Packing { key: columns.iter().sum(), index: bits(rows.saturating_sub(1) as u32), columns }
    }

    /// The packed keys of the rows, sorted. The index in the low bits breaks ties, so
    /// equal rows keep their order.
    fn packed<P: Packed>(&self, table: &[u32], rows: usize, packing: &Packing) -> Vec<P> {
        let mut keys = vec![P::default(); rows];
        self.fill(&mut keys, |start, piece| {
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
trait Packed: Copy + Ord + Default + Send + Sync {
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
    Narrow(Vec<u64>, Packing),
    Wide(Vec<u128>, Packing),
    /// Rows that do not fit into 128 bits with their index: the row indices.
    Rows(Vec<u32>),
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
    type Buffer = Vec<u32>;

    fn name(&self) -> &str {
        "cores"
    }

    fn upload(&self, data: &[u32]) -> Res<Vec<u32>> {
        Ok(data.to_vec())
    }

    fn download(&self, buffer: &Vec<u32>, len: usize) -> Res<Vec<u32>> {
        need("download", buffer, len)?;
        Ok(buffer[..len].to_vec())
    }

    fn assemble(&self, parts: &[(&Vec<u32>, usize, usize)]) -> Res<Vec<u32>> {
        let mut out = Vec::with_capacity(parts.iter().map(|p| p.2).sum());
        for (buffer, start, len) in parts {
            need("assemble", buffer, start + len)?;
            out.extend_from_slice(&buffer[*start..start + len]);
        }
        Ok(out)
    }

    fn matches(&self, store: &Vec<u32>, plan: &Vec<u32>, pairs: usize) -> Res<Vec<u32>> {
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
        let mut flags = vec![0; pairs];
        self.fill(&mut flags, |start, piece| {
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
        Ok(flags)
    }

    fn scan(&self, x: &Vec<u32>, n: usize) -> Res<(Vec<u32>, usize)> {
        need("scan", x, n)?;
        let x = &x[..n];
        let sums = self.map(n, |r| x[r].iter().map(|v| u64::from(*v)).sum::<u64>());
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
        let size = self.size(n);
        let mut out = vec![0; n];
        self.fill(&mut out, |start, piece| {
            let mut sum = bases[start / size];
            for (slot, v) in piece.iter_mut().zip(&x[start..]) {
                *slot = sum as u32;
                sum += u64::from(*v);
            }
        });
        Ok((out, total as usize))
    }

    /// Ignores `positions`, as `cpu` does: each part counts its own flags.
    fn compact(&self, flags: &Vec<u32>, positions: &Vec<u32>, n: usize, total: usize) -> Res<Vec<u32>> {
        need("compact", flags, n)?;
        need("compact", positions, n)?;
        let flags = &flags[..n];
        let counts = self.map(n, |r| flags[r].iter().filter(|f| **f != 0).count());
        let set: usize = counts.iter().sum();
        if set != total {
            return Err(format!("compact: {set} flags are set, not {total}"));
        }
        let ranges = self.ranges(n);
        let mut out = vec![0; total];
        self.fill_lengths(&mut out, &counts, |k, piece| {
            let r = ranges[k].clone();
            let indices = r.filter(|i| flags[*i] != 0);
            for (slot, i) in piece.iter_mut().zip(indices) {
                *slot = i as u32;
            }
        });
        Ok(out)
    }

    fn project(
        &self,
        store: &Vec<u32>,
        plan: &Vec<u32>,
        pairs: &Vec<u32>,
        found: usize,
        width: usize,
    ) -> Res<Vec<u32>> {
        need("project", pairs, found)?;
        let mut out = vec![0; (1 + width) * found];
        self.fill_columns(&mut out, found, |start, columns| {
            for k in 0..columns[0].len() {
                let pair = pairs[start + k] as usize;
                let r = request_of(plan, pair);
                let head = Head::read(plan, r);
                let row = head.row_start + (pair - head.pair_start);
                columns[0][k] = r as u32;
                for w in 0..head.width.min(width) {
                    columns[1 + w][k] = store[plan[head.projection + w] as usize + row];
                }
            }
        });
        Ok(out)
    }

    fn gather(
        &self,
        table: &Vec<u32>,
        rows: usize,
        cols: usize,
        index: &Vec<u32>,
        m: usize,
    ) -> Res<Vec<u32>> {
        need("gather", table, rows * cols)?;
        need("gather", index, m)?;
        let index = &index[..m];
        if cols > 0 {
            let outside = self.map(m, |r| index[r].iter().copied().find(|i| *i as usize >= rows));
            if let Some(i) = outside.into_iter().flatten().next() {
                return Err(format!("gather: index {i} in a table of {rows} rows"));
            }
        }
        let mut out = vec![0; cols * m];
        self.fill_columns(&mut out, m, |start, columns| {
            for (j, column) in columns.iter_mut().enumerate() {
                let from = &table[j * rows..(j + 1) * rows];
                for (slot, i) in column.iter_mut().zip(&index[start..]) {
                    *slot = from[*i as usize];
                }
            }
        });
        Ok(out)
    }

    fn sort(&self, table: &Vec<u32>, rows: usize, cols: usize) -> Res<Vec<u32>> {
        need("sort", table, rows * cols)?;
        let sorted = self.order(table, rows, cols);
        let mut out = vec![0; rows];
        self.fill(&mut out, |start, piece| {
            for (k, slot) in piece.iter_mut().enumerate() {
                *slot = sorted.index(start + k);
            }
        });
        Ok(out)
    }

    fn unique(&self, table: &Vec<u32>, rows: usize, cols: usize) -> Res<Vec<u32>> {
        need("unique", table, rows * cols)?;
        let mut out = vec![0; rows];
        self.fill(&mut out, |start, piece| {
            for (k, flag) in piece.iter_mut().enumerate() {
                let i = start + k;
                *flag =
                    u32::from(i == 0 || compare(table, rows, i, table, rows, i - 1, cols) != Ordering::Equal);
            }
        });
        Ok(out)
    }

    /// `b` is sorted once; each row of `a` finds its run of equal rows by binary search,
    /// and the pairs are written in parts of equal length, each finding its first row of
    /// `a` by binary search in the offsets.
    fn join(
        &self,
        a: &Vec<u32>,
        n: usize,
        b: &Vec<u32>,
        m: usize,
        cols: usize,
    ) -> Res<(Vec<u32>, Vec<u32>, usize)> {
        need("join", a, n * cols)?;
        need("join", b, m * cols)?;
        if n == 0 || m == 0 {
            return Ok((Vec::new(), Vec::new(), 0));
        }
        let sorted = self.order(b, m, cols);
        let (mut starts, mut counts) = (vec![0u32; n], vec![0u32; n]);
        self.fill2(&mut starts, &mut counts, |start, s, c| {
            for (k, (s, c)) in s.iter_mut().zip(c).enumerate() {
                let (low, len) = sorted.equal(b, m, a, n, start + k, cols);
                (*s, *c) = (low as u32, len as u32);
            }
        });
        let pairs: u64 = self.map(n, |r| counts[r].iter().map(|c| u64::from(*c)).sum::<u64>()).iter().sum();
        if pairs >= u64::from(NONE) {
            return Err("join: the result does not fit in 32 bits".into());
        }
        let (offsets, total) = self.scan(&counts, n)?;
        let (mut left, mut right) = (vec![0u32; total], vec![0u32; total]);
        self.fill2(&mut left, &mut right, |start, l, r| {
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
        Ok((left, right, total))
    }

    /// Each piece of `a` walks along `b` from where the row before it belongs: the rows of `a`
    /// usually ascend too, and then neighbours are close to each other in `b`.
    fn difference(&self, a: &Vec<u32>, n: usize, b: &Vec<u32>, m: usize, cols: usize) -> Res<Vec<u32>> {
        need("difference", a, n * cols)?;
        need("difference", b, m * cols)?;
        let mut out = vec![0; n];
        self.fill(&mut out, |start, piece| {
            let mut at = 0;
            for (k, flag) in piece.iter_mut().enumerate() {
                let less = |j: usize| compare(b, m, j, a, n, start + k, cols) == Ordering::Less;
                at = if at == 0 || less(at - 1) { gallop(at, m, less) } else { gallop(0, at, less) };
                let there = at < m && compare(b, m, at, a, n, start + k, cols) == Ordering::Equal;
                *flag = u32::from(!there);
            }
        });
        Ok(out)
    }

    /// Every thread writes its own piece of the result, from where the merge crosses its
    /// start. Between two rows of `b` the rows of `a` are copied as they lie, so a small `b`
    /// costs little more than the copy.
    fn merge(&self, a: &Vec<u32>, n: usize, b: &Vec<u32>, m: usize, cols: usize) -> Res<Vec<u32>> {
        need("merge", a, n * cols)?;
        need("merge", b, m * cols)?;
        let before = |i: usize, j: usize| compare(a, n, i, b, m, j, cols) != Ordering::Greater;
        let mut out = vec![0; cols * (n + m)];
        self.fill_columns(&mut out, n + m, |start, columns| {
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
        Ok(out)
    }

    fn filter(&self, table: &Vec<u32>, rows: usize, cols: usize, tests: &[u32]) -> Res<Vec<u32>> {
        need("filter", table, rows * cols)?;
        check_tests(tests, cols)?;
        let mut out = vec![0; rows];
        self.fill(&mut out, |start, piece| {
            for (k, flag) in piece.iter_mut().enumerate() {
                *flag = u32::from(passes(table, rows, tests, start + k));
            }
        });
        Ok(out)
    }

    /// The groups are found in one pass; their aggregates on every core.
    fn reduce(
        &self,
        table: &Vec<u32>,
        rows: usize,
        cols: usize,
        keys: usize,
        op: u32,
        value: usize,
    ) -> Res<(Vec<u32>, usize)> {
        need("reduce", table, rows * cols)?;
        check_reduce(cols, keys, op, value)?;
        let starts = group_starts(table, rows, keys);
        let groups = starts.len();
        let mut results: Vec<Option<u32>> = vec![None; groups];
        self.fill(&mut results, |first, piece| {
            for (k, slot) in piece.iter_mut().enumerate() {
                let g = first + k;
                let (start, end) = (starts[g], starts.get(g + 1).copied().unwrap_or(rows));
                *slot = aggregate(op, end - start, (start..end).map(|i| table[value * rows + i]));
            }
        });
        let mut out = vec![0; (keys + 1) * groups];
        for (g, &start) in starts.iter().enumerate() {
            for j in 0..keys {
                out[j * groups + g] = table[j * rows + start];
            }
            out[keys * groups + g] = results[g].ok_or("reduce: a count or a sum does not fit in 32 bits")?;
        }
        Ok((out, groups))
    }

    fn arith(
        &self,
        table: &Vec<u32>,
        rows: usize,
        cols: usize,
        op: u32,
        operands: &[u32],
    ) -> Res<(Vec<u32>, Vec<u32>)> {
        need("arith", table, rows * cols)?;
        check_arith(cols, op, operands)?;
        let (mut results, mut flags) = (vec![0; rows], vec![0; rows]);
        self.fill2(&mut results, &mut flags, |first, results, flags| {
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
        if flags.contains(&2) {
            return Err("arith: a result does not fit in 32 bits".into());
        }
        Ok((results, flags))
    }

    /// Whole rows of the result in each part, so that no element is written by two threads.
    fn product(&self, a: &Vec<u32>, b: &Vec<u32>, n: usize) -> Res<Vec<u32>> {
        let w = n.div_ceil(32);
        need("product", a, n * w)?;
        need("product", b, n * w)?;
        let mut out = vec![0; n * w];
        if w == 0 {
            return Ok(out);
        }
        let per = self.size(n);
        self.each(out.chunks_mut(per * w).collect(), |k, piece| product_rows(a, b, n, k * per, piece));
        Ok(out)
    }
}
