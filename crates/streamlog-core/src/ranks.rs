//! The constants of many cells, numbered in the canonical order: what sorting a table of
//! millions of rows and coding it for the bulk engine have in common.
//!
//! Comparing two rows by [`canon_cmp`] reads both rows, their terms and their strings, each
//! from another place in memory, twenty times for each row of a million. So the constants are
//! compared here instead, and each of them once: a table of hashes finds the distinct ones,
//! these are sorted, and every cell gets the place of its constant. Rows are then compared as
//! numbers.
//!
//! The order is [`canon_cmp`], whatever way it is found. Numbers that fit in a word are sorted
//! as words, strings by seven bytes at a time ([`sort_strings`]), and everything else by
//! `canon_cmp` itself; the tests hold the whole against it.
//!
//! On several threads, each takes a part of the cells and finds the distinct constants there.
//! They are dealt out by some constants that cut the order into ranges, so that equal ones of
//! different parts meet in one range; each range is sorted on a thread of its own, and the
//! ranges one after the other are the order. The result is the same for every number of
//! threads.

use crate::term::{Term, canon_cmp};
use std::cmp::Ordering;
use std::hash::{BuildHasher, Hash, Hasher};
use std::ops::Range;

/// Cells whose constants are to be numbered.
#[derive(Clone, Copy)]
pub enum Cells<'a> {
    /// The cells of one column of these rows, which all have it.
    Column(&'a [Vec<Term>], usize),
    /// The terms themselves.
    Terms(&'a [Term]),
    /// Terms that stand anywhere.
    Refs(&'a [&'a Term]),
}

impl<'a> Cells<'a> {
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn len(&self) -> usize {
        match self {
            Cells::Column(rows, _) => rows.len(),
            Cells::Terms(terms) => terms.len(),
            Cells::Refs(terms) => terms.len(),
        }
    }

    fn each(&self, range: Range<usize>, mut f: impl FnMut(&'a Term)) {
        match *self {
            Cells::Column(rows, j) => rows[range].iter().for_each(|row| f(&row[j])),
            Cells::Terms(terms) => terms[range].iter().for_each(f),
            Cells::Refs(terms) => terms[range].iter().for_each(|t| f(t)),
        }
    }
}

/// The constants of some cells, numbered.
#[derive(Debug)]
pub struct Ranks<'a> {
    /// The distinct constants, ascending in the canonical order.
    pub distinct: Vec<&'a Term>,
    /// For each cell, one [`Cells`] after the other, the place of its constant in `distinct`.
    pub codes: Vec<u32>,
}

/// The fewest cells a thread is started for: below that, starting it takes longer.
const PART: usize = 1 << 15;

/// The most threads one step is given. The work is reading memory, and more of them wait for
/// it rather than for a core.
const THREADS: usize = 32;

/// The threads that are worth starting for so many items, of which each should have `least`.
fn threads(items: usize, least: usize) -> usize {
    if items < 2 * least {
        return 1;
    }
    let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
    (items / least).min(cores).min(THREADS)
}

/// What `f` makes of each piece of work, in their order, each on a thread of its own: the
/// first on this one.
fn at_once<W: Send, R: Send>(work: impl IntoIterator<Item = W>, f: impl Fn(W) -> R + Sync) -> Vec<R> {
    let mut work = work.into_iter();
    let Some(first) = work.next() else { return Vec::new() };
    std::thread::scope(|s| {
        let f = &f;
        let others: Vec<_> = work.map(|w| s.spawn(move || f(w))).collect();
        let mut results = vec![f(first)];
        for other in others {
            results.push(other.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)));
        }
        results
    })
}

/// What `f` makes of parts of the items, in their order, on several threads if there are many
/// items. `f` gets the place of the first item of its part.
pub fn in_parts<T: Sync, R: Send>(items: &[T], f: impl Fn(usize, &[T]) -> R + Sync) -> Vec<R> {
    let size = items.len().div_ceil(threads(items.len(), PART)).max(1);
    at_once(items.chunks(size).enumerate(), |(k, part)| f(k * size, part))
}

/// As [`in_parts`], for items to be written: each thread gets a piece of them.
pub fn fill_parts<T: Send, R: Send>(items: &mut [T], f: impl Fn(usize, &mut [T]) -> R + Sync) -> Vec<R> {
    let size = items.len().div_ceil(threads(items.len(), PART)).max(1);
    at_once(items.chunks_mut(size).enumerate(), |(k, piece)| f(k * size, piece))
}

/// The constants of the cells, numbered in the canonical order. `None` if there are more
/// constants than numbers of 32 bits, the largest of them left free.
pub fn ranks<'a>(cells: &[Cells<'a>]) -> Option<Ranks<'a>> {
    let len = cells.iter().map(Cells::len).sum();
    ranks_in(cells, threads(len, PART))
}

fn ranks_in<'a>(cells: &[Cells<'a>], parts: usize) -> Option<Ranks<'a>> {
    let len: usize = cells.iter().map(Cells::len).sum();
    let size = len.div_ceil(parts.max(1)).max(1);
    let mut codes = vec![0u32; len];
    let seed = std::hash::RandomState::new().hash_one(0u8);

    // The distinct constants of each part; the codes are their numbers in the part for now.
    let found: Vec<Option<Vec<&'a Term>>> = at_once(codes.chunks_mut(size).enumerate(), |(k, codes)| {
        let mut seen = Seen::new(seed);
        let mut out = codes.iter_mut();
        let (mut at, range) = (0, k * size..k * size + size);
        for column in cells {
            let here =
                range.start.clamp(at, at + column.len()) - at..range.end.clamp(at, at + column.len()) - at;
            column.each(here, |t| {
                if let Some(code) = out.next() {
                    *code = seen.number(t);
                }
            });
            at += column.len();
        }
        (seen.terms.len() < u32::MAX as usize).then_some(seen.terms)
    });
    let found: Vec<Vec<&'a Term>> = found.into_iter().collect::<Option<_>>()?;

    // The numbers of each part's constants dealt out by range, in every range those that the
    // cuts put there.
    let cuts = cuts(&found);
    let dealt: Vec<Vec<Vec<u32>>> = at_once(&found, |terms| {
        let mut ranges = vec![Vec::with_capacity(terms.len() / (cuts.len() + 1)); cuts.len() + 1];
        for (i, t) in terms.iter().enumerate() {
            ranges[cuts.partition_point(|cut| order(cut, t) != Ordering::Greater)].push(i as u32);
        }
        ranges
    });

    // Each range sorted: its distinct constants, and the place among them of each constant that
    // was dealt to it, one part after the other.
    let sorted: Vec<(Vec<&'a Term>, Vec<u32>)> = at_once(0..=cuts.len(), |r| {
        let of_part = |(terms, ranges): (&Vec<&'a Term>, &Vec<Vec<u32>>)| -> Vec<&'a Term> {
            ranges[r].iter().map(|i| terms[*i as usize]).collect()
        };
        let there: Vec<&'a Term> = found.iter().zip(&dealt).flat_map(of_part).collect();
        distinct(&there)
    });
    let mut starts = Vec::with_capacity(sorted.len());
    let mut total = 0usize;
    for (terms, _) in &sorted {
        starts.push(total);
        total += terms.len();
    }
    if total >= u32::MAX as usize {
        return None;
    }

    // The number of each part's constants in the whole order, and with it the codes.
    at_once(codes.chunks_mut(size).enumerate(), |(k, codes)| {
        let mut rank = vec![0u32; found[k].len()];
        for (r, (_, places)) in sorted.iter().enumerate() {
            let before: usize = dealt[..k].iter().map(|ranges| ranges[r].len()).sum();
            for (i, place) in dealt[k][r].iter().zip(&places[before..]) {
                rank[*i as usize] = starts[r] as u32 + place;
            }
        }
        codes.iter_mut().for_each(|code| *code = rank[*code as usize]);
    });
    Some(Ranks { distinct: sorted.into_iter().flat_map(|(terms, _)| terms).collect(), codes })
}

/// The rows of a table as a set: ascending in the canonical order of their cells, one after
/// the other, and each row once.
pub(crate) fn ascending(mut rows: Vec<Vec<Term>>) -> Vec<Vec<Term>> {
    /// So few rows are compared as they are.
    const FEW: usize = 1 << 10;
    // A file is often written in order already.
    if rows.windows(2).all(|two| row_cmp(&two[0], &two[1]) == Ordering::Less) {
        return rows;
    }
    let cols = rows.first().map_or(0, Vec::len);
    // Rows of constants of one length. (What the annotated view of a program holds beside
    // constants, terms with their types, may be equal in the order and different.)
    let constant = |t: &Term| match t {
        Term::Int(_) | Term::Rat(_) | Term::Str(_) => true,
        Term::Ctor(_, args) => args.is_empty(),
        _ => false,
    };
    let constants = |rows: &[Vec<Term>]| rows.iter().all(|row| row.len() == cols && row.iter().all(constant));
    let numbered =
        if rows.len() > FEW && cols > 0 && in_parts(&rows, |_, rows| constants(rows)).iter().all(|c| *c) {
            let columns: Vec<Cells> = (0..cols).map(|j| Cells::Column(&rows, j)).collect();
            ranks(&columns).and_then(|ranks| order_of(&ranks, rows.len()))
        } else {
            None
        };
    match numbered {
        Some(order) => order.into_iter().map(|i| std::mem::take(&mut rows[i as usize])).collect(),
        None => {
            rows.sort_by(|a, b| row_cmp(a, b));
            rows.dedup();
            rows
        }
    }
}

/// The numbers of the rows in the order of their codes, of equal rows only one; the codes are
/// those of the columns, one after the other. `None` if a row has no number of 32 bits.
fn order_of(ranks: &Ranks<'_>, rows: usize) -> Option<Vec<u32>> {
    u32::try_from(rows).ok()?;
    let columns: Vec<&[u32]> = ranks.codes.chunks_exact(rows).collect();
    // As many bits as the largest code has: several codes make one word.
    let bits = usize::BITS - ranks.distinct.len().leading_zeros();
    let word = |columns: &[&[u32]], i: usize| {
        columns.iter().fold(0u64, |word, column| word << bits | u64::from(column[i]))
    };
    let at_a_time = (u64::BITS / bits) as usize;
    let (first, others) = columns.split_at(columns.len().min(at_a_time));
    let mut order: Vec<(u64, u32)> = (0..rows).map(|i| (word(first, i), i as u32)).collect();
    order.sort_unstable();
    // Rows that agree so far are sorted by the next columns.
    let rest = |i: u32| others.iter().map(move |column| column[i as usize]);
    if !others.is_empty() {
        for run in order.chunk_by_mut(|(a, _), (b, _)| a == b).filter(|run| run.len() > 1) {
            run.sort_unstable_by(|(_, i), (_, j)| rest(*i).cmp(rest(*j)));
        }
    }
    order.dedup_by(|(a, i), (b, j)| a == b && rest(*i).eq(rest(*j)));
    Some(order.into_iter().map(|(_, i)| i).collect())
}

/// The canonical order of rows, that of the tuples of their cells.
fn row_cmp(a: &[Term], b: &[Term]) -> Ordering {
    let cells = a.iter().zip(b).map(|(x, y)| order(x, y));
    cells.into_iter().find(|o| o.is_ne()).unwrap_or(a.len().cmp(&b.len()))
}

/// Constants that cut the order into as many ranges as there are parts, of about as many
/// constants each: by a sample, sorted.
fn cuts<'a>(found: &[Vec<&'a Term>]) -> Vec<&'a Term> {
    /// The constants looked at for each cut. So many that the largest range has seldom half as
    /// many again as the average.
    const SAMPLE: usize = 64;
    let parts = found.len();
    let total: usize = found.iter().map(Vec::len).sum();
    if parts < 2 || total == 0 {
        return Vec::new();
    }
    let step = (total / (SAMPLE * parts)).max(1);
    let sample: Vec<&Term> = found.iter().flat_map(|terms| terms.iter().step_by(step).copied()).collect();
    let (sample, _) = distinct(&sample);
    (1..parts).map(|k| k * sample.len() / parts).filter(|i| *i > 0).map(|i| sample[i]).collect()
}

/// The canonical order of two constants, the frequent cases first.
fn order(a: &Term, b: &Term) -> Ordering {
    match (a, b) {
        (Term::Int(x), Term::Int(y)) => x.cmp(y),
        (Term::Str(x), Term::Str(y)) => x.as_bytes().cmp(y.as_bytes()),
        _ => canon_cmp(a, b),
    }
}

/// The terms sorted, each once, and for each term given its place among them.
fn distinct<'a>(terms: &[&'a Term]) -> (Vec<&'a Term>, Vec<u32>) {
    let mut found: Vec<&'a Term> = Vec::with_capacity(terms.len());
    let mut places = vec![0; terms.len()];
    for i in sorted(terms) {
        let t = terms[i as usize];
        if found.last().is_none_or(|last| !same(last, t)) {
            found.push(t);
        }
        places[i as usize] = found.len() as u32 - 1;
    }
    (found, places)
}

/// The numbers of the terms in the canonical order of the terms.
fn sorted(terms: &[&Term]) -> Vec<u32> {
    let mut words: Vec<(i64, u32)> = Vec::new();
    let mut strings: Vec<(u64, u32)> = Vec::new();
    let mut others: Vec<u32> = Vec::new();
    for (i, t) in terms.iter().enumerate() {
        let i = i as u32;
        match t {
            Term::Int(n) => match n.small() {
                Some(n) => words.push((n, i)),
                None => others.push(i),
            },
            Term::Str(_) => strings.push((0, i)),
            _ => others.push(i),
        }
    }
    words.sort_unstable();
    let text = |i: u32| match terms[i as usize] {
        Term::Str(s) => s.as_bytes(),
        _ => &[],
    };
    sort_strings(&mut strings, &text);
    others.sort_by(|i, j| canon_cmp(terms[*i as usize], terms[*j as usize]));

    // Numbers come first in the order, then strings, then the rest. Among the others are the
    // numbers that fit in no word and the fractions.
    let numbers = others.partition_point(|i| matches!(terms[*i as usize], Term::Int(_) | Term::Rat(_)));
    let mut numbers = others.drain(..numbers).peekable();
    let mut out = Vec::with_capacity(terms.len());
    for (_, i) in words {
        while let Some(j) =
            numbers.next_if(|j| canon_cmp(terms[*j as usize], terms[i as usize]) == Ordering::Less)
        {
            out.push(j);
        }
        out.push(i);
    }
    out.extend(numbers);
    out.extend(strings.into_iter().map(|(_, i)| i));
    out.extend(others);
    out
}

/// Sorts strings, given by their numbers, in the order of their bytes, which is that of their
/// scalar values. The first number of each pair is room for a key.
///
/// The key of a string holds its next seven bytes and how many it has left: the sort compares
/// keys, which stand next to each other, and reads no string. Strings of one key are sorted
/// again by the seven bytes after these. So what all names of a vocabulary begin with is read
/// once from each string and not compared again and again.
fn sort_strings<'a>(strings: &mut [(u64, u32)], text: &impl Fn(u32) -> &'a [u8]) {
    /// So few strings are compared as they are.
    const FEW: usize = 12;
    // The ranges whose strings agree in the bytes before a place, and that place. A string may
    // be long, so this does not recurse.
    let mut todo = vec![(0..strings.len(), 0)];
    while let Some((range, at)) = todo.pop() {
        let start = range.start;
        let strings = &mut strings[range];
        if strings.len() <= FEW {
            // They have `at` bytes at least: only those that go on are looked at again.
            strings.sort_unstable_by(|(_, a), (_, b)| text(*a)[at..].cmp(&text(*b)[at..]));
            continue;
        }
        for (key, i) in strings.iter_mut() {
            *key = key_at(text(*i), at);
        }
        strings.sort_unstable();
        let mut from = 0;
        while from < strings.len() {
            let key = strings[from].0;
            let run = strings[from..].iter().take_while(|(k, _)| *k == key).count();
            if run > 1 && key & 0xFF == GOES_ON {
                // If all of them agree here, they may in much more: found in one pass.
                let more = if run < strings.len() { 7 } else { agreeing(strings, text, at) };
                todo.push((start + from..start + from + run, at + more));
            }
            from += run;
        }
    }
}

/// How many bytes from `at` on all the strings have in common.
fn agreeing<'a>(strings: &[(u64, u32)], text: &impl Fn(u32) -> &'a [u8], at: usize) -> usize {
    let Some((_, first)) = strings.first() else { return 0 };
    let mut common = &text(*first)[at..];
    for (_, i) in strings {
        let other = &text(*i)[at..];
        if !other.starts_with(common) {
            let same = common.iter().zip(other).take_while(|(a, b)| a == b).count();
            common = &common[..same];
        }
    }
    common.len()
}

/// The last byte of the key of a string that has more than seven bytes left.
const GOES_ON: u64 = 8;

/// Seven bytes of the string from `at` on, zeros where it has ended, and then the number of
/// bytes it has there, or [`GOES_ON`]. A string that has ended comes before the one that goes
/// on with a zero.
fn key_at(text: &[u8], at: usize) -> u64 {
    let rest = &text[at..];
    match rest.first_chunk::<8>() {
        Some(bytes) => u64::from_be_bytes(*bytes) & !0xFF | GOES_ON,
        None => {
            let mut bytes = [0; 8];
            bytes[..rest.len()].copy_from_slice(rest);
            bytes[7] = rest.len() as u8;
            u64::from_be_bytes(bytes)
        }
    }
}

/// Whether two constants are the same.
fn same(a: &Term, b: &Term) -> bool {
    match (a, b) {
        (Term::Int(x), Term::Int(y)) => x == y,
        (Term::Str(x), Term::Str(y)) => std::sync::Arc::ptr_eq(x, y) || x == y,
        _ => canon_cmp(a, b) == Ordering::Equal,
    }
}

/// The distinct terms met so far, numbered as they came: a table with open addressing.
struct Seen<'a> {
    seed: u64,
    /// For each place the hash of a term and its number plus one, or zeros. The number of
    /// places is a power of two, and the term stands at the first free one from its hash on.
    places: Vec<(u32, u32)>,
    terms: Vec<&'a Term>,
    /// The last term and its number: in a column of sorted rows, equal ones follow each other.
    last: Option<(&'a Term, u32)>,
}

impl<'a> Seen<'a> {
    fn new(seed: u64) -> Seen<'a> {
        Seen { seed, places: vec![(0, 0); 1 << 10], terms: Vec::new(), last: None }
    }

    /// The number of the term, a new one if it was not met before.
    fn number(&mut self, t: &'a Term) -> u32 {
        if let Some((last, number)) = self.last
            && same(last, t)
        {
            return number;
        }
        let hash = hash(self.seed, t);
        let mask = self.places.len() - 1;
        let mut at = hash as usize & mask;
        let number = loop {
            match self.places[at] {
                (_, 0) => {
                    self.terms.push(t);
                    let number = self.terms.len() as u32;
                    self.places[at] = (hash, number);
                    if self.terms.len() * 2 > self.places.len() {
                        self.grow();
                    }
                    break number - 1;
                }
                (h, number) if h == hash && same(self.terms[number as usize - 1], t) => break number - 1,
                _ => at = (at + 1) & mask,
            }
        };
        self.last = Some((t, number));
        number
    }

    fn grow(&mut self) {
        let size = 4 * self.places.len();
        let old = std::mem::replace(&mut self.places, vec![(0, 0); size]);
        for (hash, number) in old.into_iter().filter(|(_, number)| *number > 0) {
            let mut at = hash as usize & (size - 1);
            while self.places[at].1 > 0 {
                at = (at + 1) & (size - 1);
            }
            self.places[at] = (hash, number);
        }
    }
}

/// The hash of a constant, equal for equal ones. The seed is another one in every call of
/// [`ranks`], so nobody can write a file whose constants all fall on one place.
fn hash(seed: u64, t: &Term) -> u32 {
    let mut state = Mix(seed);
    match t {
        Term::Int(n) if n.small().is_some() => state.write_i64(n.small().unwrap_or(0)),
        Term::Str(s) => state.write(s.as_bytes()),
        other => other.hash(&mut state),
    }
    (state.finish() >> 32) as u32
}

/// A hash that multiplies and folds, sixteen bytes at a time.
struct Mix(u64);

impl Mix {
    fn fold(&mut self, a: u64, b: u64) {
        let product = u128::from(self.0 ^ a ^ 0x9E37_79B9_7F4A_7C15) * u128::from(b ^ 0xD6E8_FEB8_6659_FD93);
        self.0 = (product as u64 ^ (product >> 64) as u64).rotate_left(23) ^ a.wrapping_add(b);
    }
}

impl Hasher for Mix {
    fn write(&mut self, bytes: &[u8]) {
        let word = |b: &[u8]| match b.first_chunk::<8>() {
            Some(bytes) => u64::from_le_bytes(*bytes),
            None => b.iter().rev().fold(0, |w, b| w << 8 | u64::from(*b)),
        };
        let mut chunks = bytes.chunks_exact(16);
        for chunk in &mut chunks {
            let (a, b) = chunk.split_at(8);
            self.fold(word(a), word(b));
        }
        let rest = chunks.remainder();
        let (a, b) = rest.split_at(rest.len().min(8));
        self.fold(word(a), word(b) ^ (bytes.len() as u64) << 56);
    }

    fn write_i64(&mut self, n: i64) {
        self.fold(n as u64, 0);
    }

    fn finish(&self) -> u64 {
        let mut last = Mix(self.0);
        last.fold(0, 0);
        last.0
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Ctor, Integer, Name, Number, Pole, Symbol, Ty};

    /// Numbers that look random, the same in every run.
    struct Draw(u64);

    impl Draw {
        fn below(&mut self, n: usize) -> usize {
            self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = self.0;
            z = (z ^ z >> 30).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ z >> 27).wrapping_mul(0x94D0_49BB_1331_11EB);
            ((z ^ z >> 31) % n as u64) as usize
        }

        fn pick<T: Clone>(&mut self, from: &[T]) -> T {
            from[self.below(from.len())].clone()
        }

        fn number(&mut self) -> Integer {
            let near = self.pick(&[0, 0, i64::MIN, i64::MAX, 1 << 32, -(1 << 31)]);
            let n = Integer::from(near).add(&Integer::from(self.below(9) as i64 - 4));
            if self.below(6) == 0 { n.mul(&Integer::from(i64::MAX)) } else { n }
        }

        /// Strings that share beginnings of every length, are beginnings of each other, end in
        /// zeros, and have scalar values of one to four bytes.
        fn string(&mut self) -> String {
            let start = "http://example.org/a/long/beginning#".repeat(2);
            let cut = self.pick(&[0, 0, 1, 6, 7, 8, 13, 14, 15, 21, 36, 72]);
            let mut s = start[..cut].to_string();
            for _ in 0..self.below(10) {
                s.push(self.pick(&['a', 'b', '\0', '\0', 'é', '\u{7f}', '\u{FFFD}', '😀']));
            }
            s
        }

        fn constant(&mut self) -> Term {
            match self.below(5) {
                0 => Term::Int(self.number()),
                1 => {
                    let (n, d) = (self.number(), self.pick(&[2, 3, 5, i64::MAX]));
                    Term::number(Number::Int(n).div(&Number::Int(Integer::from(d))).expect("no zero"))
                }
                2 | 3 => Term::Str(self.string().as_str().into()),
                _ => {
                    let i = self.below(4);
                    Term::constant(["zeta", "mu", "alpha", "beta"][i], i as u32)
                }
            }
        }

        /// A term of any kind that a table, a set or a message may hold.
        fn term(&mut self, depth: usize) -> Term {
            if depth == 0 || self.below(3) > 0 {
                return self.constant();
            }
            let n = self.below(3);
            let mut below = || (0..n).map(|_| self.term(depth - 1)).collect::<Vec<Term>>();
            let terms = below();
            match self.below(5) {
                0 => Term::set(terms),
                1 => Term::Tup(terms.into()),
                2 => Term::Name(Name::Ext(Symbol::new(self.pick(&["a", "b"])))),
                3 => Term::End(Name::Ext(Symbol::new("c")), self.pick(&[Pole::Send, Pole::Recv])),
                _ => {
                    let idx = self.below(2) as u32;
                    Term::Ctor(Ctor { name: Symbol::new(["node", "edge"][idx as usize]), idx }, terms.into())
                }
            }
        }
    }

    /// The definition: the terms sorted by `canon_cmp`, each once, and where each term stands.
    fn by_definition(terms: &[Term]) -> (Vec<Term>, Vec<u32>) {
        let mut distinct = terms.to_vec();
        distinct.sort_by(canon_cmp);
        distinct.dedup();
        let place = |t: &Term| distinct.iter().position(|d| d == t).expect("it is there") as u32;
        let codes = terms.iter().map(place).collect();
        (distinct, codes)
    }

    #[test]
    fn the_numbers_of_terms_of_every_kind_are_their_canonical_order() {
        let mut draw = Draw(1);
        let mut kinds = [0; 9];
        for case in 0..400 {
            let kind = case % 5;
            let one_of = |draw: &mut Draw| match kind {
                0 => Term::Int(draw.number()),
                1 => Term::Str(draw.string().as_str().into()),
                2 => draw.constant(),
                _ => draw.term(3),
            };
            let most = draw.pick(&[3, 40, 400]);
            let terms: Vec<Term> = (0..draw.below(most)).map(|_| one_of(&mut draw)).collect();
            terms.iter().for_each(|t| kinds[usize::from(crate::term::rank(t))] += 1);
            let (distinct, codes) = by_definition(&terms);
            // The same cells as a column of rows, as terms and as references, cut anywhere.
            let (a, b) = terms.split_at(draw.below(terms.len() + 1));
            let (b, c) = b.split_at(draw.below(b.len() + 1));
            let rows: Vec<Vec<Term>> = a.iter().map(|t| vec![Term::int(7), t.clone()]).collect();
            let refs: Vec<&Term> = c.iter().collect();
            let cells = [Cells::Column(&rows, 1), Cells::Terms(b), Cells::Refs(&refs)];
            for parts in [1, 2, 3, 7, 16] {
                let ranks = ranks_in(&cells, parts).expect("few constants");
                assert_eq!(ranks.codes, codes, "case {case} in {parts} parts");
                assert!(ranks.distinct.iter().copied().eq(&distinct), "case {case} in {parts} parts");
            }
        }
        // Every kind came up: numbers, strings, constructors, sets, tuples, names and ends.
        assert!([0, 1, 2, 3, 4, 5, 8].iter().all(|k| kinds[*k] > 100), "{kinds:?}");
    }

    #[test]
    fn strings_are_sorted_by_their_bytes_however_long_they_agree() {
        let mut draw = Draw(2);
        for case in 0..60 {
            let start = "x".repeat(draw.below(200));
            let mut texts: Vec<String> =
                (0..1 + draw.below(300)).map(|_| format!("{start}{}", draw.string())).collect();
            let mut numbered: Vec<(u64, u32)> = (0..texts.len() as u32).map(|i| (0, i)).collect();
            sort_strings(&mut numbered, &|i| texts[i as usize].as_bytes());
            let sorted: Vec<String> = numbered.iter().map(|(_, i)| texts[*i as usize].clone()).collect();
            texts.sort();
            assert_eq!(sorted, texts, "case {case}");
        }
    }

    #[test]
    fn rows_ascend_and_each_is_there_once() {
        let mut draw = Draw(3);
        for case in 0..60 {
            let cols = draw.below(6);
            // Few constants, so that rows agree in their first columns and are there twice.
            let few: Vec<Term> = (0..1 + draw.below(30)).map(|_| draw.constant()).collect();
            let many = draw.pick(&[5, 3000]);
            let row = |draw: &mut Draw| (0..cols).map(|_| draw.pick(&few)).collect::<Vec<Term>>();
            let mut rows: Vec<Vec<Term>> = (0..draw.below(many)).map(|_| row(&mut draw)).collect();
            // Not constants of one length only: compared as they are. Terms with their types are
            // all equal in the order.
            for _ in 0..if case % 4 == 0 { 3 } else { 0 } {
                let cell = if case % 8 == 0 { draw.term(2) } else { Term::asc(draw.constant(), Ty::Rat) };
                rows.insert(draw.below(rows.len() + 1), vec![cell; cols.max(1)]);
            }
            let tuple = |row: &Vec<Term>| Term::Tup(row.clone().into());
            let mut expected = rows.clone();
            expected.sort_by(|a, b| canon_cmp(&tuple(a), &tuple(b)));
            expected.dedup();
            assert_eq!(ascending(rows), expected, "case {case}");
            assert_eq!(ascending(expected.clone()), expected, "case {case}, sorted already");
        }
    }

    #[test]
    fn many_distinct_codes_leave_no_room_for_two_in_a_word() {
        // 70,000 constants need 17 bits, so three of four columns fit in a word.
        let mut draw = Draw(4);
        let mut rows: Vec<Vec<Term>> =
            (0..70_000).map(|i| [i % 2, 5, 5, 69_999 - i].map(|n: i64| Term::int(n - 9)).to_vec()).collect();
        for _ in 0..5_000 {
            let again = rows[draw.below(rows.len())].clone();
            rows.push(again);
        }
        let mut expected = rows.clone();
        expected.sort();
        expected.dedup();
        assert_eq!(ascending(rows), expected);
    }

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
