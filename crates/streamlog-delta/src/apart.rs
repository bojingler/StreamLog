//! A recursion evaluated for each value of the argument that it keeps.
//!
//! In `p(x, z) :- p(x, y), e(y, z)` the recursive rule passes `x` on as it is, so no row of `p` with one
//! `x` depends on a row with another one: the component falls apart into as many evaluations as `x`
//! has values. Each of them needs to know only which `z` it has found, and marks for these fit in a
//! cache. The head rows of the rule are derived one by one and looked up at once: nothing is sorted
//! to find what is new, and nothing merged. The mirror, `p(x, z) :- e(x, y), p(y, z)`, keeps `z`.
//!
//! It is the semi-naive iteration, value by value. A row is found in the round in which the joins
//! find it, and from each row that a round adds the next one derives what the joins derive from it; so the
//! rows, the rounds and the inferences are the same.

use crate::matrix::List;
use std::sync::atomic::{AtomicUsize, Ordering};
use streamlog_core::threads::{at_once, parts_for};

/// Where a row leads: from the place of its other constant to those of the head rows.
pub(crate) struct Steps {
    /// By the rules that derive all of them, each as often as the joins meet it.
    pub all: List,
    /// By the rules that ask that the two constants of the head differ.
    pub differing: List,
}

/// The rows of a value, by their other constants, in the memory of the thread that found them.
#[derive(Clone, Copy)]
enum Kept {
    /// `rows` places, ascending, from `at` on in a block of the lists.
    List { block: u32, at: u32, rows: u32 },
    /// A bit for each constant, from `at` on in a block of the bits, `rows` of them set.
    Bits { block: u32, at: u32, rows: u32 },
}

impl Kept {
    fn rows(self) -> usize {
        match self {
            Kept::List { rows, .. } | Kept::Bits { rows, .. } => rows as usize,
        }
    }
}

/// Elements that stay where they are written: in blocks, each twice as large as the one before it up to some
/// megabytes, which are neither made larger nor copied. New memory is dear where many threads ask for it at
/// once, under Windows most of all.
struct Blocks<T>(Vec<Vec<T>>);

impl<T: Copy> Blocks<T> {
    /// Copies the elements into a block; which one, and from where on.
    fn keep(&mut self, elements: &[T]) -> (u32, u32) {
        let has_room = |block: &Vec<T>| block.capacity() - block.len() >= elements.len();
        if !self.0.last().is_some_and(has_room) {
            let size = (1 << 12) << self.0.len().min(7);
            self.0.push(Vec::with_capacity(elements.len().max(size)));
        }
        let place = self.0.len() as u32 - 1;
        let block = self.0.last_mut().expect("the block with room");
        block.extend_from_slice(elements);
        (place, (block.len() - elements.len()) as u32)
    }
}

/// What a thread has found.
struct Store {
    lists: Blocks<u32>,
    bits: Blocks<u64>,
}

/// The rows of all values.
pub(crate) struct Found {
    /// The parts of the values in their order: the thread that has gone through it, and each value's rows.
    parts: Vec<(usize, Vec<Kept>)>,
    stores: Vec<Store>,
    /// The values of each part but the last one.
    each: usize,
    /// The words of the bits of a value.
    words: usize,
    /// How many rows were found first, then with one step more, and so on.
    pub added: Vec<usize>,
    /// The head rows derived from these.
    pub derived: Vec<u64>,
}

/// What a thread needs for one value after the other.
struct Search<'a> {
    steps: &'a Steps,
    /// A bit for each constant: the value has a row with it.
    marks: Vec<u64>,
    /// The places of the constants marked, in the order in which they were found.
    found: Vec<u32>,
    added: Vec<usize>,
    derived: Vec<u64>,
}

/// Marks `z`, and adds it to those found if it is new.
#[inline]
fn visit(marks: &mut [u64], found: &mut Vec<u32>, z: u32) {
    let (word, bit) = (z as usize / 64, 1 << (z % 64));
    if marks[word] & bit == 0 {
        marks[word] |= bit;
        found.push(z);
    }
}

impl Search<'_> {
    fn new(n: usize, steps: &Steps) -> Search<'_> {
        let marks = vec![0; n.div_ceil(64)];
        Search { steps, marks, found: Vec::new(), added: Vec::new(), derived: Vec::new() }
    }

    /// Finds the rows of `value`, of which `first` are those of the first round; how many rounds find some.
    fn of(&mut self, value: usize, first: &[u32]) -> usize {
        let Search { steps, marks, found, added, derived } = self;
        first.iter().for_each(|z| visit(marks, found, *z));
        let (mut at, mut round) = (0, 0);
        while at < found.len() {
            let end = found.len();
            if added.len() == round {
                added.push(0);
                derived.push(0);
            }
            added[round] += end - at;
            let mut heads = 0;
            for i in at..end {
                let y = found[i] as usize;
                let all = steps.all.slice(y);
                heads += all.len();
                all.iter().for_each(|z| visit(marks, found, *z));
                for z in steps.differing.slice(y).iter().filter(|z| **z as usize != value) {
                    heads += 1;
                    visit(marks, found, *z);
                }
            }
            derived[round] += heads as u64;
            (at, round) = (end, round + 1);
        }
        round
    }

    /// Leaves the rows of the value in `store`, as bits if these are fewer words, and is ready for the next one.
    fn keep(&mut self, store: &mut Store) -> Kept {
        let Search { marks, found, .. } = self;
        let rows = found.len() as u32;
        let kept = if found.len() > 2 * marks.len() {
            let (block, at) = store.bits.keep(marks);
            marks.fill(0);
            Kept::Bits { block, at, rows }
        } else {
            found.sort_unstable();
            let (block, at) = store.lists.keep(found);
            found.iter().for_each(|z| marks[*z as usize / 64] = 0);
            Kept::List { block, at, rows }
        };
        found.clear();
        kept
    }
}

/// What a value takes: the means over several of them.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub(crate) struct Takes {
    pub rows: f64,
    /// The head rows derived from these.
    pub derived: f64,
    /// The rounds that find rows.
    pub rounds: f64,
    /// The most rounds of one of them.
    pub deepest: f64,
}

/// How many values have rows: those with one in the first round.
pub(crate) fn values_with_rows(first: &List) -> usize {
    (0..first.rows()).filter(|value| !first.slice(*value).is_empty()).count()
}

/// About what a value with rows takes: up to `of` of them are gone through, spread evenly.
pub(crate) fn sampled(n: usize, first: &List, steps: &Steps, of: usize) -> Takes {
    let values: Vec<usize> = (0..n).filter(|value| !first.slice(*value).is_empty()).collect();
    let values: Vec<usize> = values.iter().copied().step_by(values.len().div_ceil(of).max(1)).collect();
    let size = values.len().div_ceil(streamlog_memory::processors()).max(1);
    let sums = at_once(values.chunks(size), |values| {
        let mut search = Search::new(n, steps);
        let mut rounds = 0;
        for value in values {
            rounds += search.of(*value, first.slice(*value));
            search.found.clear();
            search.marks.fill(0);
        }
        (search, rounds)
    });
    let mean = |f: &dyn Fn(&Search<'_>, usize) -> u64| {
        sums.iter().map(|(search, rounds)| f(search, *rounds)).sum::<u64>() as f64
            / values.len().max(1) as f64
    };
    Takes {
        rows: mean(&|search, _| search.added.iter().sum::<usize>() as u64),
        derived: mean(&|search, _| search.derived.iter().sum()),
        rounds: mean(&|_, rounds| rounds as u64),
        deepest: sums.iter().map(|(search, _)| search.added.len()).max().unwrap_or(0) as f64,
    }
}

/// The rows of each of the `n` values, from `first`, those of the first round. `Err` as soon as they are
/// more than `most`.
pub(crate) fn for_each_value(n: usize, first: &List, steps: &Steps, most: usize) -> Result<Found, ()> {
    let threads = streamlog_memory::processors().min(values_with_rows(first)).max(1);
    // Few, since one may have far more rows than another; and not too few to take them one by one.
    let each = (n / (64 * threads)).clamp(1, 1024);
    let (next, rows) = (AtomicUsize::new(0), AtomicUsize::new(0));
    let work = |thread| {
        let mut search = Search::new(n, steps);
        let mut store = Store { lists: Blocks(Vec::new()), bits: Blocks(Vec::new()) };
        let mut parts = Vec::new();
        loop {
            let k = next.fetch_add(1, Ordering::Relaxed);
            if k * each >= n || rows.load(Ordering::Relaxed) > most {
                return (parts, store, search.added, search.derived);
            }
            let values = k * each..n.min((k + 1) * each);
            let kept: Vec<Kept> = values
                .map(|value| {
                    search.of(value, first.slice(value));
                    search.keep(&mut store)
                })
                .collect();
            rows.fetch_add(kept.iter().map(|kept| kept.rows()).sum(), Ordering::Relaxed);
            parts.push((k, (thread, kept)));
        }
    };
    let results = at_once(0..threads, work);
    let (mut parts, mut stores) = (Vec::new(), Vec::new());
    let (mut added, mut derived) = (Vec::new(), Vec::new());
    for (of_thread, store, a, d) in results {
        parts.extend(of_thread);
        stores.push(store);
        if added.len() < a.len() {
            added.resize(a.len(), 0);
            derived.resize(a.len(), 0);
        }
        added.iter_mut().zip(a).for_each(|(sum, a)| *sum += a);
        derived.iter_mut().zip(d).for_each(|(sum, d)| *sum += d);
    }
    parts.sort_unstable_by_key(|(k, _)| *k);
    let parts = parts.into_iter().map(|(_, part)| part).collect();
    let found = Found { parts, stores, each, words: n.div_ceil(64), added, derived };
    if rows.into_inner() > most { Err(()) } else { Ok(found) }
}

/// [`at_once`], but on the caller's thread if it is about so few rows that to hand them out would take longer.
fn of_rows<W: Send, R: Send>(
    rows: usize,
    work: impl IntoIterator<Item = W>,
    f: impl Fn(W) -> R + Sync,
) -> Vec<R> {
    if parts_for(rows) == 1 { work.into_iter().map(f).collect() } else { at_once(work, f) }
}

/// Takes the first `n` elements off a slice.
fn split<'a>(rest: &mut &'a mut [u32], n: usize) -> &'a mut [u32] {
    let (taken, left) = std::mem::take(rest).split_at_mut(n);
    *rest = left;
    taken
}

impl Found {
    pub fn rows(&self) -> usize {
        self.parts.iter().flat_map(|(_, part)| part).map(|kept| kept.rows()).sum()
    }

    /// How many values have rows.
    pub fn values(&self) -> usize {
        self.parts.iter().flat_map(|(_, part)| part).filter(|kept| kept.rows() > 0).count()
    }

    /// Calls `f` with the other constants from `from` on and before `to` of the rows that `thread` has kept, ascending.
    /// Both are multiples of 64, or the end.
    #[inline]
    fn others(&self, thread: usize, kept: Kept, (from, to): (usize, usize), mut f: impl FnMut(u32)) {
        match kept {
            Kept::List { block, at, rows } => {
                let list = &self.stores[thread].lists.0[block as usize][at as usize..][..rows as usize];
                let list = &list[list.partition_point(|z| (*z as usize) < from)..];
                list.iter().take_while(|z| (**z as usize) < to).for_each(|z| f(*z));
            }
            Kept::Bits { block, at, .. } => {
                let bits = &self.stores[thread].bits.0[block as usize][at as usize..][..self.words];
                for (word, bits) in bits.iter().enumerate().take(to.div_ceil(64)).skip(from / 64) {
                    let mut left = *bits;
                    while left != 0 {
                        f((64 * word) as u32 + left.trailing_zeros());
                        left &= left - 1;
                    }
                }
            }
        }
    }

    /// Writes the rows as two columns of `constants`, ascending: the values, and what belongs to them.
    pub fn write(self, constants: &[u32], mut values: &mut [u32], mut others: &mut [u32]) {
        let (all, rows) = ((0, constants.len()), values.len());
        // They are far more than there are threads, so some of them that follow each other go together.
        let size = self.parts.len().div_ceil(4 * streamlog_memory::processors()).max(1);
        let parts: Vec<_> = self
            .parts
            .chunks(size)
            .enumerate()
            .map(|(k, parts)| {
                let rows = parts.iter().flat_map(|(_, part)| part).map(|kept| kept.rows()).sum();
                (k * size * self.each, parts, split(&mut values, rows), split(&mut others, rows))
            })
            .collect();
        of_rows(rows, parts, |(first, parts, mut values, mut others)| {
            let kept = parts.iter().flat_map(|(thread, part)| part.iter().map(move |kept| (*thread, *kept)));
            for (i, (thread, kept)) in kept.enumerate() {
                split(&mut values, kept.rows()).fill(constants[first + i]);
                let mut places = split(&mut others, kept.rows()).iter_mut();
                self.others(thread, kept, all, |z| {
                    *places.next().expect("a place for each row") = constants[z as usize];
                });
            }
        });
        self.release(rows);
    }

    /// The same with the columns exchanged, ascending by what belongs to the values.
    pub fn write_exchanged(self, constants: &[u32], mut others: &mut [u32], mut values: &mut [u32]) {
        // Each thread takes the rows whose first constant is in its part of them, whole words of bits.
        let (n, rows) = (constants.len(), values.len());
        let threads = if parts_for(rows) == 1 { 1 } else { streamlog_memory::processors() };
        let size = n.div_ceil(threads).next_multiple_of(64).max(64);
        let ranges = (0..n).step_by(size).map(|from| (from, (from + size).min(n)));
        let all = || {
            let parts = self.parts.iter().enumerate();
            parts.flat_map(|(k, (thread, part))| {
                part.iter().enumerate().map(move |(i, kept)| (k * self.each + i, *thread, *kept))
            })
        };
        let counted = at_once(ranges, |(from, to)| {
            let mut counts = vec![0usize; to - from];
            for (_, thread, kept) in all() {
                self.others(thread, kept, (from, to), |x| counts[x as usize - from] += 1);
            }
            (from, counts)
        });
        let parts: Vec<_> = counted
            .into_iter()
            .map(|(from, counts)| {
                let rows = counts.iter().sum();
                (from, counts, split(&mut others, rows), split(&mut values, rows))
            })
            .collect();
        at_once(parts, |(from, mut counts, others, values)| {
            let to = from + counts.len();
            // From how many rows a constant has to where the next one of them goes.
            let (mut rest, mut at) = (others, 0);
            for (i, count) in counts.iter_mut().enumerate() {
                split(&mut rest, *count).fill(constants[from + i]);
                at += std::mem::replace(count, at);
            }
            for (value, thread, kept) in all() {
                self.others(thread, kept, (from, to), |x| {
                    let next = &mut counts[x as usize - from];
                    values[*next] = constants[value];
                    *next += 1;
                });
            }
        });
        self.release(rows);
    }

    /// Gives the memory back, on all threads if there are many rows: one would take longer for it than all of them
    /// took to write these.
    fn release(self, rows: usize) {
        of_rows(rows, self.stores, drop);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::conformance::Rng;

    /// The rows by the definition: rounds over all of them at once.
    #[allow(clippy::type_complexity)]
    fn plainly(
        n: usize,
        first: &[(usize, usize)],
        all: &[(usize, usize)],
        differing: &[(usize, usize)],
    ) -> (Vec<(usize, usize)>, Vec<usize>, Vec<u64>) {
        let mut held = vec![false; n * n];
        first.iter().for_each(|(x, z)| held[x * n + z] = true);
        let (mut last, mut added, mut derived) = (first.to_vec(), Vec::new(), Vec::new());
        while !last.is_empty() {
            added.push(last.len());
            let (mut next, mut heads) = (Vec::new(), 0);
            for (x, y) in &last {
                let free = all.iter().map(|edge| (edge, false));
                for ((from, z), differ) in free.chain(differing.iter().map(|edge| (edge, true))) {
                    if from == y && !(differ && x == z) {
                        heads += 1;
                        if !std::mem::replace(&mut held[x * n + z], true) {
                            next.push((*x, *z));
                        }
                    }
                }
            }
            derived.push(heads);
            last = next;
        }
        ((0..n * n).filter(|i| held[*i]).map(|i| (i / n, i % n)).collect(), added, derived)
    }

    fn random(rng: &mut Rng, n: usize, percent: usize) -> Vec<(usize, usize)> {
        (0..n * n).filter(|_| rng.chance(percent)).map(|i| (i / n, i % n)).collect()
    }

    #[test]
    fn each_value_has_the_rows_the_rounds_and_the_derivations_of_the_definition() {
        let rng = &mut Rng::new(11);
        for n in [1, 2, 63, 64, 65, 130] {
            for percent in [0, 1, 3, 20] {
                for with in 0..4 {
                    let first = random(rng, n, percent);
                    // A pair may come several times: the joins meet it as often.
                    let mut all = if with & 1 == 0 { random(rng, n, percent) } else { Vec::new() };
                    all.extend(all.clone().iter().filter(|_| rng.chance(20)));
                    let differing = if with & 2 == 0 { random(rng, n, percent) } else { Vec::new() };
                    let list = |pairs: &[(usize, usize)]| List::of(n, pairs.iter().copied());
                    let steps = Steps { all: list(&all), differing: list(&differing) };
                    let (rows, added, derived) = plainly(n, &first, &all, &differing);
                    let what = format!("n = {n}, {percent} %, {with}");
                    let found = || for_each_value(n, &list(&first), &steps, n * n).expect("few rows");
                    assert_eq!((&found().added, &found().derived), (&added, &derived), "{what}");
                    assert_eq!(found().rows(), rows.len(), "{what}");
                    let having = (0..n).filter(|x| rows.iter().any(|(y, _)| x == y)).count();
                    assert_eq!(found().values(), having, "{what}");
                    let constants: Vec<u32> = (0..n as u32).map(|i| 7 + 2 * i).collect();
                    let named = |(x, z): (usize, usize)| (constants[x], constants[z]);
                    let (mut a, mut b) = (vec![0; rows.len()], vec![0; rows.len()]);
                    found().write(&constants, &mut a, &mut b);
                    assert!(
                        a.iter().copied().zip(b.iter().copied()).eq(rows.iter().copied().map(named)),
                        "{what}"
                    );
                    let mut turned: Vec<(usize, usize)> = rows.iter().map(|(x, z)| (*z, *x)).collect();
                    turned.sort_unstable();
                    found().write_exchanged(&constants, &mut a, &mut b);
                    assert!(a.into_iter().zip(b).eq(turned.into_iter().map(named)), "{what}, exchanged");
                    if !rows.is_empty() {
                        assert!(for_each_value(n, &list(&first), &steps, rows.len()).is_ok(), "{what}");
                        assert!(for_each_value(n, &list(&first), &steps, rows.len() - 1).is_err(), "{what}");
                    }
                }
            }
        }
    }
}
