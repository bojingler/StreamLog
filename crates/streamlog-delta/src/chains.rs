//! Binary predicates that call each other, evaluated row by row.
//!
//! In `a(x, z) :- b(x, y), c(w, y), d(w, z)` the atoms are a chain that leads from `x` to `z`. If all recursive rules of a component of binary
//! predicates have this form, a round needs no sorting to find what is new. The rows of each predicate are kept in lists, by the first constant,
//! and by the second one too where a chain is gone through that way; what the last round added stands at the end of each list. A round is
//! the semi-naive one: every rule once for each of its atoms on the component, which reads the last round's rows, while the others read all.
//!
//! - *Backwards.* From the new rows of the atom the chain is gone back to the first constants of the head. What is found there, the constant and the
//!   place in the chain where it goes on, is put into buckets by the constant.
//! - *Forwards.* Each first constant belongs to one thread. That one marks which rows are there, and goes from every place to the end of the chain: what is not marked is
//!   new. It also marks where it has been in the middle of a chain, since from there it would find the same again.
//! - The new rows are put at the end of the lists, by the second constant through buckets.
//!
//! The rounds, the rows that each adds, and the inferences are those of the joins. Inferences are counted by the lengths of the lists: what is
//! passed by because it has been seen counts, as the joins would meet it.

use crate::lists::{Block, Lists};
use crate::matrix::List;
use std::collections::HashMap;
use std::ops::Range;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::{Mutex, PoisonError};
use streamlog_core::threads::{at_once, parts_for, uneven_parts_for};

/// An atom of a chain, as it is gone through from left to right: a relation of its own, or a predicate of the component, by its number; and whether that
/// leads from its second column to the first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Link {
    Fixed { relation: usize, back: bool },
    Own { pred: usize, back: bool },
}

/// A recursive rule: `head(x, z)` if the links lead from `x` to `z`, and these differ if they have to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Chain {
    pub head: usize,
    pub links: Vec<Link>,
    pub differ: bool,
}

/// A relation that stays as it is, by either column.
pub(crate) struct Fixed([List; 2]);

impl Fixed {
    pub fn of(list: List) -> Fixed {
        let other = List::of_parts(list.rows(), list.exchanged());
        Fixed([list, other])
    }
}

/// The rows of a predicate by one of its columns.
#[derive(Default)]
struct Rows {
    lists: Lists,
    /// Where the rows begin in each list that the last round added.
    from: Vec<u32>,
    /// The lists that have such rows.
    fresh: Vec<u32>,
}

impl Rows {
    fn new_ones(&self, i: usize) -> &[u32] {
        &self.lists.get(i)[self.from[i] as usize..]
    }

    /// What was added is not new any more.
    fn settle(&mut self) {
        for i in std::mem::take(&mut self.fresh) {
            self.from[i as usize] = self.lists.get(i as usize).len() as u32;
        }
    }
}

/// What a round did.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Round {
    /// The new rows of each predicate.
    pub added: Vec<usize>,
    pub inferences: u64,
}

/// What a thread needs, and leaves empty.
#[derive(Default)]
struct Scratch {
    /// The rows that the first constant has.
    known: Vec<u64>,
    found: Vec<u32>,
    /// For each place in the middle of a chain the constants that were there, and which these are.
    seen: Vec<Vec<u64>>,
    trail: Vec<(u32, u32)>,
}

/// A first constant that has one of so many pairs, or more, keeps its marks: these take a quarter of the memory of its list then.
const MANY: usize = 8;

/// Tasks that one thread does: for the predicate `head` and some first constants of a block. `None` stands for all tasks of the block.
struct Piece {
    head: usize,
    block: usize,
    of: Range<usize>,
    tasks: Option<Vec<Task>>,
}

/// Marks `x`; whether it was not marked.
#[inline]
fn mark(marks: &mut [u64], x: u32) -> bool {
    let (word, bit) = (&mut marks[x as usize / 64], 1 << (x % 64));
    let new = *word & bit == 0;
    *word |= bit;
    new
}

/// A first constant, the variant, and the place in the chain from which the new rows go on.
type Task = (u32, u32, u32);

/// New rows: each first constant with how many it has, ascending, and all second ones.
type New = (Vec<(u32, u32)>, Vec<u32>);

/// Tasks for each block of first constants, and how many new rows they begin with in all.
type Blocks = Vec<(Vec<Task>, usize)>;

/// The marks of a first constant, and which one it is.
type Marks = (u32, Vec<u64>);

/// How many rows a round has found, and how many are enough to know that there are too many.
struct Found {
    rows: AtomicUsize,
    most: usize,
}

impl Found {
    fn are_enough(&self) -> bool {
        self.rows.load(Relaxed) >= self.most
    }
}

/// A rule whose atom at this place reads the last round's rows.
#[derive(Clone, Copy)]
struct Variant {
    rule: usize,
    at: usize,
}

/// A component between two rounds.
pub(crate) struct Chains<'a> {
    n: usize,
    rules: &'a [Chain],
    fixed: Vec<Fixed>,
    /// By the predicate: its rows by the first column and by the second one.
    rows: Vec<[Rows; 2]>,
    /// By the predicate: for each first constant with very many rows ([`MANY`]) the marks of these. To set them in each round anew would take as long as all rows are
    /// many, however few the round adds.
    marks: Vec<HashMap<u32, Mutex<Vec<u64>>>>,
    /// Whether the rows by the second column are read.
    turned: Vec<bool>,
    variants: Vec<Variant>,
    /// Where the marks for the middle of each rule begin in [`Scratch::seen`].
    middles: Vec<usize>,
    scratch: Mutex<Vec<Scratch>>,
}

impl<'a> Chains<'a> {
    /// The predicates have the rows `all`, with constants below `n`, of which `new` are those of the last round: the same list if these are all.
    pub fn new(n: usize, rules: &'a [Chain], fixed: Vec<Fixed>, all: &[List], new: &[&List]) -> Chains<'a> {
        let mut turned = vec![false; all.len()];
        let mut variants = Vec::new();
        let mut middles = vec![0];
        for (r, Chain { links, .. }) in rules.iter().enumerate() {
            let last = links.iter().rposition(|link| matches!(link, Link::Own { .. }));
            for (at, link) in links.iter().enumerate() {
                if let Link::Own { pred, back } = link {
                    variants.push(Variant { rule: r, at });
                    // Gone through from the right to the left if one behind it has the new rows.
                    turned[*pred] |= *back || last > Some(at);
                }
            }
            middles.push(middles[r] + links.len() - 1);
        }
        let by = |all: &List, new: &List| {
            let mut from = vec![0; n];
            let size = Lists::in_each(n);
            let block = |(k, from): (usize, &mut [u32])| {
                let (mut block, mut fresh) = (Block::default(), Vec::new());
                for (i, from) in (k * size..).zip(from) {
                    let (all, new) = (all.slice(i), new.slice(i));
                    if !new.is_empty() {
                        fresh.push(i as u32);
                    }
                    if new.len() == all.len() {
                        block.add(all.iter().copied());
                        continue;
                    }
                    // Both ascend: the others first.
                    let mut left = new.iter().peekable();
                    let mut list: Vec<u32> = Vec::with_capacity(all.len());
                    list.extend(all.iter().filter(|z| left.next_if_eq(z).is_none()));
                    *from = list.len() as u32;
                    list.extend(new);
                    block.add(list.into_iter());
                }
                (block, fresh)
            };
            // Each thread makes some of the blocks.
            let some = n.div_ceil(size).div_ceil(parts_for(n + all.len())).max(1);
            let blocks = at_once(from.chunks_mut(some * size).enumerate(), |(part, from)| {
                (part * some..).zip(from.chunks_mut(size)).map(block).collect::<Vec<_>>()
            });
            let (blocks, fresh): (Vec<Block>, Vec<Vec<u32>>) = blocks.into_iter().flatten().unzip();
            let fresh = fresh.concat();
            Rows { lists: Lists::of(n, blocks), from, fresh }
        };
        let exchanged = |list: &List| List::of_parts(n, list.exchanged());
        let rows = all.iter().zip(new).zip(&turned).map(|((all, new), turned)| {
            let other = || {
                let all_exchanged = exchanged(all);
                if std::ptr::eq(all, *new) {
                    return by(&all_exchanged, &all_exchanged);
                }
                by(&all_exchanged, &exchanged(new))
            };
            let other = if *turned { other() } else { Rows::default() };
            [by(all, new), other]
        });
        let rows = rows.collect();
        let marks = all.iter().map(|_| HashMap::new()).collect();
        Chains { n, rules, fixed, rows, marks, turned, variants, middles, scratch: Mutex::default() }
    }

    /// Where the link leads from `i`; if it is `turned`, from the right to the left.
    #[inline]
    fn next(&self, link: Link, i: u32, turned: bool) -> &[u32] {
        match link {
            Link::Fixed { relation, back } => {
                self.fixed[relation].0[usize::from(back != turned)].slice(i as usize)
            }
            Link::Own { pred, back } => self.rows[pred][usize::from(back != turned)].lists.get(i as usize),
        }
    }

    /// The rows of the atom that the last round added, by the constant on its left.
    fn added(&self, Variant { rule, at }: Variant) -> &Rows {
        let Link::Own { pred, back } = self.rules[rule].links[at] else {
            unreachable!("it is of the component")
        };
        &self.rows[pred][usize::from(back)]
    }

    /// Calls `f` with the end of each way through the links, from the left or, if they are `turned`, from the right.
    fn ways(&self, links: &[Link], turned: bool, from: u32, f: &mut dyn FnMut(u32)) {
        let (link, rest) = match links {
            [] => return f(from),
            [rest @ .., link] if turned => (link, rest),
            [link, rest @ ..] => (link, rest),
        };
        self.next(*link, from, turned).iter().for_each(|i| self.ways(rest, turned, *i, f));
    }

    /// How many these are.
    fn count(&self, links: &[Link], turned: bool, from: u32) -> u64 {
        let (link, rest) = match links {
            [] => return 1,
            [rest @ .., link] if turned => (link, rest),
            [link, rest @ ..] => (link, rest),
        };
        let next = self.next(*link, from, turned);
        if rest.is_empty() {
            return next.len() as u64;
        }
        next.iter().map(|i| self.count(rest, turned, *i)).sum()
    }

    /// The inferences of a rule from the new rows of these lists of its atom.
    fn inferences(&self, variant: Variant, lists: &[u32]) -> u64 {
        let Chain { links, differ, .. } = &self.rules[variant.rule];
        let (before, after) = (&links[..variant.at], &links[variant.at + 1..]);
        let added = self.added(variant);
        let of_list = |s: &u32| {
            let new = added.new_ones(*s as usize);
            if !differ {
                return self.count(before, true, *s)
                    * new.iter().map(|y| self.count(after, false, *y)).sum::<u64>();
            }
            // The ends that are the same do not count.
            let mut sum = 0;
            self.ways(before, true, *s, &mut |x| {
                new.iter().for_each(|y| self.ways(after, false, *y, &mut |z| sum += u64::from(x != z)));
            });
            sum
        };
        lists.iter().map(of_list).sum()
    }

    fn with_scratch<R>(&self, f: impl FnOnce(&mut Scratch) -> R) -> R {
        let lock = || self.scratch.lock().unwrap_or_else(PoisonError::into_inner);
        let mut scratch = lock().pop().unwrap_or_else(|| {
            let marks = || vec![0; self.n.div_ceil(64)];
            let middles = *self.middles.last().expect("one more than there are rules");
            Scratch { known: marks(), seen: (0..middles).map(|_| marks()).collect(), ..Scratch::default() }
        });
        let result = f(&mut scratch);
        lock().push(scratch);
        result
    }

    /// The tasks for a rule from the new rows of these lists of its atom, in blocks of so many first constants.
    fn backwards(&self, variant: Variant, number: u32, lists: &[u32], size: usize) -> Blocks {
        let mut buckets: Blocks = vec![Default::default(); self.n.div_ceil(size)];
        let before = &self.rules[variant.rule].links[..variant.at];
        self.with_scratch(|scratch| {
            for s in lists {
                // Each constant once.
                let Scratch { known, found, .. } = scratch;
                match before {
                    [] => found.push(*s),
                    [link] => found.extend(self.next(*link, *s, true)),
                    _ => self.ways(before, true, *s, &mut |x| {
                        if mark(known, x) {
                            found.push(x);
                        }
                    }),
                }
                let new = self.added(variant).new_ones(*s as usize).len();
                for x in found.drain(..) {
                    known[x as usize / 64] = 0;
                    let (tasks, rows) = &mut buckets[x as usize / size];
                    tasks.push((x, number, *s));
                    *rows += new;
                }
            }
        });
        buckets
    }

    /// Goes on from `y` at the place `at` in the chain of a rule, for the first constant `x`.
    fn forwards(&self, rule: usize, at: usize, x: u32, y: u32, scratch: &mut Scratch) {
        let Chain { links, differ, .. } = &self.rules[rule];
        if at == links.len() {
            if !(*differ && x == y) && mark(&mut scratch.known, y) {
                scratch.found.push(y);
            }
            return;
        }
        let middle = self.middles[rule] + at - 1;
        if !mark(&mut scratch.seen[middle], y) {
            return;
        }
        scratch.trail.push((middle as u32, y));
        let next = self.next(links[at], y, false);
        if at + 1 == links.len() && !differ {
            for z in next {
                if mark(&mut scratch.known, *z) {
                    scratch.found.push(*z);
                }
            }
        } else {
            next.iter().for_each(|z| self.forwards(rule, at + 1, x, *z, scratch));
        }
    }

    /// The new rows of the predicate `head` that the tasks lead to: each first constant with how many it has, ascending, and all second ones; and the marks that are
    /// to be kept from now on. It ends early if the round has found enough.
    fn found(&self, head: usize, of: Range<usize>, tasks: &[&[Task]], so_far: &Found) -> (New, Vec<Marks>) {
        let (mut firsts, mut seconds, mut kept) = (Vec::new(), Vec::new(), Vec::new());
        let count: usize = tasks.iter().map(|tasks| tasks.len()).sum();
        let mut one = |x: u32, tasks: &mut dyn Iterator<Item = (u32, u32)>, scratch: &mut Scratch| {
            if so_far.are_enough() {
                return;
            }
            let there = self.rows[head][0].lists.get(x as usize);
            let marks =
                self.marks[head].get(&x).map(|marks| marks.lock().unwrap_or_else(PoisonError::into_inner));
            // The marks that are kept take the place of those that are empty.
            let kept_marks = marks.map(|mut marks| {
                std::mem::swap(&mut scratch.known, &mut *marks);
                marks
            });
            if kept_marks.is_none() {
                there.iter().for_each(|z| {
                    mark(&mut scratch.known, *z);
                });
            }
            for (number, s) in tasks {
                let variant = self.variants[number as usize];
                for y in self.added(variant).new_ones(s as usize) {
                    self.forwards(variant.rule, variant.at + 1, x, *y, scratch);
                }
            }
            if let Some(mut marks) = kept_marks {
                std::mem::swap(&mut scratch.known, &mut *marks);
            } else if there.len() >= self.n.div_ceil(MANY) {
                let empty = vec![0; scratch.known.len()];
                kept.push((x, std::mem::replace(&mut scratch.known, empty)));
            } else {
                there.iter().chain(&scratch.found).for_each(|z| scratch.known[*z as usize / 64] = 0);
            }
            for (middle, y) in scratch.trail.drain(..) {
                scratch.seen[middle as usize][y as usize / 64] = 0;
            }
            if !scratch.found.is_empty() {
                so_far.rows.fetch_add(scratch.found.len(), Relaxed);
                firsts.push((x, scratch.found.len() as u32));
                seconds.append(&mut scratch.found);
            }
        };
        self.with_scratch(|scratch| {
            if count * 8 < of.len() {
                let mut all: Vec<Task> = tasks.iter().flat_map(|tasks| tasks.iter().copied()).collect();
                all.sort_unstable();
                for of_one in all.chunk_by(|a, b| a.0 == b.0) {
                    one(of_one[0].0, &mut of_one.iter().map(|(_, number, s)| (*number, *s)), scratch);
                }
                return;
            }
            // The tasks of each constant one after the other: where the next one is.
            const NONE: u32 = u32::MAX;
            let mut first = vec![NONE; of.len()];
            let mut all: Vec<(u32, u32, u32)> = Vec::with_capacity(count);
            for (x, number, s) in tasks.iter().flat_map(|tasks| tasks.iter()) {
                let next = std::mem::replace(&mut first[*x as usize - of.start], all.len() as u32);
                all.push((*number, *s, next));
            }
            for (k, mut at) in first.into_iter().enumerate().filter(|(_, at)| *at != NONE) {
                let mut of_one = std::iter::from_fn(|| {
                    let (number, s, next) = *all.get(at as usize)?;
                    at = next;
                    Some((number, s))
                });
                one((of.start + k) as u32, &mut of_one, scratch);
            }
        });
        ((firsts, seconds), kept)
    }

    /// The tasks of a block, which begin with so many new rows each. First constants that lie side by side may have most of the work, so a block with several times its
    /// `share` of it is cut between two of them.
    fn pieces(&self, whole: Piece, tasks: &[&(Vec<Task>, usize)], share: usize) -> Vec<Piece> {
        if tasks.iter().map(|(_, rows)| rows).sum::<usize>() / 4 <= share {
            return vec![whole];
        }
        let mut tasks: Vec<Task> = tasks.iter().flat_map(|(tasks, _)| tasks).copied().collect();
        tasks.sort_unstable();
        let new =
            |(_, number, s): &Task| self.added(self.variants[*number as usize]).new_ones(*s as usize).len();
        let (mut pieces, mut piece, mut rows) = (Vec::new(), Vec::new(), 0);
        for of_one in tasks.chunk_by(|a, b| a.0 == b.0) {
            rows += of_one.iter().map(new).sum::<usize>();
            piece.extend_from_slice(of_one);
            if rows >= share {
                pieces.push(std::mem::take(&mut piece));
                rows = 0;
            }
        }
        pieces.push(piece);
        let bounds = |tasks: &[Task]| Some(tasks.first()?.0 as usize..tasks.last()?.0 as usize + 1);
        let pieces = pieces.into_iter().filter_map(|tasks| Some((bounds(&tasks)?, tasks)));
        pieces.map(|(of, tasks)| Piece { of, tasks: Some(tasks), ..whole }).collect()
    }

    /// The next round, which may add so many rows. `None` if it has too many inferences, and then nothing is done.
    fn round(&mut self, heavy: &dyn Fn(u64) -> bool, rows: usize) -> Option<Round> {
        let sources: Vec<&[u32]> =
            self.variants.iter().map(|variant| &self.added(*variant).fresh[..]).collect();
        // By how much there is to do for each variant it is cut into parts.
        let lists: usize = sources.iter().map(|lists| lists.len()).sum();
        // Few lists may be long ones, and are soon looked at.
        let new: usize = if lists < 1 << 12 {
            let new = |(variant, lists): (&Variant, &&[u32])| -> usize {
                lists.iter().map(|s| self.added(*variant).new_ones(*s as usize).len()).sum()
            };
            self.variants.iter().zip(&sources).map(new).sum()
        } else {
            lists * 16
        };
        let alone = parts_for(new) == 1;
        let each = lists.div_ceil(4 * parts_for(new)).max(1);
        let cut = || {
            let numbered = sources.iter().zip(0u32..);
            numbered.flat_map(|(lists, number)| lists.chunks(each).map(move |part| (number, part)))
        };
        let of = |number: u32| self.variants[number as usize];
        let count = |(number, part): (u32, &[u32])| self.inferences(of(number), part);
        let inferences: u64 =
            if alone { cut().map(count).sum() } else { at_once(cut(), count).into_iter().sum() };
        if heavy(inferences) {
            return None;
        }
        let parts = uneven_parts_for(inferences as usize);
        // Whole blocks of lists, each for one thread.
        let size = self.n.div_ceil(parts).max(1).next_multiple_of(Lists::in_each(self.n));
        let back = |(number, part): (u32, &[u32])| {
            (self.rules[of(number).rule].head, self.backwards(of(number), number, part, size))
        };
        let tasks: Vec<(usize, Blocks)> =
            if parts == 1 { cut().map(back).collect() } else { at_once(cut(), back) };
        let blocks = self.n.div_ceil(size);
        let of_block = |head: usize, block: usize| {
            tasks.iter().filter(move |(of, _)| *of == head).map(move |(_, blocks)| &blocks[block])
        };
        let all: usize = tasks.iter().flat_map(|(_, blocks)| blocks.iter().map(|(_, rows)| rows)).sum();
        // One thread does all there is, or each a share of it.
        let share = if parts == 1 { usize::MAX } else { all.div_ceil(parts).max(1) };
        let pieces = |(head, block): (usize, usize)| {
            let of = block * size..self.n.min((block + 1) * size);
            let whole = Piece { head, block, of, tasks: None };
            self.pieces(whole, &of_block(head, block).collect::<Vec<_>>(), share)
        };
        let work = (0..self.rows.len()).flat_map(|head| (0..blocks).map(move |block| (head, block)));
        let work = if parts == 1 { work.map(pieces).collect() } else { at_once(work, pieces) };
        let so_far = Found { rows: AtomicUsize::new(0), most: rows };
        let find = |Piece { head, block, of, tasks }: Piece| {
            let found = match &tasks {
                Some(tasks) => self.found(head, of, &[tasks], &so_far),
                None => {
                    let tasks = of_block(head, block).map(|(tasks, _)| &tasks[..]);
                    self.found(
                        head,
                        of,
                        &tasks.filter(|tasks| !tasks.is_empty()).collect::<Vec<_>>(),
                        &so_far,
                    )
                }
            };
            (head, block, found)
        };
        let work = work.into_iter().flatten();
        let found: Vec<_> = if parts == 1 { work.map(find).collect() } else { at_once(work, find) };
        drop(tasks);
        let mut by_head: Vec<Vec<Vec<New>>> = vec![vec![Vec::new(); blocks]; self.rows.len()];
        for (head, block, (new, kept)) in found {
            by_head[head][block].push(new);
            self.marks[head].extend(kept.into_iter().map(|(x, marks)| (x, Mutex::new(marks))));
        }
        let mut added = Vec::with_capacity(self.rows.len());
        for ((rows, new), turned) in self.rows.iter_mut().zip(by_head).zip(&self.turned) {
            added.push(new.iter().flatten().map(|(_, seconds)| seconds.len()).sum());
            let [by_first, by_second] = rows;
            by_first.settle();
            by_second.settle();
            append(by_first, size, &new, parts == 1);
            if *turned {
                append_exchanged(by_second, size, &new, parts == 1);
            }
        }
        Some(Round { added, inferences })
    }

    /// Goes on until a round adds nothing, and tells each round; or until the inferences of the next one are `heavy`: whether that was
    /// so. `Err` as soon as a predicate has more than `most` rows.
    pub fn run(
        &mut self,
        most: usize,
        heavy: &dyn Fn(u64) -> bool,
        told: &mut dyn FnMut(Round),
    ) -> Result<bool, ()> {
        let mut held: Vec<usize> = self.rows.iter().map(|[rows, _]| rows.lists.count()).collect();
        loop {
            // One more than there may be is enough to know that there are too many.
            let rows = most.saturating_add(1).saturating_mul(held.len()).saturating_sub(held.iter().sum());
            let Some(round) = self.round(heavy, rows) else { return Ok(true) };
            held.iter_mut().zip(&round.added).for_each(|(held, added)| *held += added);
            let ended = round.added.iter().all(|added| *added == 0);
            told(round);
            if held.iter().any(|held| *held > most) {
                return Err(());
            }
            if ended {
                return Ok(false);
            }
        }
    }

    /// The rows that the last round added to each predicate, as [`Chains::tables`].
    pub fn added_tables(&self, constants: &[u32]) -> Vec<Vec<u32>> {
        let of = |[rows, _]: &[Rows; 2]| {
            let block = |some: &[u32]| {
                let mut block = Block::default();
                some.iter().for_each(|i| block.add(rows.new_ones(*i as usize).iter().copied()));
                block
            };
            let numbers: Vec<u32> = (0..self.n as u32).collect();
            self.table(
                Lists::of(self.n, numbers.chunks(Lists::in_each(self.n)).map(block).collect()),
                constants,
            )
        };
        self.rows.iter().map(of).collect()
    }

    /// The rows of each predicate, ascending: a column of zeros, and the two of its constants.
    pub fn tables(mut self, constants: &[u32]) -> Vec<Vec<u32>> {
        // A table is larger than what it is made of, so all that only the rounds read goes before the first one, and the
        // lists of each predicate before the next one.
        self.fixed = Vec::new();
        self.marks = Vec::new();
        self.scratch = Mutex::default();
        let lists: Vec<Lists> =
            std::mem::take(&mut self.rows).into_iter().map(|[by_first, _]| by_first.lists).collect();
        // So many rows and more: what the lists left is hundreds of megabytes, and the tables take new memory.
        if lists.iter().map(Lists::count).sum::<usize>() > 1 << 25 {
            streamlog_memory::give_back();
        }
        lists.into_iter().map(|lists| self.table(lists, constants)).collect()
    }

    fn table(&self, mut lists: Lists, constants: &[u32]) -> Vec<u32> {
        let count = lists.count();
        let some = lists.blocks.len().div_ceil(uneven_parts_for(count)).max(1);
        at_once(lists.blocks.chunks_mut(some), |blocks| blocks.iter_mut().for_each(Block::sort));
        let mut table = vec![0; 3 * count];
        let (mut firsts, mut seconds) = table[count..].split_at_mut(count);
        let mut parts = Vec::new();
        let size = some * Lists::in_each(self.n);
        for (k, blocks) in lists.blocks.chunks(some).enumerate() {
            let rows = blocks.iter().map(Block::count).sum();
            let (first, second);
            (first, firsts) = std::mem::take(&mut firsts).split_at_mut(rows);
            (second, seconds) = std::mem::take(&mut seconds).split_at_mut(rows);
            parts.push((k * size, blocks, first, second));
        }
        at_once(parts, |(start, blocks, first, second)| {
            let mut at = 0;
            for (list, x) in blocks.iter().flat_map(Block::each).zip(&constants[start..]) {
                first[at..at + list.len()].fill(*x);
                second[at..].iter_mut().zip(list).for_each(|(place, z)| *place = constants[*z as usize]);
                at += list.len();
            }
        });
        table
    }
}

/// Puts the new rows at the end of the lists by the first column. Each part of them is for so many blocks of lists.
fn append(rows: &mut Rows, size: usize, new: &[Vec<New>], alone: bool) {
    let each_block = Lists::in_each(rows.from.len());
    let work = rows.lists.blocks.chunks_mut(size / each_block).zip(new).enumerate();
    let each = |(part, (blocks, new)): (usize, (&mut [Block], &Vec<New>))| {
        for (firsts, seconds) in new {
            let mut rest = &seconds[..];
            for (x, count) in firsts {
                let (of_one, others) = rest.split_at(*count as usize);
                let i = *x as usize - part * size;
                blocks[i / each_block].extend(i % each_block, of_one.iter().copied());
                rest = others;
            }
        }
    };
    if alone {
        work.for_each(each);
    } else {
        at_once(work, each);
    }
    rows.fresh = new.iter().flatten().flat_map(|(firsts, _)| firsts.iter().map(|(x, _)| *x)).collect();
}

/// The same by the second column.
fn append_exchanged(rows: &mut Rows, size: usize, new: &[Vec<New>], alone: bool) {
    let each_block = Lists::in_each(rows.from.len());
    let parts = rows.from.len().div_ceil(size);
    let sort = |(firsts, seconds): &New| {
        let mut buckets: Vec<Vec<(u32, u32)>> = vec![Vec::new(); parts];
        let mut rest = &seconds[..];
        for (x, count) in firsts {
            let (of_one, others) = rest.split_at(*count as usize);
            of_one.iter().for_each(|z| buckets[*z as usize / size].push((*z, *x)));
            rest = others;
        }
        buckets
    };
    let buckets: Vec<Vec<Vec<(u32, u32)>>> =
        if alone { new.iter().flatten().map(sort).collect() } else { at_once(new.iter().flatten(), sort) };
    let from = &rows.from;
    let work = rows.lists.blocks.chunks_mut(size / each_block).enumerate();
    let each = |(part, blocks): (usize, &mut [Block])| {
        let mut fresh = Vec::new();
        for (z, x) in buckets.iter().flat_map(|buckets| &buckets[part]) {
            let i = *z as usize - part * size;
            let (block, i) = (&mut blocks[i / each_block], i % each_block);
            if block.get(i).len() == from[*z as usize] as usize {
                fresh.push(*z);
            }
            block.extend(i, std::iter::once(*x));
        }
        fresh
    };
    let fresh: Vec<Vec<u32>> = if alone { work.map(each).collect() } else { at_once(work, each) };
    rows.fresh = fresh.concat();
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::conformance::Rng;
    use std::collections::BTreeSet;

    type Pairs = BTreeSet<(usize, usize)>;

    /// The rounds by the definition: every way through each rule with a new row at one atom of the component.
    fn by_definition(
        n: usize,
        rules: &[Chain],
        fixed: &[Vec<(usize, usize)>],
        (first, last): (&[Pairs], &[Pairs]),
    ) -> (Vec<Pairs>, Vec<Round>) {
        let (mut all, mut new) = (first.to_vec(), last.to_vec());
        let mut rounds = Vec::new();
        loop {
            let mut heads: Vec<Pairs> = vec![Pairs::new(); first.len()];
            let mut inferences = 0;
            for Chain { head, links, differ } in rules {
                for at in (0..links.len()).filter(|at| matches!(links[*at], Link::Own { .. })) {
                    // The ways so far: where they began, and where they are.
                    let mut ways: Vec<(usize, usize)> = (0..n).map(|x| (x, x)).collect();
                    for (i, link) in links.iter().enumerate() {
                        let mut next = vec![Vec::new(); n];
                        let mut enter = |a: usize, b: usize, back: bool| {
                            if back { next[b].push(a) } else { next[a].push(b) }
                        };
                        match link {
                            Link::Fixed { relation, back } => {
                                fixed[*relation].iter().for_each(|(a, b)| enter(*a, *b, *back));
                            }
                            Link::Own { pred, back } => {
                                let rows = if i == at { &new[*pred] } else { &all[*pred] };
                                rows.iter().for_each(|(a, b)| enter(*a, *b, *back));
                            }
                        }
                        ways = ways.iter().flat_map(|(x, y)| next[*y].iter().map(|z| (*x, *z))).collect();
                    }
                    let ways = ways.into_iter().filter(|(x, z)| !differ || x != z);
                    ways.for_each(|way| {
                        inferences += 1;
                        heads[*head].insert(way);
                    });
                }
            }
            new = heads.iter().zip(&all).map(|(heads, all)| heads - all).collect();
            rounds.push(Round { added: new.iter().map(Pairs::len).collect(), inferences });
            all.iter_mut().zip(&new).for_each(|(all, new)| all.extend(new));
            if new.iter().all(Pairs::is_empty) {
                return (all, rounds);
            }
        }
    }

    /// Ten first constants with a thousand new rows each, in one block: one piece if that is the share of a thread, and else one for each that has as much as a share.
    #[test]
    fn a_block_with_far_more_than_its_share_is_cut_between_two_constants() {
        let n = 2000;
        let rows = List::of(n, (0..10).flat_map(|x| (0..1000).map(move |z| (100 + x, 2 * z))));
        let rules = [Chain { head: 0, links: vec![Link::Own { pred: 0, back: false }; 2], differ: false }];
        let component = Chains::new(n, &rules, Vec::new(), std::slice::from_ref(&rows), &[&rows]);
        let tasks = component.backwards(component.variants[0], 0, &component.rows[0][0].fresh, n);
        assert_eq!((tasks.len(), tasks[0].0.len(), tasks[0].1), (1, 10, 10_000));
        for (share, expected) in [(10_000, 1), (2_500, 1), (2_400, 4), (1_500, 5), (1_000, 10), (1, 10)] {
            let whole = Piece { head: 0, block: 0, of: 0..n, tasks: None };
            let pieces = component.pieces(whole, &[&tasks[0]], share);
            assert_eq!(pieces.len(), expected, "{share}");
            if expected > 1 {
                let all: Vec<Task> = pieces.iter().flat_map(|piece| piece.tasks.clone().unwrap()).collect();
                assert!(all.iter().map(|(x, ..)| *x).eq(100..110), "{share}");
                let bounds: Vec<usize> =
                    pieces.iter().flat_map(|piece| [piece.of.start, piece.of.end]).collect();
                assert!(bounds.is_sorted() && bounds[0] == 100 && bounds[bounds.len() - 1] == 110, "{share}");
            }
        }
    }

    /// A few first constants that lie side by side come to have a pair with most of the others: so much that several threads share it, and the marks are kept.
    #[test]
    fn a_few_first_constants_with_all_the_work_are_as_by_the_definition() {
        let n = 3000;
        for seed in 0..4 {
            let rng = &mut Rng::new(seed);
            let links = (0..n).flat_map(|i| (0..8).map(move |_| i)).map(|i| (i, rng.below(n))).collect();
            let fixed: Vec<Vec<(usize, usize)>> = vec![links];
            // Twelve begin, side by side or scattered.
            let begin = |k: usize| (if seed % 2 == 0 { 100 + k } else { 100 + k * k * k }, 7 * k);
            let first = vec![(0..12).map(begin).collect::<Pairs>(), Pairs::new()];
            let own = |pred| Link::Own { pred, back: false };
            let to = |back| Link::Fixed { relation: 0, back };
            let mut rules = vec![
                Chain { head: 1, links: vec![own(0), to(true)], differ: false },
                Chain { head: 0, links: vec![own(1), to(false)], differ: seed == 3 },
            ];
            if seed > 1 {
                rules.push(Chain { head: 0, links: vec![own(0), own(1)], differ: false });
            }
            let (expected, rounds) = by_definition(n, &rules, &fixed, (&first, &first));
            assert!(rounds.iter().any(|round| round.inferences > 200_000), "{rounds:?}");
            let lists: Vec<List> = first.iter().map(|rows| List::of(n, rows.iter().copied())).collect();
            let of = fixed.iter().map(|pairs| Fixed::of(List::of(n, pairs.iter().copied()))).collect();
            let mut component = Chains::new(n, &rules, of, &lists, &lists.iter().collect::<Vec<_>>());
            let mut told = Vec::new();
            assert_eq!(component.run(usize::MAX, &|_| false, &mut |round| told.push(round)), Ok(false));
            assert_eq!(told, rounds, "seed {seed}");
            assert!(component.marks.iter().any(|marks| marks.len() > 5), "seed {seed}");
            let constants: Vec<u32> = (0..n as u32).collect();
            for (table, expected) in component.tables(&constants).iter().zip(&expected) {
                let (firsts, seconds) = table[expected.len()..].split_at(expected.len());
                let rows = firsts.iter().zip(seconds).map(|(x, z)| (*x as usize, *z as usize));
                assert!(rows.eq(expected.iter().copied()), "seed {seed}");
            }
        }
    }

    #[test]
    fn the_rounds_and_the_rows_are_those_of_the_definition() {
        let (mut rows, mut deepest) = (0, 0);
        for seed in 0..2500 {
            let rng = &mut Rng::new(seed);
            let n = [2, 5, 9, 30][rng.below(4)];
            let some = |rng: &mut Rng, most: usize| -> Vec<(usize, usize)> {
                (0..rng.below(most + 1)).map(|_| (rng.below(n), rng.below(n))).collect()
            };
            // A pair of a relation may occur several times, one of a predicate not.
            let fixed: Vec<Vec<(usize, usize)>> = (0..1 + rng.below(2)).map(|_| some(rng, n)).collect();
            let preds = 1 + rng.below(3);
            let first: Vec<Pairs> = (0..preds).map(|_| some(rng, n).into_iter().collect()).collect();
            // As after the first round, or between two others.
            let part = rng.below(2) == 0;
            let mut last = first.clone();
            last.iter_mut().for_each(|rows| rows.retain(|_| !part || rng.below(3) == 0));
            let rules: Vec<Chain> = (0..1 + rng.below(4))
                .map(|_| {
                    let mut links: Vec<Link> = (0..1 + rng.below(4))
                        .map(|_| {
                            let back = rng.below(3) == 0;
                            if rng.below(2) == 0 {
                                Link::Fixed { relation: rng.below(fixed.len()), back }
                            } else {
                                Link::Own { pred: rng.below(preds), back }
                            }
                        })
                        .collect();
                    if !links.iter().any(|link| matches!(link, Link::Own { .. })) {
                        links[0] = Link::Own { pred: rng.below(preds), back: false };
                    }
                    Chain { head: rng.below(preds), links, differ: rng.below(4) == 0 }
                })
                .collect();
            let (expected, rounds) = by_definition(n, &rules, &fixed, (&first, &last));
            let lists = |rows: &[Pairs]| -> Vec<List> {
                rows.iter().map(|rows| List::of(n, rows.iter().copied())).collect()
            };
            let (all, new) = (lists(&first), lists(&last));
            let of = || fixed.iter().map(|pairs| Fixed::of(List::of(n, pairs.iter().copied()))).collect();
            let mut component = Chains::new(n, &rules, of(), &all, &new.iter().collect::<Vec<_>>());
            let run = |component: &mut Chains<'_>, most: usize| {
                let mut told = Vec::new();
                component.run(most, &|_| false, &mut |round| told.push(round)).map(|left| {
                    assert!(!left);
                    told
                })
            };
            assert_eq!(run(&mut component, usize::MAX).as_ref(), Ok(&rounds), "seed {seed}: {rules:?}");
            let constants: Vec<u32> = (0..n as u32).map(|i| 3 * i + 5).collect();
            for (table, expected) in component.tables(&constants).iter().zip(&expected) {
                let count = expected.len();
                let code = |i: usize| constants[i];
                let mut columns = vec![0; count];
                columns.extend(expected.iter().map(|(a, _)| code(*a)));
                columns.extend(expected.iter().map(|(_, b)| code(*b)));
                assert_eq!(*table, columns, "seed {seed}: {rules:?}");
                rows += count;
            }
            deepest = deepest.max(rounds.len());
            // One row more than there may be.
            let most = expected.iter().map(Pairs::len).max().unwrap_or(0);
            let grown =
                expected.iter().zip(&first).any(|(all, first)| all.len() == most && first.len() < most);
            assert_eq!(
                run(&mut Chains::new(n, &rules, of(), &all, &new.iter().collect::<Vec<_>>()), most),
                Ok(rounds)
            );
            if grown {
                assert!(
                    run(&mut Chains::new(n, &rules, of(), &all, &new.iter().collect::<Vec<_>>()), most - 1)
                        .is_err()
                );
            }
        }
        assert!(rows > 50_000 && deepest > 8, "{rows} rows, {deepest} rounds");
    }
}
