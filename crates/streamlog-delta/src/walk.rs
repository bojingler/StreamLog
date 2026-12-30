//! What each key reaches over steps that come and go: the recursion `p(k, z) :- base(k, z)`, `p(k, z) :- p(k, y), step(y, z)`.
//!
//! The recursion keeps the key, so what one key reaches does not depend on another one ([`crate::apart`]). If a few steps change, most keys keep all that they reach:
//!
//! - A step `y → z` that goes matters only to keys that reach `y`; and one that still reaches `z` without the step reaches all
//!   that it did, since whatever comes after the step comes after `z`. Whether it does is found out for all keys at once, by one search
//!   backwards from `z`. What the others reach is searched anew.
//! - A step that comes matters only to keys that reach `y` and did not reach `z`. They go on from `z`.
//!
//! Keys and nodes are numbers below some bound, as [`crate::live`] gives them to constants.

use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use streamlog_core::threads::at_once;

/// Some of the nodes: a list, ascending, or a bit for each if that is smaller.
#[derive(Clone, Debug)]
pub(crate) enum Nodes {
    List(Vec<u32>),
    Bits(Vec<u64>, usize),
}

impl Nodes {
    fn of(mut found: Vec<u32>, bound: usize) -> Nodes {
        if found.len() * 32 <= bound {
            found.sort_unstable();
            return Nodes::List(found);
        }
        let mut bits = vec![0; bound.div_ceil(64)];
        found.iter().for_each(|x| bits[*x as usize / 64] |= 1 << (x % 64));
        Nodes::Bits(bits, found.len())
    }

    /// The same for numbers of which some may occur again.
    pub fn of_some(mut found: Vec<u32>, bound: usize) -> Nodes {
        if found.len() * 32 <= bound {
            found.sort_unstable();
            found.dedup();
            return Nodes::List(found);
        }
        match Nodes::of(found, bound) {
            Nodes::Bits(bits, _) => {
                let len = bits.iter().map(|word| word.count_ones() as usize).sum();
                Nodes::Bits(bits, len)
            }
            list => list,
        }
    }

    /// Those that are only in the first, and those that are only in the second, if they are at most so many.
    pub fn apart(old: &Nodes, new: &Nodes, most: usize) -> Option<(Vec<u32>, Vec<u32>)> {
        if old.len().abs_diff(new.len()) > most {
            return None;
        }
        let (mut gone, mut come) = (Vec::new(), Vec::new());
        match (old, new) {
            (Nodes::Bits(old, _), Nodes::Bits(new, _)) => {
                // One of them may be from a time with fewer constants.
                let word = |bits: &[u64], i: usize| bits.get(i).copied().unwrap_or(0);
                for i in 0..old.len().max(new.len()) {
                    let (x, y) = (word(old, i), word(new, i));
                    if x != y {
                        ones(i, x & !y, |x| gone.push(x));
                        ones(i, y & !x, |x| come.push(x));
                        if gone.len() + come.len() > most {
                            return None;
                        }
                    }
                }
            }
            _ => {
                old.each(|x| {
                    if !new.contains(x) {
                        gone.push(x)
                    }
                });
                new.each(|x| {
                    if !old.contains(x) {
                        come.push(x)
                    }
                });
            }
        }
        (gone.len() + come.len() <= most).then_some((gone, come))
    }

    pub fn len(&self) -> usize {
        match self {
            Nodes::List(list) => list.len(),
            Nodes::Bits(_, len) => *len,
        }
    }

    fn contains(&self, x: u32) -> bool {
        match self {
            Nodes::List(list) => list.binary_search(&x).is_ok(),
            Nodes::Bits(bits, _) => bits.get(x as usize / 64).is_some_and(|word| word >> (x % 64) & 1 == 1),
        }
    }

    pub fn each(&self, mut f: impl FnMut(u32)) {
        match self {
            Nodes::List(list) => list.iter().for_each(|x| f(*x)),
            Nodes::Bits(bits, _) => bits.iter().enumerate().for_each(|(i, word)| ones(i, *word, &mut f)),
        }
    }

    /// The numbers that it takes in memory.
    pub fn size(&self) -> usize {
        match self {
            Nodes::List(list) => list.len(),
            Nodes::Bits(bits, _) => 2 * bits.len(),
        }
    }
}

/// Gives `f` the numbers whose bits are set in this word, the `i`-th one.
#[inline]
fn ones(i: usize, mut word: u64, mut f: impl FnMut(u32)) {
    while word != 0 {
        f(i as u32 * 64 + word.trailing_zeros());
        word &= word - 1;
    }
}

/// What a search needs, and leaves ready for the next one.
struct Search {
    /// A bit for each node.
    marks: Vec<u64>,
    found: Vec<u32>,
    /// The steps gone through.
    steps: u64,
}

impl Search {
    fn new(bound: usize) -> Search {
        Search { marks: vec![0; bound.div_ceil(64)], found: Vec::new(), steps: 0 }
    }

    fn visit(&mut self, x: u32) {
        let (word, bit) = (&mut self.marks[x as usize / 64], 1 << (x % 64));
        if *word & bit == 0 {
            *word |= bit;
            self.found.push(x);
        }
    }

    fn is_marked(&self, x: u32) -> bool {
        self.marks[x as usize / 64] >> (x % 64) & 1 == 1
    }

    /// Goes on from what is found from the place `at` on.
    fn on(&mut self, next: &[Vec<u32>], at: usize) {
        self.up_to(next, at, u64::MAX);
    }

    /// The same as long as it has not gone through so many steps in all; whether it has come to an end.
    fn up_to(&mut self, next: &[Vec<u32>], mut at: usize, most: u64) -> bool {
        while let Some(y) = self.found.get(at) {
            if self.steps > most {
                return false;
            }
            let steps = &next[*y as usize];
            self.steps += 1 + steps.len() as u64;
            steps.iter().for_each(|z| self.visit(*z));
            at += 1;
        }
        true
    }

    /// What it has found; nothing is marked any more.
    fn take(&mut self) -> Vec<u32> {
        self.found.iter().for_each(|x| self.marks[*x as usize / 64] = 0);
        std::mem::take(&mut self.found)
    }
}

/// A row, and whether it comes or goes.
pub(crate) type Told = (u32, u32, bool);

/// What a turn has changed.
#[derive(Default)]
pub(crate) struct Changes {
    pub rows: Vec<Told>,
    /// Whether the rows of a key that had none before are to be told by the key alone, and those of one that has none now.
    pub by_key: bool,
    pub fresh: Vec<u32>,
    pub gone: Vec<(u32, Nodes)>,
}

impl Changes {
    /// Notes what a key reached and reaches now.
    fn note(&mut self, key: u32, old: Nodes, new: &Nodes) {
        if self.by_key && old.len() == 0 && new.len() > 0 {
            self.fresh.push(key);
        } else if self.by_key && new.len() == 0 && old.len() > 0 {
            self.gone.push((key, old));
        } else {
            old.each(|x| {
                if !new.contains(x) {
                    self.rows.push((key, x, false))
                }
            });
            new.each(|x| {
                if !old.contains(x) {
                    self.rows.push((key, x, true))
                }
            });
        }
    }
}

#[derive(Default)]
pub(crate) struct Walk {
    /// The steps from each node and to it; one that has several derivations stands there as often.
    next: Vec<Vec<u32>>,
    back: Vec<Vec<u32>>,
    steps: usize,
    /// Where each key begins, as often as that is derived, and what it reaches.
    base: BTreeMap<u32, Vec<u32>>,
    /// The keys that begin at each node.
    begin: Vec<Vec<u32>>,
    found: BTreeMap<u32, Nodes>,
    rows: usize,
    /// What has changed since the last turn: steps, and where keys begin.
    pub step_changes: Vec<Told>,
    pub base_changes: Vec<Told>,
    /// Rows that are to be seen as they were, whatever is there now: whether they were there.
    pub otherwise: BTreeMap<(u32, u32), bool>,
}

/// Each row once, with how often it comes (or goes, if negative).
fn net(mut changes: Vec<Told>) -> Vec<(u32, u32, i32)> {
    changes.sort_unstable();
    let same = |a: &Told, b: &Told| (a.0, a.1) == (b.0, b.1);
    let sum = |of_one: &[Told]| of_one.iter().map(|(_, _, comes)| if *comes { 1 } else { -1 }).sum();
    changes.chunk_by(same).map(|c| (c[0].0, c[0].1, sum(c))).filter(|(_, _, n)| *n != 0).collect()
}

/// Enters `n` more of `x`, or takes so many out; whether that is the first one or was the last.
fn enter(list: &mut Vec<u32>, x: u32, n: i32) -> bool {
    let there = list.contains(&x);
    if n > 0 {
        list.extend(std::iter::repeat_n(x, n as usize));
        return !there;
    }
    for _ in n..0 {
        if let Some(at) = list.iter().position(|y| *y == x) {
            list.swap_remove(at);
        }
    }
    there && !list.contains(&x)
}

/// So many keys at most are searched anew without looking whether they need it.
const FEW: usize = 4;

impl Walk {
    pub fn is_pending(&self) -> bool {
        !self.step_changes.is_empty() || !self.base_changes.is_empty()
    }

    /// The number of rows.
    pub fn rows(&self) -> usize {
        self.rows
    }

    /// The numbers that it takes in memory, about.
    pub fn size(&self) -> usize {
        self.found.values().map(|nodes| nodes.size() + 8).sum::<usize>()
            + 2 * self.steps
            + 18 * self.next.len()
    }

    /// How many keys reach something.
    pub fn keys(&self) -> usize {
        self.found.len()
    }

    /// How many nodes the key reaches.
    pub fn reached(&self, key: u32) -> usize {
        self.found.get(&key).map_or(0, Nodes::len)
    }

    /// Lets the rows of keys that are gone be seen once more.
    pub fn see(&mut self, gone: Vec<(u32, Nodes)>) {
        self.found.extend(gone);
    }

    pub fn see_no_more(&mut self, gone: &[u32]) {
        gone.iter().for_each(|key| drop(self.found.remove(key)));
    }

    pub fn contains(&self, key: u32, node: u32) -> bool {
        match self.otherwise.get(&(key, node)) {
            Some(there) => *there,
            None => self.found.get(&key).is_some_and(|nodes| nodes.contains(node)),
        }
    }

    /// All that the key reaches, if everybody is to see that as it is now.
    pub fn all_of(&self, key: u32) -> Option<&Nodes> {
        const NOTHING: &Nodes = &Nodes::List(Vec::new());
        self.otherwise.is_empty().then(|| self.found.get(&key).unwrap_or(NOTHING))
    }

    /// Gives `f` the rows with the key and the node, as far as these are known.
    pub fn each(&self, key: Option<u32>, node: Option<u32>, f: &mut dyn FnMut(u32, u32)) {
        match (key, node) {
            (Some(key), Some(node)) => {
                if self.contains(key, node) {
                    f(key, node);
                }
            }
            (Some(key), None) => {
                let plain = self.otherwise.is_empty();
                if let Some(nodes) = self.found.get(&key) {
                    nodes.each(|node| {
                        if plain || self.contains(key, node) {
                            f(key, node);
                        }
                    });
                }
                // Those that are not there any more.
                for ((_, node), there) in self.otherwise.range((key, 0)..=(key, u32::MAX)) {
                    if *there && !self.found.get(&key).is_some_and(|nodes| nodes.contains(*node)) {
                        f(key, *node);
                    }
                }
            }
            (None, node) => {
                let gone =
                    self.otherwise.keys().map(|(key, _)| *key).filter(|key| !self.found.contains_key(key));
                let mut gone: Vec<u32> = gone.collect();
                gone.dedup();
                self.found.keys().copied().chain(gone).for_each(|key| self.each(Some(key), node, f));
            }
        }
    }

    /// The keys that reach the node: found by a search backwards from it, or if many nodes lead there, by looking at every key.
    /// `search` is empty, and is so again.
    fn reaching(&self, node: u32, search: &mut Search) -> Vec<u32> {
        search.visit(node);
        let most = search.steps + self.found.len() as u64 / 4;
        if search.up_to(&self.back, 0, most) {
            let begin = search.take();
            let mut keys: Vec<u32> = begin.iter().flat_map(|x| &self.begin[*x as usize]).copied().collect();
            keys.sort_unstable();
            keys.dedup();
            return keys;
        }
        search.take();
        search.steps += self.found.len() as u64;
        self.found.iter().filter(|(_, nodes)| nodes.contains(node)).map(|(key, _)| *key).collect()
    }

    /// Searches from each of the keys, on several threads if they are many.
    fn searched(
        &self,
        keys: &[u32],
        bound: usize,
        limit: u64,
        spent: &mut u64,
    ) -> Option<Vec<(u32, Vec<u32>)>> {
        let threads = if keys.len() < 64 { 1 } else { streamlog_memory::processors() };
        // All steps count, whoever made them, so it does not depend on the threads whether there are too many.
        let most = limit.saturating_sub(*spent).saturating_mul(threads as u64);
        let steps = AtomicU64::new(0);
        let search = |keys: &[u32]| {
            let mut search = Search::new(bound);
            let of = |key: &u32| {
                self.base.get(key).into_iter().flatten().for_each(|x| search.visit(*x));
                let ended = search.up_to(&self.next, 0, most);
                let made = steps.fetch_add(std::mem::take(&mut search.steps), Relaxed);
                (ended && made <= most).then(|| (*key, search.take()))
            };
            keys.iter().map(of).collect::<Option<Vec<_>>>()
        };
        let parts = if threads == 1 {
            vec![search(keys)]
        } else {
            at_once(keys.chunks(keys.len().div_ceil(8 * threads).max(1)), search)
        };
        let steps = steps.into_inner();
        *spent += steps / threads as u64;
        (steps <= most).then(|| parts.into_iter().flatten().flatten().collect())
    }

    /// Brings what the keys reach up to date, for constants with numbers below `bound`. `tell` gets each row that comes or goes, if anybody is to be
    /// told. `spent` counts the steps gone through; `None` if they are more than `limit`, and then nothing here is of any use.
    pub fn settle(
        &mut self,
        bound: usize,
        limit: u64,
        spent: &mut u64,
        mut tell: Option<&mut Changes>,
    ) -> Option<()> {
        if self.next.len() < bound {
            self.next.resize_with(bound, Vec::new);
            self.back.resize_with(bound, Vec::new);
            self.begin.resize_with(bound, Vec::new);
        }
        let step_changes = net(std::mem::take(&mut self.step_changes));
        let base_changes = net(std::mem::take(&mut self.base_changes));
        *spent += (step_changes.len() + base_changes.len()) as u64;

        // Who reaches a step that goes, by the steps that there were.
        let mut search = Search::new(bound);
        let all_anew = step_changes.len() * 8 > self.steps;
        let mut concerned: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
        for (y, ..) in step_changes.iter().filter(|(.., n)| *n < 0 && !all_anew) {
            concerned.entry(*y).or_insert_with(|| self.reaching(*y, &mut search));
        }
        // What has no other derivation: of these the rows may depend.
        let (mut gone, mut come) = (Vec::<(u32, u32)>::new(), Vec::<(u32, u32)>::new());
        for (y, z, n) in step_changes {
            enter(&mut self.back[z as usize], y, n);
            if enter(&mut self.next[y as usize], z, n) {
                if n < 0 { &mut gone } else { &mut come }.push((y, z));
            }
            self.steps = self.steps.wrapping_add_signed(n as isize);
        }
        // The keys that begin elsewhere now: fewer places, or further ones.
        let (mut fewer, mut further) = (Vec::new(), BTreeMap::<u32, Vec<u32>>::new());
        for (key, x, n) in base_changes {
            let places = self.base.entry(key).or_default();
            if enter(places, x, n) {
                if n < 0 {
                    fewer.push(key);
                    enter(&mut self.begin[x as usize], key, -1);
                } else {
                    further.entry(key).or_default().push(x);
                    self.begin[x as usize].push(key);
                }
            }
            if places.is_empty() {
                self.base.remove(&key);
            }
        }
        fewer.dedup();

        // The keys to be searched anew.
        let mut anew: Vec<u32> = if all_anew {
            let gone = self.found.keys().filter(|key| !self.base.contains_key(key));
            self.base.keys().chain(gone).copied().collect()
        } else {
            let mut lost: Vec<u32> = fewer;
            let mut before = None;
            gone.sort_unstable_by_key(|(y, z)| (*z, *y));
            for (y, z) in &gone {
                let concerned = &concerned[y];
                if concerned.len() <= FEW {
                    lost.extend(concerned);
                    continue;
                }
                // Who still reaches `z`: whoever begins where the search backwards comes by.
                if before != Some(*z) {
                    search.take();
                    search.visit(*z);
                    search.on(&self.back, 0);
                    before = Some(*z);
                }
                let reaches =
                    |key: &u32| self.base.get(key).is_some_and(|b| b.iter().any(|x| search.is_marked(*x)));
                lost.extend(concerned.iter().filter(|key| !reaches(key)));
            }
            search.take();
            lost
        };
        anew.sort_unstable();
        anew.dedup();
        *spent += std::mem::take(&mut search.steps);
        // What that will take, about as much as last time.
        let each = (self.rows / self.found.len().max(1)) * (1 + self.steps / bound.max(1));
        let threads = if anew.len() < 64 { 1 } else { streamlog_memory::processors() };
        if *spent + (anew.len() * each / threads) as u64 > limit {
            return None;
        }
        for (key, found) in self.searched(&anew, bound, limit, spent)? {
            let old = self.found.remove(&key).unwrap_or(Nodes::List(Vec::new()));
            self.rows = self.rows + found.len() - old.len();
            *spent += (found.len() + old.len()) as u64;
            let nodes = Nodes::of(found, bound);
            if let Some(tell) = &mut tell {
                tell.note(key, old, &nodes);
            }
            if nodes.len() > 0 {
                self.found.insert(key, nodes);
            }
        }

        // The others go on from where the new steps lead.
        if !all_anew {
            for (y, z) in come {
                for key in self.reaching(y, &mut search) {
                    if self.found.get(&key).is_some_and(|nodes| nodes.contains(y) && !nodes.contains(z)) {
                        further.entry(key).or_default().push(z);
                    }
                }
            }
            for (key, from) in further {
                if anew.binary_search(&key).is_ok() {
                    continue;
                }
                let old = self.found.remove(&key).unwrap_or(Nodes::List(Vec::new()));
                let (at, before) = match old {
                    // The bits are the marks of a search that has come so far.
                    Nodes::Bits(mut bits, len) => {
                        bits.resize(search.marks.len(), 0);
                        std::mem::swap(&mut search.marks, &mut bits);
                        (0, Some((bits, len)))
                    }
                    Nodes::List(list) => {
                        list.iter().for_each(|x| search.visit(*x));
                        (list.len(), None)
                    }
                };
                from.iter().for_each(|x| search.visit(*x));
                search.on(&self.next, at);
                *spent += (at + if before.is_some() { bound / 64 } else { 0 }) as u64;
                self.rows += search.found.len() - at;
                match &mut tell {
                    Some(tell) if tell.by_key && at == 0 && before.is_none() => tell.fresh.push(key),
                    Some(tell) => tell.rows.extend(search.found[at..].iter().map(|x| (key, *x, true))),
                    None => {}
                }
                let nodes = match before {
                    Some((mut unmarked, len)) => {
                        std::mem::swap(&mut search.marks, &mut unmarked);
                        let len = len + search.found.len();
                        search.found.clear();
                        Nodes::Bits(unmarked, len)
                    }
                    None => Nodes::of(search.take(), bound),
                };
                self.found.insert(key, nodes);
                if *spent + search.steps > limit {
                    return None;
                }
            }
        }
        *spent += search.steps;
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::conformance::Rng;
    use std::collections::BTreeSet;

    /// Some numbers in both forms, with repetitions, and what is in one and not in the other.
    #[test]
    fn what_two_sets_of_nodes_do_not_share_is_found() {
        for seed in 0..2_000 {
            let rng = &mut Rng::new(seed);
            // Few among many are a list.
            let bound = [70, 200, 1 << 12][rng.below(3)];
            let some = |rng: &mut Rng, bound: usize| -> Vec<u32> {
                (0..[0, 1, 5, 60, 150][rng.below(5)]).map(|_| rng.below(bound) as u32).collect()
            };
            let old = some(rng, bound);
            // Close to it, or not at all; and there may be further constants by now.
            let later = bound + [0, 0, 1, 130][rng.below(4)];
            let mut new = if rng.below(4) == 0 { some(rng, later) } else { old.clone() };
            for _ in 0..rng.below(4) {
                new.push(rng.below(later) as u32);
                new.swap_remove(rng.below(new.len()));
            }
            let set = |numbers: &[u32]| numbers.iter().copied().collect::<BTreeSet<u32>>();
            let nodes = [Nodes::of_some(old.clone(), bound), Nodes::of_some(new.clone(), later)];
            let (old, new) = (set(&old), set(&new));
            for (nodes, set) in nodes.iter().zip([&old, &new]) {
                let mut all = Vec::new();
                nodes.each(|x| all.push(x));
                assert!(nodes.len() == set.len() && all.iter().eq(set), "seed {seed}: {nodes:?}, {set:?}");
                assert!((0..later as u32 + 70).all(|x| nodes.contains(x) == set.contains(&x)), "seed {seed}");
            }
            let of = |a: &BTreeSet<u32>, b: &BTreeSet<u32>| a.difference(b).copied().collect::<Vec<_>>();
            let expected = (of(&old, &new), of(&new, &old));
            let n = expected.0.len() + expected.1.len();
            assert_eq!(Nodes::apart(&nodes[0], &nodes[1], n), Some(expected), "seed {seed}");
            assert!(n == 0 || Nodes::apart(&nodes[0], &nodes[1], n - 1).is_none(), "seed {seed}");
        }
    }

    /// Steps and beginnings come and go, some derived twice; what is told turns the rows before into those after.
    #[test]
    fn every_key_reaches_what_a_search_finds() {
        for seed in 0..300 {
            let rng = &mut Rng::new(seed);
            let bound = [3, 9, 40, 150][rng.below(4)];
            let (mut walk, mut steps, mut base) = (Walk::default(), Vec::new(), Vec::new());
            let mut rows: BTreeSet<(u32, u32)> = BTreeSet::new();
            for turn in 0..30 {
                let many = if turn == 0 { 2 * bound } else { rng.below(4) };
                for _ in 0..many {
                    let mut pair = || (rng.below(bound) as u32, rng.below(bound) as u32);
                    let (y, z) = pair();
                    let (k, x) = pair();
                    let dense = rng.below(3);
                    if rng.below(5) < if turn == 0 { 4 } else { 2 } {
                        steps.push((y, z));
                        walk.step_changes.push((y, z, true));
                    } else if !steps.is_empty() {
                        let (y, z) = steps.swap_remove(rng.below(steps.len()));
                        walk.step_changes.push((y, z, false));
                    }
                    if rng.below(3) > dense {
                        base.push((k, x));
                        walk.base_changes.push((k, x, true));
                    } else if !base.is_empty() && dense == 2 {
                        let (k, x) = base.swap_remove(rng.below(base.len()));
                        walk.base_changes.push((k, x, false));
                    }
                }
                let mut told = Changes { by_key: rng.below(2) == 0, ..Changes::default() };
                walk.settle(bound, u64::MAX, &mut 0, Some(&mut told)).expect("no limit");
                let mut by_key = Vec::new();
                for (key, nodes) in &told.gone {
                    assert!(rows.iter().filter(|(k, _)| k == key).all(|(_, x)| nodes.contains(*x)));
                    by_key.extend(rows.iter().filter(|(k, _)| k == key).map(|(k, x)| (*k, *x, false)));
                }
                for key in &told.fresh {
                    assert!(rows.iter().all(|(k, _)| k != key), "seed {seed}");
                    walk.each(Some(*key), None, &mut |k, x| by_key.push((k, x, true)));
                }
                let mut expected: BTreeSet<(u32, u32)> = base.iter().copied().collect();
                loop {
                    let more: Vec<(u32, u32)> = expected
                        .iter()
                        .flat_map(|(k, y)| steps.iter().filter(move |s| s.0 == *y).map(|s| (*k, s.1)))
                        .filter(|row| !expected.contains(row))
                        .collect();
                    if more.is_empty() {
                        break;
                    }
                    expected.extend(more);
                }
                for (k, x, comes) in told.rows.into_iter().chain(by_key) {
                    assert!(if comes { rows.insert((k, x)) } else { rows.remove(&(k, x)) }, "seed {seed}");
                }
                assert_eq!(rows, expected, "what is told: seed {seed}, turn {turn}");
                let mut there = BTreeSet::new();
                walk.each(None, None, &mut |k, x| assert!(there.insert((k, x))));
                assert_eq!((there, walk.rows()), (expected, rows.len()), "seed {seed}, turn {turn}");
            }
        }
    }
}
