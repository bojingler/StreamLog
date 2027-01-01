//! Recursions by indices and a set of the rows that are held (`docs/implementation/device-contract.md`, *Recursions of any form*).
//!
//! A join of two relations gives every row that a rule derives, and most of them are there already: a points-to analysis derives each row some
//! hundred times. Here no derived row is kept that is not new. The last round's rows of one atom are gone through, the other atoms are looked up by
//! what is bound, and each head row is asked for in the set of its predicate. So the memory follows the rows that there are, not the ways to them.
//!
//! The constants are numbered in their order, and a row is one number: the bits of its columns side by side, the first one on top. New rows that
//! differ in the last column alone, which their rule only passes on to the head, share one search; and rows of the head that differ in the last
//! column alone share one look into the set.

use crate::device::{EQ, LE, LT, NE};
use crate::lists::{self, Block};
use std::ops::Range;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::{Mutex, PoisonError};
use streamlog_core::threads::{at_once, parts_for, uneven_parts_for};

/// The most columns of a predicate of such a component, and of what its rules read.
pub const COLUMNS: usize = 4;

/// The predicate of an atom: of the component, or complete.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Of {
    Own(usize),
    Fixed(usize),
}

/// An argument: the number of a constant, or a variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arg {
    Is(u32),
    Var(usize),
}

#[derive(Clone, Debug)]
pub struct Atom {
    pub of: Of,
    pub args: Vec<Arg>,
    /// No row fits. All its variables stand in other atoms, and it is of a complete predicate.
    pub negated: bool,
}

/// A side of a test: a variable, or a code, which need not be that of a constant.
#[derive(Clone, Copy, Debug)]
pub enum Side {
    Var(usize),
    Code(u32),
}

#[derive(Clone, Copy, Debug)]
pub struct Test {
    /// `LT`, `LE`, `EQ` or `NE`.
    pub op: u32,
    pub left: Side,
    pub right: Side,
}

/// A recursive rule. Each variable of its head and of its tests stands in an atom that is not negated.
#[derive(Clone, Debug)]
pub struct Rule {
    pub head: usize,
    pub slots: Vec<Arg>,
    pub atoms: Vec<Atom>,
    pub tests: Vec<Test>,
}

/// The rows of a relation, one after the other, as numbers of constants.
#[derive(Clone, Debug, Default)]
pub struct Rows {
    pub columns: usize,
    pub data: Vec<u32>,
}

impl Rows {
    fn count(&self) -> usize {
        self.data.len() / self.columns
    }

    fn each(&self) -> impl Iterator<Item = &[u32]> {
        self.data.chunks_exact(self.columns)
    }
}

/// A component between two rounds, as the joins leave it.
#[derive(Clone, Debug, Default)]
pub struct Given {
    /// The codes of the numbers, ascending.
    pub constants: Vec<u32>,
    pub rules: Vec<Rule>,
    /// The complete relations.
    pub fixed: Vec<Rows>,
    /// The rows of each predicate, and those of them that the last round added.
    pub all: Vec<Rows>,
    pub new: Vec<Rows>,
    /// So many predicates at the end are complete relations whose rows take the part of new ones in one round, and are in `new` alone. They are no heads, and no other atom reads them.
    pub passing: usize,
    /// Whether to look first if this pays against joins, by some of the new rows.
    pub doubtful: bool,
}

/// What a round added to each predicate, and how many head rows its rules derived.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Round {
    pub added: Vec<usize>,
    pub inferences: u64,
}

/// A row as one number.
trait Key: Copy + Ord + Send + Sync {
    /// No row.
    const NONE: Self;
    /// With the value of one more column behind the others.
    fn with(self, value: u32, bits: u32) -> Self;
    fn nothing() -> Self;
    /// The value of the column that has so many bits behind it.
    fn value(self, shift: u32, bits: u32) -> u32;
    fn plus(self, value: u32, shift: u32) -> Self;
    /// The columns before the last one.
    fn before(self, bits: u32) -> Self;
    fn hash(self) -> u64;
}

/// A number that spreads what differs in few bits over all of them.
const SPREAD: u64 = 0x9E37_79B9_7F4A_7C15;

impl Key for u64 {
    const NONE: u64 = u64::MAX;

    fn with(self, value: u32, bits: u32) -> u64 {
        self << bits | u64::from(value)
    }

    fn nothing() -> u64 {
        0
    }

    fn value(self, shift: u32, bits: u32) -> u32 {
        (self >> shift) as u32 & (u32::MAX >> (32 - bits))
    }

    fn plus(self, value: u32, shift: u32) -> u64 {
        self | u64::from(value) << shift
    }

    fn before(self, bits: u32) -> u64 {
        self >> bits
    }

    fn hash(self) -> u64 {
        let h = (self ^ self >> 32).wrapping_mul(SPREAD);
        h ^ h >> 29
    }
}

impl Key for u128 {
    const NONE: u128 = u128::MAX;

    fn with(self, value: u32, bits: u32) -> u128 {
        self << bits | u128::from(value)
    }

    fn nothing() -> u128 {
        0
    }

    fn value(self, shift: u32, bits: u32) -> u32 {
        (self >> shift) as u32 & (u32::MAX >> (32 - bits))
    }

    fn plus(self, value: u32, shift: u32) -> u128 {
        self | u128::from(value) << shift
    }

    fn before(self, bits: u32) -> u128 {
        self >> bits
    }

    fn hash(self) -> u64 {
        Key::hash((self as u64).wrapping_mul(SPREAD) ^ (self >> 64) as u64)
    }
}

/// How many bits the numbers of so many constants have.
fn bits(n: usize) -> u32 {
    (usize::BITS - n.saturating_sub(1).leading_zeros()).max(1)
}

/// Whether rows of so many columns fit into 64 bits, with one to spare.
fn fits(columns: usize, n: usize) -> bool {
    columns as u32 * bits(n) < u64::BITS
}

/// Goes on with the component until a round adds nothing, and tells each round. The rows of each predicate, ascending: a column of zeros, and those of
/// its constants, one after the other. `Err` as soon as a predicate has more rows than `limit` or than there is room for: more than so many.
///
/// This is no function of the device, so that there is one of it in a program, and not one for each device.
pub fn evaluate(
    given: Given,
    limit: usize,
    room: &dyn Fn() -> Option<usize>,
    told: &mut dyn FnMut(Round),
) -> Result<Option<Vec<Vec<u32>>>, usize> {
    let widest = given.all.iter().chain(&given.fixed).map(|rows| rows.columns).max().unwrap_or(1);
    match fits(widest, given.constants.len()) {
        true => evaluated::<u64>(given, limit, room, told),
        false => evaluated::<u128>(given, limit, room, told),
    }
}

fn evaluated<K: Key>(
    given: Given,
    limit: usize,
    room: &dyn Fn() -> Option<usize>,
    told: &mut dyn FnMut(Round),
) -> Result<Option<Vec<Vec<u32>>>, usize> {
    if given.doubtful && !pays::<K>(&given) {
        return Ok(None);
    }
    let mut component = Lookups::<K>::new(given);
    // A row stands in its set, which is at most half full, twice while that grows, and in some indices.
    let bytes = 8 * size_of::<K>() + 32;
    // The places in a table are numbers of 32 bits, with a column of zeros before the others.
    let most =
        limit.min(u32::MAX as usize / (1 + COLUMNS)).min(room().map_or(usize::MAX, |left| left / bytes));
    component.run(most, told).map_err(|()| most)?;
    Ok(Some(component.tables()))
}

impl Rows {
    /// The rows that have one of the constants that are of use in one of these columns.
    fn met(&self, marks: &Marks) -> Rows {
        let met = |row: &&[u32]| marks.iter().any(|(j, marked)| marked[row[*j] as usize]);
        let size = self.count().div_ceil(parts_for(self.data.len())).max(1) * self.columns;
        let part = |some: &[u32]| {
            some.chunks_exact(self.columns).filter(met).flatten().copied().collect::<Vec<u32>>()
        };
        Rows { columns: self.columns, data: at_once(self.data.chunks(size), part).concat() }
    }
}

/// How many beginnings of the new rows tell whether the indices pay, and how often each row has to be derived for that.
const SAMPLE: usize = 256;
const OFTEN: f64 = 4.0;

/// For some columns of a relation the constants that its rows may have there, to be of use.
type Marks = Vec<(usize, Vec<bool>)>;

/// Whether the rules, none of which is recursive, derive most rows several times, so that this takes less time than joins: a guess from some of the rows that take the part
/// of new ones. Of the other relations only what these can meet is looked at.
fn pays<K: Key>(given: &Given) -> bool {
    let heads = given.all.len() - given.passing;
    let mut some =
        Given { constants: given.constants.clone(), rules: given.rules.clone(), ..Given::default() };
    (some.all, some.passing) = (given.all.clone(), given.passing);
    let mut scale = 1f64;
    for (p, new) in given.new.iter().enumerate() {
        // Rows that come several times have the same value in each place of the head. So all rows are looked at that have some of the values that go to one: with
        // some of the rows alone, those that the others lead to again would seem to come once.
        if let Some(j) = by_head(given, p).filter(|_| p >= heads) {
            let mut marked = vec![false; given.constants.len()];
            new.each().for_each(|row| marked[row[j] as usize] = true);
            let there: Vec<usize> = (0..marked.len()).filter(|i| marked[*i]).collect();
            let count = SAMPLE.min(there.len().div_ceil(8));
            marked.fill(false);
            (0..count).for_each(|k| marked[there[k * there.len() / count]] = true);
            let rows = new.met(&vec![(j, marked)]);
            scale = scale.max(new.count() as f64 / rows.count().max(1) as f64);
            some.new.push(rows);
            continue;
        }
        let (begins, columns) = (begins(new), new.columns);
        let all = begins.len() - 1;
        if p < heads || all <= SAMPLE {
            some.new.push(new.clone());
            continue;
        }
        scale = scale.max(all as f64 / SAMPLE as f64);
        let each = (0..SAMPLE).map(|k| k * all / SAMPLE);
        let rows = each.flat_map(|k| &new.data[begins[k] * columns..begins[k + 1] * columns]);
        some.new.push(Rows { columns, data: rows.copied().collect() });
    }
    // Unless an atom has no variable in common with the first one of its rule.
    let mut marks: Vec<Option<Marks>> = vec![Some(Vec::new()); given.fixed.len()];
    for rule in &given.rules {
        let passes = |atom: &&Atom| matches!(atom.of, Of::Own(_));
        let Some(first) = rule.atoms.iter().find(passes) else { return false };
        let Of::Own(p) = first.of else { return false };
        for atom in &rule.atoms {
            let Of::Fixed(e) = atom.of else { continue };
            let common =
                |arg: &Arg| matches!(arg, Arg::Var(_)).then(|| first.args.iter().position(|a| a == arg))?;
            let shared = atom.args.iter().enumerate().find_map(|(j, arg)| Some((j, common(arg)?)));
            let Some((j, k)) = shared.filter(|_| !atom.negated) else {
                marks[e] = None;
                continue;
            };
            let Some(marks) = &mut marks[e] else { continue };
            let at = marks.iter().position(|(column, _)| *column == j).unwrap_or(marks.len());
            if at == marks.len() {
                marks.push((j, vec![false; given.constants.len()]));
            }
            some.new[p].each().for_each(|row| marks[at].1[row[k] as usize] = true);
        }
    }
    some.fixed = (given.fixed.iter().zip(&marks))
        .map(|(rows, marks)| marks.as_ref().map_or_else(|| rows.clone(), |marks| rows.met(marks)))
        .collect();
    let some = Lookups::<K>::new(some);
    let Ok((fresh, inferences, _)) = some.derived(usize::MAX) else { return false };
    // A head has no more rows than its constants allow, however many the sample would lead to.
    let rows = fresh.iter().zip(&some.own).map(|(parts, own)| {
        let found: usize = parts.iter().map(|part| part.count).sum();
        (found as f64 * scale).min((some.constants.len() as f64).powi(own.columns as i32))
    });
    inferences as f64 * scale >= OFTEN * rows.sum::<f64>()
}

/// The column of this relation, whose rows take the part of new ones, that gives the head a value before its last one: the first such, if there is one.
fn by_head(given: &Given, p: usize) -> Option<usize> {
    let mut read = given.rules.iter().flat_map(|rule| rule.atoms.iter().map(move |atom| (rule, atom)));
    let (rule, atom) = read.find(|(_, atom)| atom.of == Of::Own(p))?;
    let begins = &rule.slots[..rule.slots.len() - 1];
    let mut places = begins.iter().filter(|slot| matches!(slot, Arg::Var(_)));
    places.find_map(|slot| atom.args.iter().position(|arg| arg == slot))
}

/// A set of keys, each with a number: open addressing, at most half full.
struct Table<K> {
    keys: Vec<K>,
    /// Empty if nobody wants the numbers.
    places: Vec<u32>,
    count: usize,
}

impl<K: Key> Table<K> {
    fn new() -> Table<K> {
        Table { keys: Vec::new(), places: Vec::new(), count: 0 }
    }

    /// Where the key stands, or where it would.
    fn slot(&self, key: K) -> usize {
        let mask = self.keys.len() - 1;
        let mut at = key.hash() as usize & mask;
        while self.keys[at] != key && self.keys[at] != K::NONE {
            at = (at + 1) & mask;
        }
        at
    }

    fn has(&self, key: K) -> bool {
        self.count > 0 && self.keys[self.slot(key)] == key
    }

    fn place(&self, key: K) -> Option<usize> {
        let at = (self.count > 0).then(|| self.slot(key)).filter(|at| self.keys[*at] == key)?;
        Some(self.places[at] as usize)
    }

    fn room_for(&mut self, more: usize) {
        let size = (2 * (self.count + more)).next_power_of_two().max(8);
        if size <= self.keys.len() {
            return;
        }
        let keys = std::mem::replace(&mut self.keys, vec![K::NONE; size]);
        let numbered = !self.places.is_empty();
        let places = std::mem::take(&mut self.places);
        if numbered {
            self.places = vec![0; size];
        }
        for (i, key) in keys.into_iter().enumerate().filter(|(_, key)| *key != K::NONE) {
            let at = self.slot(key);
            self.keys[at] = key;
            if numbered {
                self.places[at] = places[i];
            }
        }
    }

    /// Whether it was not there.
    fn insert(&mut self, key: K) -> bool {
        self.room_for(1);
        let at = self.slot(key);
        let new = self.keys[at] != key;
        self.keys[at] = key;
        self.count += usize::from(new);
        new
    }

    fn numbered_each(&self) -> impl Iterator<Item = (K, usize)> {
        let each = self.keys.iter().zip(&self.places).filter(|(key, _)| **key != K::NONE);
        each.map(|(key, place)| (*key, *place as usize))
    }

    /// Its number: that of the keys before it, if it was not there.
    fn numbered(&mut self, key: K) -> usize {
        self.room_for(1);
        self.places.resize(self.keys.len(), 0);
        let at = self.slot(key);
        if self.keys[at] != key {
            (self.keys[at], self.places[at]) = (key, self.count as u32);
            self.count += 1;
        }
        self.places[at] as usize
    }

    fn each(&self) -> impl Iterator<Item = K> {
        self.keys.iter().copied().filter(|key| *key != K::NONE)
    }
}

/// So many values stand in a group itself.
const FEW: usize = 5;

/// The values that the last column has behind the same others: where they stand in the store of [`Groups`], if they are more than a few.
#[derive(Clone, Copy)]
enum Group {
    Few(u32, [u32; FEW]),
    /// How many there are, in a table of so many places.
    Some {
        count: u32,
        at: usize,
        places: u32,
    },
    /// Bits in so many words, as soon as they take no more room.
    Many {
        at: usize,
        words: u32,
    },
}

/// The values of a group: as they come, by open addressing in a table that is at most half full, or as bits.
#[derive(Clone, Copy)]
enum Values<'a> {
    Few(&'a [u32]),
    Some(&'a [u32]),
    Many(&'a [u32]),
}

/// No value of a group.
const FREE: u32 = u32::MAX;

/// Where a value stands in a table of a group, or where it would.
fn slot(slots: &[u32], value: u32) -> usize {
    let mask = slots.len() - 1;
    let mut at = (u64::from(value).wrapping_mul(SPREAD) >> 40) as usize & mask;
    while slots[at] != value && slots[at] != FREE {
        at = (at + 1) & mask;
    }
    at
}

impl<'a> Values<'a> {
    fn has(self, value: u32) -> bool {
        match self {
            Values::Few(values) => values.contains(&value),
            Values::Some(slots) => slots[slot(slots, value)] == value,
            Values::Many(bits) => bits[value as usize / 32] >> (value % 32) & 1 == 1,
        }
    }

    /// Tells those of the values that it does not have.
    #[inline]
    fn lacks(self, values: &[u32], mut told: impl FnMut(u32)) {
        match self {
            Values::Many(bits) => {
                for value in values {
                    if bits[*value as usize / 32] >> (value % 32) & 1 == 0 {
                        told(*value);
                    }
                }
            }
            _ => values.iter().filter(|value| !self.has(**value)).for_each(|value| told(*value)),
        }
    }

    fn each(self) -> impl Iterator<Item = u32> + 'a {
        let (some, many): (&[u32], &[u32]) = match self {
            Values::Few(values) | Values::Some(values) => (values, &[]),
            Values::Many(bits) => (&[], bits),
        };
        let in_word = |(i, word): (usize, &u32)| {
            let mut left = *word;
            std::iter::from_fn(move || {
                let bit = (left != 0).then(|| left.trailing_zeros())?;
                left &= left - 1;
                Some(32 * i as u32 + bit)
            })
        };
        let some = some.iter().filter(|value| **value != FREE);
        some.copied().chain(many.iter().enumerate().flat_map(in_word))
    }
}

/// Groups with one store for all that are more than a few values, as [`crate::lists`] have one, and for the same reason.
#[derive(Default)]
struct Groups {
    groups: Vec<Group>,
    store: Vec<u32>,
    /// The tables that groups have outgrown, by the logarithm of their places.
    free: Vec<Vec<usize>>,
}

impl Groups {
    fn values(&self, i: usize) -> Values<'_> {
        match &self.groups[i] {
            Group::Few(count, values) => Values::Few(&values[..*count as usize]),
            Group::Some { at, places, .. } => Values::Some(&self.store[*at..at + *places as usize]),
            Group::Many { at, words } => Values::Many(&self.store[*at..at + *words as usize]),
        }
    }

    /// Enters a value that the group does not have, of `n` that there may be.
    fn enter(&mut self, i: usize, value: u32, n: usize) {
        match &mut self.groups[i] {
            Group::Few(count, values) if (*count as usize) < FEW => {
                values[*count as usize] = value;
                *count += 1;
            }
            Group::Some { count, at, places } if 2 * *count < *places => {
                let slots = &mut self.store[*at..*at + *places as usize];
                let free = slot(slots, value);
                slots[free] = value;
                *count += 1;
            }
            Group::Many { at, .. } => self.store[*at + value as usize / 32] |= 1 << (value % 32),
            _ => {
                let outgrown = self.groups[i];
                let all: Vec<u32> = self.values(i).each().chain([value]).collect();
                let places = match outgrown {
                    Group::Some { places, .. } => 2 * places as usize,
                    _ => (2 * FEW).next_power_of_two(),
                };
                self.groups[i] = if 32 * places >= n {
                    let (at, words) = (self.store.len(), n.div_ceil(32));
                    self.store.resize(at + words, 0);
                    Group::Many { at, words: words as u32 }
                } else {
                    Group::Some { count: 0, at: self.table(places), places: places as u32 }
                };
                if let Group::Some { at, places, .. } = outgrown {
                    self.free[places.trailing_zeros() as usize].push(at);
                }
                all.into_iter().for_each(|value| self.enter(i, value, n));
            }
        }
    }

    /// An empty table of so many places, a power of two.
    fn table(&mut self, places: usize) -> usize {
        let size = places.trailing_zeros() as usize;
        self.free.resize(self.free.len().max(size + 1), Vec::new());
        if let Some(at) = self.free[size].pop() {
            self.store[at..at + places].fill(FREE);
            return at;
        }
        let at = self.store.len();
        self.store.resize(at + places, FREE);
        at
    }
}

/// Some of the rows of a predicate, by all columns but the last.
struct Held<K> {
    places: Table<K>,
    groups: Groups,
    rows: usize,
}

impl<K: Key> Held<K> {
    fn new() -> Held<K> {
        Held { places: Table::new(), groups: Groups::default(), rows: 0 }
    }

    fn group(&self, before: K) -> Option<Values<'_>> {
        self.places.place(before).map(|place| self.groups.values(place))
    }

    /// Enters a row that is not there.
    fn enter(&mut self, row: K, bits: u32, n: usize) {
        let place = self.places.numbered(row.before(bits));
        if place == self.groups.groups.len() {
            self.groups.groups.push(Group::Few(0, [0; FEW]));
        }
        self.groups.enter(place, row.value(0, bits), n);
        self.rows += 1;
    }

    fn each(&self, bits: u32) -> impl Iterator<Item = K> {
        self.places.numbered_each().flat_map(move |(before, place)| {
            self.groups.values(place).each().map(move |value| before.with(value, bits))
        })
    }
}

/// The parts of an index by several columns.
const PARTS: usize = 64;

/// The part of a key, by other bits of its hash than its place in a table.
fn part<K: Key>(key: K, parts: usize) -> usize {
    (key.hash() >> 48) as usize & (parts - 1)
}

/// The rows of a relation by some of their columns: what the others have, one row after the other.
struct Index<K> {
    of: Of,
    /// The columns looked up by, ascending, and the others.
    key: Vec<usize>,
    rest: Vec<usize>,
    lists: Lists<K>,
}

enum Lists<K> {
    /// By the number of the one constant, of a complete relation: where the values of each begin.
    Packed {
        starts: Vec<usize>,
        data: Vec<u32>,
    },
    /// The same of a relation that grows.
    One(lists::Lists),
    Several(Vec<(Table<K>, Block)>),
}

/// Which part each row is for, so that nobody who fills some of them has to work that out for all rows.
fn parts_of(rows: &Rows, part: impl Fn(&[u32]) -> usize + Sync) -> Vec<u16> {
    let size = rows.count().div_ceil(parts_for(rows.data.len())).max(1) * rows.columns;
    let which =
        |some: &[u32]| -> Vec<u16> { some.chunks_exact(rows.columns).map(|row| part(row) as u16).collect() };
    at_once(rows.data.chunks(size), which).concat()
}

impl<K: Key> Index<K> {
    fn new(n: usize, of: Of, columns: usize, key: &[usize]) -> Index<K> {
        let lists = match key {
            [_] => Lists::One(lists::Lists::empty(n)),
            _ => Lists::Several((0..PARTS).map(|_| (Table::new(), Block::default())).collect()),
        };
        let rest = (0..columns).filter(|j| !key.contains(j)).collect();
        Index { of, key: key.to_vec(), rest, lists }
    }

    /// The rows of a complete relation by one of its columns, of whose constants each stands in so many of them.
    fn packed(of: Of, rows: &Rows, key: usize, counts: &[u32]) -> Index<K> {
        let rest: Vec<usize> = (0..rows.columns).filter(|j| *j != key).collect();
        let mut starts = Vec::with_capacity(counts.len() + 1);
        starts.push(0);
        for count in counts {
            starts.push(starts[starts.len() - 1] + rest.len() * *count as usize);
        }
        // Each thread fills the lists of a stretch of the constants.
        let mut data = vec![0; starts[counts.len()]];
        let size = counts.len().div_ceil(parts_for(rows.data.len())).max(1);
        let mut left = &mut data[..];
        let stretches: Vec<(usize, &mut [u32])> = (0..counts.len().div_ceil(size))
            .map(|k| {
                let (from, to) = (k * size, counts.len().min((k + 1) * size));
                let (mine, others) = std::mem::take(&mut left).split_at_mut(starts[to] - starts[from]);
                left = others;
                (from, mine)
            })
            .collect();
        at_once(stretches, |(from, mine)| {
            let to = counts.len().min(from + size);
            let mut next: Vec<usize> = starts[from..to].iter().map(|start| start - starts[from]).collect();
            for row in rows.each() {
                if let Some(at) = (row[key] as usize).checked_sub(from).and_then(|i| next.get_mut(i)) {
                    rest.iter().zip(&mut mine[*at..]).for_each(|(j, to)| *to = row[*j]);
                    *at += rest.len();
                }
            }
        });
        Index { of, key: vec![key], rest, lists: Lists::Packed { starts, data } }
    }

    fn list(&self, key: impl Iterator<Item = u32>, bits: u32) -> &[u32] {
        let one = |key: &mut dyn Iterator<Item = u32>| key.next().expect("the one column") as usize;
        let mut key = key;
        match &self.lists {
            Lists::Packed { starts, data } => {
                let at = one(&mut key);
                &data[starts[at]..starts[at + 1]]
            }
            Lists::One(lists) => lists.get(one(&mut key)),
            Lists::Several(parts) => {
                let key = key.fold(K::nothing(), |key, value| key.with(value, bits));
                let (places, lists) = &parts[part(key, PARTS)];
                places.place(key).map_or(&[], |place| lists.get(place))
            }
        }
    }

    /// Enters further rows.
    fn enter(&mut self, rows: &Rows, bits: u32) {
        let Index { key, rest, lists, .. } = self;
        let threads = parts_for(rows.data.len());
        match lists {
            Lists::Packed { .. } => unreachable!("a complete relation"),
            Lists::One(lists) => {
                let (in_each, key) = (lists.in_each_block(), key[0]);
                let some = lists.blocks.len().div_ceil(threads).max(1);
                at_once(lists.blocks.chunks_mut(some).enumerate(), |(part, blocks)| {
                    let least = part * some * in_each;
                    for row in rows.each() {
                        let Some(i) = (row[key] as usize).checked_sub(least) else { continue };
                        if let Some(block) = blocks.get_mut(i / in_each) {
                            block.extend(i % in_each, rest.iter().map(|j| row[*j]));
                        }
                    }
                });
            }
            Lists::Several(parts) => {
                let of = |row: &[u32]| key.iter().fold(K::nothing(), |key, j| key.with(row[*j], bits));
                let which = parts_of(rows, |row| part(of(row), PARTS));
                let some = parts.len().div_ceil(threads);
                at_once(parts.chunks_mut(some).enumerate(), |(block, parts)| {
                    let mine = (block * some) as u16..(block * some + parts.len()) as u16;
                    for (row, _) in rows.each().zip(&which).filter(|(_, part)| mine.contains(part)) {
                        let key = of(row);
                        let (places, lists) = &mut parts[part(key, PARTS) - block * some];
                        let (place, values) = (places.numbered(key), rest.iter().map(|j| row[*j]));
                        if place == lists.len() {
                            lists.add(values);
                        } else {
                            lists.extend(place, values);
                        }
                    }
                });
            }
        }
    }
}

/// What a column of a row that was met says.
#[derive(Clone, Copy, Debug)]
enum Meet {
    Is(u32),
    /// As the variable, which has its value.
    Same(usize),
    Bind(usize),
}

/// An atom that is looked up.
struct Look {
    /// The values looked up by.
    key: Vec<Arg>,
    from: From,
    /// The columns of each row found, and the tests that can be made then: none if only a question is asked, which gives no variable a value.
    meets: Vec<Meet>,
    tests: Vec<Test>,
}

enum From {
    Index(usize),
    /// All its columns have a value: whether there is such a row, or that there is none.
    Held {
        of: Of,
        negated: bool,
    },
}

/// A rule with the atom that reads the last round's rows.
struct Plan {
    head: usize,
    slots: Vec<Arg>,
    variables: usize,
    first: usize,
    meets: Vec<Meet>,
    tests: Vec<Test>,
    looks: Vec<Look>,
    /// If the last atom gives one variable and nothing is asked of it: how many bits stand behind each place that it has in the head.
    last: Option<Vec<u32>>,
    /// If the last column of the first atom has a variable that only the head has besides: the same. Its values are gone through at the end.
    tail: Option<Vec<u32>>,
}

/// How large a relation is, for an order of the atoms.
struct Size {
    rows: usize,
    /// How many rows each constant has in each column, and the sum of the squares of these numbers.
    counts: Vec<Vec<u32>>,
    squares: Vec<u64>,
}

impl Size {
    fn new(columns: usize, n: usize) -> Size {
        Size { rows: 0, counts: vec![vec![0; n]; columns], squares: vec![0; columns] }
    }

    fn enter(&mut self, rows: &Rows) {
        self.rows += rows.count();
        let mut columns: Vec<_> = self.counts.iter_mut().zip(&mut self.squares).enumerate().collect();
        let threads = parts_for(rows.data.len()).min(columns.len());
        at_once(columns.chunks_mut(rows.columns.div_ceil(threads)), |columns| {
            for (j, (counts, squares)) in columns {
                for row in rows.each() {
                    let count = &mut counts[row[*j] as usize];
                    **squares += 2 * u64::from(*count) + 1;
                    *count += 1;
                }
            }
        });
    }

    /// About how many rows a look by these columns finds, if they have nothing to do with each other. What stands in many rows is also looked up
    /// often: a constant counts as often as it is there.
    fn found_by(&self, key: &[usize]) -> f64 {
        let rows = self.rows.max(1) as f64;
        key.iter().fold(self.rows as f64, |found, j| found * self.squares[*j] as f64 / (rows * rows))
    }
}

struct Own<K> {
    columns: usize,
    /// All rows, in parts.
    held: Vec<Held<K>>,
    /// Those of the last round: what has the same values in all columns but the last stands together, and begins at these rows.
    new: Rows,
    begins: Vec<usize>,
}

impl<K: Key> Own<K> {
    fn group(&self, before: K) -> Option<Values<'_>> {
        self.held[part(before, self.held.len())].group(before)
    }

    fn has(&self, row: K, bits: u32) -> bool {
        self.group(row.before(bits)).is_some_and(|group| group.has(row.value(0, bits)))
    }
}

/// The rows where another beginning begins, and their number.
fn begins(rows: &Rows) -> Vec<usize> {
    let before = |i: usize| &rows.data[i * rows.columns..(i + 1) * rows.columns - 1];
    let count = rows.count();
    (0..count).filter(|i| *i == 0 || before(*i) != before(i - 1)).chain([count]).collect()
}

/// How many new rows a round has found, and how many are enough to know that there are too many.
struct Found {
    rows: AtomicUsize,
    most: usize,
}

/// A component between two rounds.
struct Lookups<K> {
    bits: u32,
    constants: Vec<u32>,
    rules: Vec<Rule>,
    own: Vec<Own<K>>,
    /// The complete relations, and the set of the rows of each that is asked for whole.
    fixed: Vec<Rows>,
    whole: Vec<Option<Table<K>>>,
    /// Of the predicates of the component, and of the complete ones.
    sizes: (Vec<Size>, Vec<Size>),
    /// The rules in an order that fitted these sizes, and how many rows each predicate of the component had then.
    plans: Vec<Plan>,
    planned: Vec<usize>,
    indices: Vec<Index<K>>,
    /// How many rows were looked at for a new row in the last round.
    each: usize,
}

fn packed<K: Key>(row: &[u32], bits: u32) -> K {
    row.iter().fold(K::nothing(), |key, value| key.with(*value, bits))
}

/// What the columns of a packed row say.
fn values<K: Key>(row: K, columns: usize, bits: u32) -> impl Iterator<Item = u32> {
    (0..columns as u32).rev().map(move |j| row.value(j * bits, bits))
}

/// How many times as many rows of a predicate are another occasion to order the atoms.
const GROWN: usize = 4;

/// How many rows wait for the same part of a set.
const WAITING: usize = if cfg!(small_pieces) { 3 } else { 256 };

/// The head rows that a thread has derived.
struct Out<'r, K> {
    own: &'r Own<K>,
    bits: u32,
    fresh: &'r [Mutex<Table<K>>],
    waiting: Vec<Vec<K>>,
    found: &'r Found,
    inferences: u64,
    /// The rows that were looked at, found or not.
    looked: u64,
}

impl<K: Key> Out<'_, K> {
    /// A head row, which may be there.
    fn offer(&mut self, row: K) {
        if !self.own.has(row, self.bits) {
            self.push(row);
        }
    }

    /// Head rows with these values in the last column, which is zero in `row`.
    fn offer_all(&mut self, row: K, values: &[u32]) {
        self.looked += values.len() as u64 / 4;
        match self.own.group(row.before(self.bits)) {
            Some(group) => group.lacks(values, |value| self.push(row.plus(value, 0))),
            None => values.iter().for_each(|value| self.push(row.plus(*value, 0))),
        }
    }

    /// The same for values that stand in the places that have so many bits behind them.
    fn offer_each(&mut self, row: K, values: &[u32], shifts: &[u32]) {
        if *shifts == [0] {
            return self.offer_all(row, values);
        }
        self.looked += values.len() as u64;
        for value in values {
            self.offer(shifts.iter().fold(row, |row, shift| row.plus(*value, *shift)));
        }
    }

    /// A row that the predicate did not have when the round began.
    fn push(&mut self, row: K) {
        let part = part(row, self.fresh.len());
        self.waiting[part].push(row);
        if self.waiting[part].len() >= WAITING {
            self.enter(part);
        }
    }

    /// Enters what waits for a part.
    fn enter(&mut self, part: usize) {
        let waiting = &mut self.waiting[part];
        if !waiting.is_empty() {
            let mut fresh = self.fresh[part].lock().unwrap_or_else(PoisonError::into_inner);
            let new = waiting.drain(..).filter(|row| fresh.insert(*row)).count();
            drop(fresh);
            self.found.rows.fetch_add(new, Relaxed);
        }
    }
}

impl<K: Key> Lookups<K> {
    fn new(Given { constants, rules, fixed, all, new, .. }: Given) -> Lookups<K> {
        let (bits, n) = (bits(constants.len()), constants.len());
        let sized = |rows: &Rows| {
            let mut size = Size::new(rows.columns, n);
            size.enter(rows);
            size
        };
        let sizes = (all.iter().map(sized).collect(), fixed.iter().map(sized).collect());
        let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
        let parts = (4 * threads).next_power_of_two().clamp(16, 1024);
        let own = all.iter().zip(new).map(|(all, new)| {
            let mut held: Vec<Held<K>> = (0..parts).map(|_| Held::new()).collect();
            let which = parts_of(all, |row| part::<K>(packed(&row[..row.len() - 1], bits), parts));
            let some = parts.div_ceil(parts_for(all.data.len()));
            at_once(held.chunks_mut(some).enumerate(), |(block, held)| {
                let mine = (block * some) as u16..(block * some + held.len()) as u16;
                for (row, part) in all.each().zip(&which).filter(|(_, part)| mine.contains(part)) {
                    held[*part as usize - block * some].enter(packed(row, bits), bits, n);
                }
            });
            Own { columns: new.columns, held, begins: begins(&new), new }
        });
        let own = own.collect();
        let whole = fixed.iter().map(|_| None).collect();
        let (plans, planned, indices) = (Vec::new(), Vec::new(), Vec::new());
        let mut lookups =
            Lookups { bits, constants, rules, own, fixed, whole, sizes, plans, planned, indices, each: 16 };
        lookups.plan();
        lookups
    }

    /// Orders the atoms of each rule by the sizes that the relations have now, and makes the indices for that.
    fn plan(&mut self) {
        let (bits, n) = (self.bits, self.constants.len());
        let size = |of: Of| match of {
            Of::Own(p) => &self.sizes.0[p],
            Of::Fixed(e) => &self.sizes.1[e],
        };
        let mut wanted: Vec<(Of, Vec<usize>)> = Vec::new();
        let each = self.rules.iter().flat_map(|rule| (0..rule.atoms.len()).map(move |i| (rule, i)));
        self.plans = each.filter_map(|(rule, i)| Plan::of(rule, i, &size, bits, &mut wanted)).collect();
        let mut there = std::mem::take(&mut self.indices);
        for (of, key) in wanted {
            if let Some(at) = there.iter().position(|index| index.of == of && index.key == key) {
                self.indices.push(there.swap_remove(at));
                continue;
            }
            if let (Of::Fixed(e), [key]) = (of, &key[..]) {
                self.indices.push(Index::packed(of, &self.fixed[e], *key, &size(of).counts[*key]));
                continue;
            }
            let mut index = Index::new(n, of, size(of).counts.len(), &key);
            match of {
                Of::Fixed(e) => index.enter(&self.fixed[e], bits),
                Of::Own(p) => {
                    let Own { columns, held, new, .. } = &self.own[p];
                    let rows = held.iter().flat_map(|part| part.each(bits));
                    if self.sizes.0[p].rows == new.count() {
                        index.enter(new, bits);
                    } else {
                        let data = rows.flat_map(|row| values(row, *columns, bits)).collect();
                        index.enter(&Rows { columns: *columns, data }, bits);
                    }
                }
            }
            self.indices.push(index);
        }
        let looks = self.plans.iter().flat_map(|plan| &plan.looks);
        for look in looks {
            if let From::Held { of: Of::Fixed(e), .. } = look.from {
                self.whole[e].get_or_insert_with(|| {
                    let mut held = Table::new();
                    for row in self.fixed[e].each() {
                        held.insert(packed(row, bits));
                    }
                    held
                });
            }
        }
        self.planned = self.sizes.0.iter().map(|size| size.rows).collect();
    }

    fn holds(&self, test: &Test, values: &[u32]) -> bool {
        let code = |side: &Side| match side {
            Side::Var(v) => self.constants[values[*v] as usize],
            Side::Code(code) => *code,
        };
        let (left, right) = (code(&test.left), code(&test.right));
        match test.op {
            LT => left < right,
            LE => left <= right,
            EQ => left == right,
            NE => left != right,
            _ => unreachable!("no test"),
        }
    }

    /// Whether the row fits; its variables have their values then.
    fn met(&self, row: &[u32], meets: &[Meet], tests: &[Test], values: &mut [u32]) -> bool {
        let fits = row.iter().zip(meets).all(|(value, meet)| match meet {
            Meet::Is(constant) => value == constant,
            Meet::Same(v) => value == &values[*v],
            Meet::Bind(v) => {
                values[*v] = *value;
                true
            }
        });
        fits && tests.iter().all(|test| self.holds(test, values))
    }

    /// The head rows for the values known, with each of the values that the last look has found and each of the tail.
    fn end(&self, plan: &Plan, last: Option<&[u32]>, tail: &[u32], values: &[u32], out: &mut Out<'_, K>) {
        let open = |v: usize| {
            let by = |atom: Option<&Meet>| matches!(atom, Some(Meet::Bind(w)) if *w == v);
            plan.tail.is_some() && by(plan.meets.last())
                || last.is_some() && by(plan.looks.last().and_then(|look| look.meets.first()))
        };
        let known = |arg: &Arg| match arg {
            Arg::Is(constant) => *constant,
            Arg::Var(v) if open(*v) => 0,
            Arg::Var(v) => values[*v],
        };
        let row = plan.slots.iter().fold(K::nothing(), |key, arg| key.with(known(arg), self.bits));
        let last = last.zip(plan.last.as_deref());
        let (inner, outer) = match (last, plan.tail.as_deref().map(|shifts| (tail, shifts))) {
            (None, None) => {
                (out.inferences, out.looked) = (out.inferences + 1, out.looked + 1);
                return out.offer(row);
            }
            (Some(one), None) | (None, Some(one)) => (one, None),
            // Within the same beginning, if one of them stands at the end.
            (Some(last), Some(tail)) if *tail.1 == [0] => (tail, Some(last)),
            (Some(last), Some(tail)) => (last, Some(tail)),
        };
        // What stands nowhere in the head gives the same row again.
        let each = |out: &mut Out<'_, K>, row: K| match inner.1.is_empty() {
            true if inner.0.is_empty() => {}
            true => out.offer(row),
            false => out.offer_each(row, inner.0, inner.1),
        };
        let Some((values, shifts)) = outer else {
            out.inferences += inner.0.len() as u64;
            return each(out, row);
        };
        out.inferences += inner.0.len() as u64 * values.len() as u64;
        for value in values.iter().take(if shifts.is_empty() { 1 } else { usize::MAX }) {
            each(out, shifts.iter().fold(row, |row, shift| row.plus(*value, *shift)));
        }
    }

    /// Goes on from the look `at` with the values so far.
    fn go(&self, plan: &Plan, at: usize, tail: &[u32], values: &mut [u32], out: &mut Out<'_, K>) {
        let value = |arg: &Arg, values: &[u32]| match arg {
            Arg::Is(constant) => *constant,
            Arg::Var(v) => values[*v],
        };
        let Some(look) = plan.looks.get(at) else {
            return self.end(plan, None, tail, values, out);
        };
        match look.from {
            From::Held { of, negated } => {
                out.looked += 1;
                let row =
                    look.key.iter().fold(K::nothing(), |key, arg| key.with(value(arg, values), self.bits));
                let there = match of {
                    Of::Own(p) => self.own[p].has(row, self.bits),
                    Of::Fixed(e) => self.whole[e].as_ref().is_some_and(|held| held.has(row)),
                };
                if there != negated {
                    self.go(plan, at + 1, tail, values, out);
                }
            }
            From::Index(i) => {
                let index = &self.indices[i];
                let list = index.list(look.key.iter().map(|arg| value(arg, values)), self.bits);
                out.looked += 1;
                // The values of the last variable go straight into the head.
                if plan.last.is_some() && at + 1 == plan.looks.len() {
                    return self.end(plan, Some(list), tail, values, out);
                }
                out.looked += list.len() as u64;
                for row in list.chunks_exact(index.rest.len()) {
                    if self.met(row, &look.meets, &look.tests, values) {
                        self.go(plan, at + 1, tail, values, out);
                    }
                }
            }
        }
    }

    /// The next round. `Err` if it adds more than so many rows.
    /// What the rules derive from the new rows: the rows that are not there yet, for each predicate in parts; how many head rows there were; and how many rows were
    /// looked at.
    #[allow(clippy::type_complexity)]
    fn derived(&self, most: usize) -> Result<(Vec<Vec<Table<K>>>, u64, u64), ()> {
        let found = Found { rows: AtomicUsize::new(0), most };
        let fresh: Vec<Vec<Mutex<Table<K>>>> = (self.own.iter())
            .map(|own| own.held.iter().map(|_| Mutex::new(Table::new())).collect())
            .collect();
        let rows = |plan: &Plan| self.own[plan.first].new.count();
        let all: usize = self.plans.iter().map(rows).sum();
        let size = all.div_ceil(uneven_parts_for(all.saturating_mul(self.each))).max(1);
        // Each piece of work begins and ends between two beginnings.
        let work = self.plans.iter().flat_map(|plan| {
            let begins = &self.own[plan.first].begins;
            let at = move |row: usize| begins.partition_point(|begin| *begin < row).min(begins.len() - 1);
            (0..rows(plan).div_ceil(size)).map(move |k| (plan, at(k * size)..at((k + 1) * size)))
        });
        let done = at_once(work, |(plan, of): (&Plan, Range<usize>)| {
            let (head, first) = (&self.own[plan.head], &self.own[plan.first]);
            let fresh = &fresh[plan.head];
            let waiting = vec![Vec::new(); fresh.len()];
            let mut out =
                Out { own: head, bits: self.bits, fresh, waiting, found: &found, inferences: 0, looked: 0 };
            let (columns, mut values, mut tail) = (first.columns, vec![0; plan.variables], Vec::new());
            for group in first.begins[of.start..=of.end].windows(2) {
                if found.rows.load(Relaxed) > most {
                    break;
                }
                let mut rows = first.new.data[group[0] * columns..group[1] * columns].chunks_exact(columns);
                if plan.tail.is_some() {
                    tail.clear();
                    tail.extend(rows.clone().map(|row| row[columns - 1]));
                    rows = first.new.data[group[0] * columns..(group[0] + 1) * columns].chunks_exact(columns);
                }
                for row in rows {
                    if self.met(row, &plan.meets, &plan.tests, &mut values) {
                        self.go(plan, 0, &tail, &mut values, &mut out);
                    }
                }
            }
            (0..fresh.len()).for_each(|part| out.enter(part));
            (out.inferences, out.looked)
        });
        if found.rows.into_inner() > found.most {
            return Err(());
        }
        let (inferences, looked) = done.iter().fold((0, 0), |sum, of| (sum.0 + of.0, sum.1 + of.1));
        let inner = |part: Mutex<Table<K>>| part.into_inner().unwrap_or_else(PoisonError::into_inner);
        Ok((
            fresh.into_iter().map(|parts| parts.into_iter().map(inner).collect()).collect(),
            inferences,
            looked,
        ))
    }

    fn round(&mut self, most: usize) -> Result<Round, ()> {
        let (fresh, inferences, looked) = self.derived(most)?;
        let all: usize = self.plans.iter().map(|plan| self.own[plan.first].new.count()).sum();
        self.each = (looked / all.max(1) as u64).clamp(1, 1 << 20) as usize;
        let bits = self.bits;
        let n = self.constants.len();
        for (own, fresh) in self.own.iter_mut().zip(fresh) {
            let columns = own.columns;
            // The new rows for each stretch of the parts of the others, which one thread enters.
            let threads = parts_for(8 * fresh.iter().map(|part| part.count).sum::<usize>());
            let (parts, some) = (own.held.len(), own.held.len().div_ceil(threads));
            let cuts = at_once(fresh.chunks(fresh.len().div_ceil(threads)), |fresh| {
                let mut stretches = vec![Vec::new(); parts.div_ceil(some)];
                for row in fresh.iter().flat_map(Table::each) {
                    stretches[part(row.before(bits), parts) / some].push(row);
                }
                stretches
            });
            let data = at_once(own.held.chunks_mut(some).enumerate(), |(k, held)| {
                let mut rows: Vec<K> = cuts.iter().flat_map(|stretches| &stretches[k]).copied().collect();
                rows.sort_unstable();
                for row in &rows {
                    held[part(row.before(bits), parts) - k * some].enter(*row, bits, n);
                }
                rows.iter().flat_map(|row| values(*row, columns, bits)).collect::<Vec<u32>>()
            });
            own.new.data = data.concat();
            own.begins = begins(&own.new);
        }
        for (size, own) in self.sizes.0.iter_mut().zip(&self.own) {
            size.enter(&own.new);
        }
        for index in &mut self.indices {
            if let Of::Own(p) = index.of {
                index.enter(&self.own[p].new, bits);
            }
        }
        // Each by itself: a large one would hide that a small one is not small any more.
        let grown = |(size, planned): (&Size, &usize)| size.rows >= GROWN * (*planned).max(1);
        if self.sizes.0.iter().zip(&self.planned).any(grown) {
            self.plan();
        }
        Ok(Round { added: self.own.iter().map(|own| own.new.count()).collect(), inferences })
    }

    /// Goes on until a round adds nothing, and tells each round. `Err` as soon as a predicate has more than `most` rows.
    fn run(&mut self, most: usize, told: &mut dyn FnMut(Round)) -> Result<(), ()> {
        let mut held: Vec<usize> = self.sizes.0.iter().map(|size| size.rows).collect();
        loop {
            // One more than there may be is enough to know that there are too many.
            let rows = most.saturating_mul(held.len()).saturating_sub(held.iter().sum());
            let round = self.round(rows)?;
            held.iter_mut().zip(&round.added).for_each(|(held, added)| *held += added);
            let ended = round.added.iter().all(|added| *added == 0);
            told(round);
            if held.iter().any(|held| *held > most) {
                return Err(());
            }
            if ended {
                return Ok(());
            }
        }
    }

    /// The rows of each predicate, ascending: a column of zeros, and those of its constants, one after the other.
    fn tables(self) -> Vec<Vec<u32>> {
        let Lookups { own, constants, bits, .. } = self;
        let table = |Own { columns, held, new, .. }: Own<K>| {
            drop(new);
            let count: usize = held.iter().map(|part| part.rows).sum();
            // Each thread puts the rows of a stretch of the first column in order: stretches with about as many rows, by some of them.
            let threads = parts_for(8 * count);
            let first = |row: K| row.value((columns - 1) as u32 * bits, bits);
            let mut some: Vec<u32> =
                held.iter().flat_map(|part| part.each(bits).take(32)).map(first).collect();
            some.sort_unstable();
            let bounds: Vec<u32> = (1..threads).map(|k| some[k * some.len() / threads]).collect();
            let cut = |parts: &[Held<K>]| {
                let mut stretches = vec![Vec::new(); threads];
                for row in parts.iter().flat_map(|part| part.each(bits)) {
                    stretches[bounds.partition_point(|bound| *bound <= first(row))].push(row);
                }
                stretches
            };
            let cuts = at_once(held.chunks(held.len().div_ceil(threads)), cut);
            drop(held);
            let sorted: Vec<Vec<K>> = at_once(0..threads, |k| {
                let mut rows: Vec<K> = cuts.iter().flat_map(|stretches| &stretches[k]).copied().collect();
                rows.sort_unstable();
                rows
            });
            drop(cuts);
            let mut table = vec![0; (1 + columns) * count];
            // For each stretch where its rows go in each column.
            let mut places: Vec<Vec<&mut [u32]>> =
                sorted.iter().map(|_| Vec::with_capacity(columns)).collect();
            for mut column in table.chunks_exact_mut(count.max(1)).skip(1) {
                for (places, rows) in places.iter_mut().zip(&sorted) {
                    let (mine, others) = column.split_at_mut(rows.len());
                    places.push(mine);
                    column = others;
                }
            }
            at_once(places.into_iter().zip(&sorted), |(places, rows)| {
                for (j, column) in places.into_iter().enumerate() {
                    let shift = (columns - 1 - j) as u32 * bits;
                    let codes = rows.iter().map(|row| constants[row.value(shift, bits) as usize]);
                    column.iter_mut().zip(codes).for_each(|(to, code)| *to = code);
                }
            });
            table
        };
        own.into_iter().map(table).collect()
    }
}

impl Plan {
    /// The rule with its `i`-th atom reading the last round's rows, if that is one of the component. `wanted` gets the indices it needs.
    fn of<'s>(
        rule: &Rule,
        i: usize,
        size: &dyn Fn(Of) -> &'s Size,
        bits: u32,
        wanted: &mut Vec<(Of, Vec<usize>)>,
    ) -> Option<Plan> {
        let Of::Own(first) = rule.atoms[i].of else { return None };
        let args = rule.atoms.iter().flat_map(|atom| &atom.args);
        let variables = args.filter_map(|arg| if let Arg::Var(v) = arg { Some(*v + 1) } else { None }).max();
        let variables = variables.unwrap_or(0);
        let mut bound = vec![false; variables];
        let mut tests = rule.tests.clone();
        let meets = |args: &mut dyn Iterator<Item = Arg>, bound: &mut Vec<bool>| -> Vec<Meet> {
            args.map(|arg| match arg {
                Arg::Is(constant) => Meet::Is(constant),
                Arg::Var(v) if std::mem::replace(&mut bound[v], true) => Meet::Same(v),
                Arg::Var(v) => Meet::Bind(v),
            })
            .collect()
        };
        // The tests whose variables have a value now.
        let mut ready = |bound: &[bool]| -> Vec<Test> {
            let has = |side: &Side| !matches!(side, Side::Var(v) if !bound[*v]);
            let (now, later) = tests.iter().partition(|test| has(&test.left) && has(&test.right));
            tests = later;
            now
        };
        let begins = meets(&mut rule.atoms[i].args.iter().copied(), &mut bound);
        let at_first = ready(&bound);
        let mut left: Vec<&Atom> =
            rule.atoms.iter().enumerate().filter(|(j, _)| *j != i).map(|(_, a)| a).collect();
        let mut looks = Vec::with_capacity(left.len());
        while !left.is_empty() {
            let has = |arg: &Arg, bound: &[bool]| !matches!(arg, Arg::Var(v) if !bound[*v]);
            let known = |atom: &Atom| -> Vec<usize> {
                (0..atom.args.len()).filter(|j| has(&atom.args[*j], &bound)).collect()
            };
            // What has the fewest rows for the values known comes next. If all are known, that is a question; a negated atom has to wait for it.
            let expected = |atom: &Atom| {
                let known = known(atom);
                if known.len() == atom.args.len() {
                    Some(0.0)
                } else {
                    (!atom.negated).then(|| size(atom.of).found_by(&known))
                }
            };
            let able = left.iter().enumerate().filter_map(|(at, atom)| Some((at, expected(atom)?)));
            let (at, _) = able.min_by(|(_, x), (_, y)| x.total_cmp(y))?;
            let atom = left.remove(at);
            let key = known(atom);
            let by = key.iter().map(|j| atom.args[*j]).collect();
            let (from, meets) = if key.len() == atom.args.len() {
                (From::Held { of: atom.of, negated: atom.negated }, Vec::new())
            } else {
                let place = wanted.iter().position(|(of, k)| *of == atom.of && *k == key);
                let place = place.unwrap_or_else(|| {
                    wanted.push((atom.of, key.clone()));
                    wanted.len() - 1
                });
                let mut rest = (0..atom.args.len()).filter(|j| !key.contains(j)).map(|j| atom.args[j]);
                (From::Index(place), meets(&mut rest, &mut bound))
            };
            looks.push(Look { key: by, from, meets, tests: ready(&bound) });
        }
        let last = looks.last().and_then(|look| match look.meets[..] {
            [Meet::Bind(v)] if look.tests.is_empty() => {
                let places = rule.slots.iter().rev().enumerate().filter(|(_, slot)| **slot == Arg::Var(v));
                Some(places.map(|(j, _)| j as u32 * bits).collect())
            }
            _ => None,
        });
        let tail = match rule.atoms[i].args.last() {
            Some(Arg::Var(v)) => {
                let is = |arg: &&Arg| **arg == Arg::Var(*v);
                let in_test = |side: &Side| matches!(side, Side::Var(w) if w == v);
                let once = rule.atoms.iter().flat_map(|atom| &atom.args).filter(is).count() == 1;
                let tested = rule.tests.iter().any(|test| in_test(&test.left) || in_test(&test.right));
                let places = rule.slots.iter().rev().enumerate().filter(|(_, slot)| is(slot));
                (once && !tested).then(|| places.map(|(j, _)| j as u32 * bits).collect())
            }
            _ => None,
        };
        Some(Plan {
            head: rule.head,
            slots: rule.slots.clone(),
            variables,
            first,
            meets: begins,
            tests: at_first,
            looks,
            last,
            tail,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::conformance::Rng;
    use std::collections::{BTreeMap, BTreeSet};

    type Relation = BTreeSet<Vec<u32>>;

    /// The rounds and the rows as the definition has them: every assignment of the body's variables that has a new row among those of the
    /// component, once for each atom that reads one.
    fn by_definition(
        rules: &[Rule],
        constants: &[u32],
        fixed: &[Relation],
        (first, last): (&[Relation], &[Relation]),
    ) -> (Vec<Round>, Vec<Relation>) {
        let (mut all, mut new) = (first.to_vec(), last.to_vec());
        let mut rounds = Vec::new();
        loop {
            let mut next: Vec<Relation> = vec![Relation::new(); all.len()];
            let mut inferences = 0;
            for rule in rules {
                for at in (0..rule.atoms.len()).filter(|i| matches!(rule.atoms[*i].of, Of::Own(_))) {
                    let mut found = vec![BTreeMap::<usize, u32>::new()];
                    // The negated ones last.
                    let order = |negated: bool| {
                        (0..rule.atoms.len()).filter(move |i| rule.atoms[*i].negated == negated)
                    };
                    for i in order(false).chain(order(true)) {
                        let atom = &rule.atoms[i];
                        let rows = match atom.of {
                            Of::Own(p) if i == at => &new[p],
                            Of::Own(p) => &all[p],
                            Of::Fixed(e) => &fixed[e],
                        };
                        let with = |values: &BTreeMap<usize, u32>, row: &Vec<u32>| {
                            let mut values = values.clone();
                            let fits = atom.args.iter().zip(row).all(|(arg, x)| match arg {
                                Arg::Is(c) => c == x,
                                Arg::Var(v) => *values.entry(*v).or_insert(*x) == *x,
                            });
                            fits.then_some(values)
                        };
                        found = if atom.negated {
                            found
                                .into_iter()
                                .filter(|v| !rows.iter().any(|row| with(v, row).is_some()))
                                .collect()
                        } else {
                            found.iter().flat_map(|v| rows.iter().filter_map(|row| with(v, row))).collect()
                        };
                    }
                    found.retain(|values| {
                        rule.tests.iter().all(|test| {
                            let code = |side: &Side| match side {
                                Side::Var(v) => constants[values[v] as usize],
                                Side::Code(c) => *c,
                            };
                            let (x, y) = (code(&test.left), code(&test.right));
                            [x < y, x <= y, x == y, x != y][test.op as usize]
                        })
                    });
                    inferences += found.len() as u64;
                    next[rule.head].extend(found.iter().map(|values| {
                        let value = |arg: &Arg| match arg {
                            Arg::Is(c) => *c,
                            Arg::Var(v) => values[v],
                        };
                        rule.slots.iter().map(value).collect::<Vec<u32>>()
                    }));
                }
            }
            for (next, all) in next.iter_mut().zip(&mut all) {
                next.retain(|row| !all.contains(row));
                all.extend(next.iter().cloned());
            }
            rounds.push(Round { added: next.iter().map(Relation::len).collect(), inferences });
            if next.iter().all(Relation::is_empty) {
                return (rounds, all);
            }
            new = next;
        }
    }

    fn random_rule(rng: &mut Rng, n: usize, own: &[usize], fixed: &[usize]) -> Rule {
        let variables = 2 + rng.below(4);
        let constant = |rng: &mut Rng| Arg::Is(rng.below(n) as u32);
        let args = |rng: &mut Rng, columns: usize| -> Vec<Arg> {
            (0..columns)
                .map(|_| if rng.below(9) == 0 { constant(rng) } else { Arg::Var(rng.below(variables)) })
                .collect()
        };
        let mut atoms: Vec<Atom> = Vec::new();
        for i in 0..1 + rng.below(3) {
            let p = rng.below(own.len());
            let e = rng.below(fixed.len());
            atoms.push(match i == 0 || rng.below(3) == 0 {
                true => Atom { of: Of::Own(p), args: args(rng, own[p]), negated: false },
                false => Atom { of: Of::Fixed(e), args: args(rng, fixed[e]), negated: false },
            });
        }
        let at = rng.below(atoms.len());
        atoms.swap(0, at);
        let bound: Vec<usize> = (atoms.iter().flat_map(|atom| &atom.args))
            .filter_map(|arg| if let Arg::Var(v) = arg { Some(*v) } else { None })
            .collect();
        let some = |rng: &mut Rng| {
            if bound.is_empty() { constant(rng) } else { Arg::Var(bound[rng.below(bound.len())]) }
        };
        if rng.below(4) == 0 {
            let e = rng.below(fixed.len());
            let args = (0..fixed[e]).map(|_| some(rng)).collect();
            atoms.insert(rng.below(atoms.len() + 1), Atom { of: Of::Fixed(e), args, negated: true });
        }
        let head = rng.below(own.len());
        let slots =
            (0..own[head]).map(|_| if rng.below(9) == 0 { constant(rng) } else { some(rng) }).collect();
        let mut tests = Vec::new();
        while !bound.is_empty() && rng.below(3) == 0 {
            let side = |rng: &mut Rng| match rng.below(4) {
                0 => Side::Code(rng.below(3 * n + 2) as u32),
                _ => Side::Var(bound[rng.below(bound.len())]),
            };
            tests.push(Test { op: rng.below(4) as u32, left: side(rng), right: side(rng) });
        }
        Rule { head, slots, atoms, tests }
    }

    fn compared<K: Key>(seeds: Range<u64>) -> (usize, usize) {
        let (mut rows, mut longest) = (0, 0);
        for seed in seeds {
            let rng = &mut Rng::new(seed);
            let n = [2, 3, 5, 9][rng.below(4)];
            // Every third number is a code.
            let constants: Vec<u32> = (0..n as u32).map(|i| 3 * i + 1).collect();
            let own: Vec<usize> = (0..1 + rng.below(3)).map(|_| 1 + rng.below(COLUMNS)).collect();
            let columns: Vec<usize> = (0..3).map(|_| 1 + rng.below(COLUMNS)).collect();
            let relation = |rng: &mut Rng, columns: usize, most: usize| -> Relation {
                (0..rng.below(most)).map(|_| (0..columns).map(|_| rng.below(n) as u32).collect()).collect()
            };
            let fixed: Vec<Relation> = columns.iter().map(|c| relation(rng, *c, 3 * n)).collect();
            let first: Vec<Relation> = own.iter().map(|c| relation(rng, *c, n + 1)).collect();
            let rules: Vec<Rule> =
                (0..1 + rng.below(4)).map(|_| random_rule(rng, n, &own, &columns)).collect();
            // As after the first round, or between two others.
            let part = rng.below(2) == 0;
            let mut last = first.clone();
            last.iter_mut().for_each(|rows| rows.retain(|_| !part || rng.below(3) == 0));
            let (rounds, all) = by_definition(&rules, &constants, &fixed, (&first, &last));
            let flat = |relations: &[Relation], columns: &[usize]| -> Vec<Rows> {
                let rows = |(rows, columns): (&Relation, &usize)| Rows {
                    columns: *columns,
                    data: rows.iter().flatten().copied().collect(),
                };
                relations.iter().zip(columns).map(rows).collect()
            };
            let (fixed, first, last) = (flat(&fixed, &columns), flat(&first, &own), flat(&last, &own));
            let given = Given {
                constants: constants.clone(),
                rules: rules.clone(),
                fixed,
                all: first,
                new: last,
                ..Given::default()
            };
            let new = || Lookups::<K>::new(given.clone());
            let run = |lookups: &mut Lookups<K>, most: usize| {
                let mut told = Vec::new();
                lookups.run(most, &mut |round| told.push(round)).map(|()| told)
            };
            let mut lookups = new();
            assert_eq!(run(&mut lookups, usize::MAX).as_ref(), Ok(&rounds), "seed {seed}: {rules:#?}");
            for ((table, all), columns) in lookups.tables().iter().zip(&all).zip(&own) {
                let mut expected = vec![0; all.len()];
                (0..*columns).for_each(|j| expected.extend(all.iter().map(|row| constants[row[j] as usize])));
                assert_eq!(*table, expected, "seed {seed}: {rules:#?}");
                rows += all.len();
            }
            // A predicate may have as many rows as there are, and not one fewer.
            let most = all.iter().map(Relation::len).max().unwrap_or(0);
            assert!(run(&mut new(), most).is_ok(), "seed {seed}");
            if rounds.len() > 1
                && all.iter().zip(&given.all).any(|(all, first)| all.len() == most && first.count() < most)
            {
                assert!(run(&mut new(), most - 1).is_err(), "seed {seed}");
            }
            longest = longest.max(rounds.len());
        }
        (rows, longest)
    }

    #[test]
    fn the_rounds_and_the_rows_are_those_of_the_definition() {
        let (rows, longest) = compared::<u64>(0..12_000);
        assert!(rows > 50_000 && longest > 5, "{rows} rows, {longest} rounds");
        let (rows, _) = compared::<u128>(0..3000);
        assert!(rows > 10_000, "{rows} rows");
    }

    /// A predicate that grows beside a large one that does not: the atoms are ordered by what it has now, and not by what it once had.
    #[test]
    fn the_atoms_are_ordered_anew_when_one_predicate_has_grown() {
        let (n, v) = (4000, Arg::Var);
        let rows = |pairs: Vec<[u32; 2]>| Rows { columns: 2, data: pairs.concat() };
        // up(x, z) :- up(x, y), child(y, z), large(z, w), and nothing is ever added to the large one.
        let atom = |of: Of, args: [Arg; 2]| Atom { of, args: args.to_vec(), negated: false };
        let rule = |head: usize, slots: [Arg; 2], atoms: Vec<Atom>| Rule {
            head,
            slots: slots.to_vec(),
            atoms,
            tests: Vec::new(),
        };
        let up = vec![
            atom(Of::Own(0), [v(0), v(1)]),
            atom(Of::Fixed(0), [v(1), v(2)]),
            atom(Of::Own(1), [v(2), v(3)]),
        ];
        let large = vec![atom(Of::Own(1), [v(0), v(1)]), atom(Of::Fixed(1), [v(1), v(2)])];
        let children = (0..n / 3 - 1).flat_map(|y| (1..4).map(move |k| [y, 3 * y + k])).collect();
        let all = vec![rows(vec![[0, 0]]), rows((0..n).map(|i| [i, i]).collect())];
        let given = Given {
            constants: (0..n).collect(),
            rules: vec![rule(0, [v(0), v(2)], up), rule(1, [v(0), v(2)], large)],
            fixed: vec![rows(children), rows(vec![[5, 5]])],
            new: all.clone(),
            all,
            ..Given::default()
        };
        let mut component = Lookups::<u64>::new(given);
        let (mut rounds, mut planned) = (0, 1);
        loop {
            let before = component.planned.clone();
            let round = component.round(usize::MAX).expect("no limit");
            rounds += 1;
            planned += usize::from(component.planned != before);
            for (size, planned) in component.sizes.0.iter().zip(&component.planned) {
                assert!(size.rows < GROWN * planned.max(&1), "{} rows, ordered for {planned}", size.rows);
            }
            if round.added == [0, 0] {
                break;
            }
        }
        assert!(component.sizes.0[0].rows > 3000 && rounds > 6, "{rounds} rounds");
        assert!((4..=rounds).contains(&planned), "ordered {planned} times in {rounds} rounds");
    }

    /// In place, in a table and as bits, a group has what was entered.
    #[test]
    fn a_group_has_the_values_that_it_was_given() {
        let mut reused = 0;
        for (n, most, expected_kinds) in [
            (3, 3, [true, false, false]),
            (400, 300, [true, false, true]),
            (5000, 3, [true, false, false]),
            (5000, 40, [true, true, false]),
            (5000, 900, [true, true, true]),
            (70_000, 900, [true, true, false]),
        ] {
            let rng = &mut Rng::new(n as u64);
            // Three groups in one store, so that one may take what another has left.
            let mut groups = Groups { groups: vec![Group::Few(0, [0; FEW]); 3], ..Groups::default() };
            let mut expected = vec![BTreeSet::new(); 3];
            let mut kinds = [false; 3];
            for step in 0..3 * most {
                let (i, value) = (if step < most { 0 } else { 1 + step % 2 }, rng.below(n) as u32);
                assert_eq!(groups.values(i).has(value), expected[i].contains(&value));
                if expected[i].insert(value) {
                    groups.enter(i, value, n);
                }
                kinds[match groups.values(i) {
                    Values::Few(..) => 0,
                    Values::Some(..) => 1,
                    Values::Many(..) => 2,
                }] = true;
            }
            for (i, expected) in expected.iter().enumerate() {
                let values = groups.values(i);
                assert_eq!(values.each().collect::<BTreeSet<u32>>(), *expected);
                assert_eq!(values.each().count(), expected.len());
                let (all, mut lacks): (Vec<u32>, _) = ((0..n as u32).collect(), Vec::new());
                values.lacks(&all, |value| lacks.push(value));
                assert!(lacks.iter().eq(all.iter().filter(|value| !expected.contains(value))));
            }
            reused += usize::from(groups.free.iter().flatten().count() > 0);

            assert_eq!(kinds, expected_kinds, "{n}, {most} values");
        }
        assert!(reused > 0);
    }

    #[test]
    fn a_row_is_a_number_and_a_number_a_row() {
        assert_eq!([0, 1, 2, 3, 4, 5, 256, 257].map(bits), [1, 1, 1, 2, 2, 3, 8, 9]);
        assert!(
            fits(3, 1 << 20) && fits(3, 1 << 21) == (63 < 64) && !fits(3, (1 << 21) + 1) && !fits(4, 1 << 16)
        );
        fn there_and_back<K: Key + std::fmt::Debug>(row: &[u32], bits: u32) {
            let key = row.iter().fold(K::nothing(), |key, value| key.with(*value, bits));
            let back = (0..row.len()).rev().map(|j| key.value(j as u32 * bits, bits));
            assert_eq!(back.collect::<Vec<u32>>(), row);
            assert!(key != K::NONE);
        }
        there_and_back::<u64>(&[5, 0, 2_097_151], 21);
        there_and_back::<u128>(&[5, 0, 2_097_151], 21);
        there_and_back::<u128>(&[u32::MAX - 1, 0, 7, u32::MAX - 1], 32);
        let mut table = Table::<u64>::new();
        let places: Vec<usize> = (0..1000).map(|i| table.numbered(i * 7 % 501)).collect();
        assert!(
            (0..501).all(|i| places[i] == i && places.get(i + 501).is_none_or(|p| *p == i))
                && table.count == 501
        );
        assert!((0..501).all(|k| table.has(k)) && !table.has(501) && table.place(777).is_none());
    }
}
