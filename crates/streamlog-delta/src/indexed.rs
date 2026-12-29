//! A relation whose rows come and go one at a time, with an index for each choice of columns that somebody looks up.
//!
//! The constants of a row are numbers, whatever they number. A row keeps its place as long as it is there, and an index holds
//! places: a table of the first row for each key, and from there on a list. So a row comes and goes in the same time however many
//! others there are.

const NOWHERE: u32 = u32::MAX;

/// The rows by the values in some columns.
struct Index {
    columns: Vec<usize>,
    /// The first row with a key, where the hash of the key says, or behind it if others were there.
    first: Vec<u32>,
    keys: usize,
    /// The rows with the same key, by the place of the row.
    next: Vec<u32>,
    before: Vec<u32>,
}

fn mixed(key: impl Iterator<Item = u32>) -> usize {
    let mut hash = 0x243F_6A88_85A3_08D3_u64;
    for x in key {
        hash = (hash ^ u64::from(x)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        hash ^= hash >> 32;
    }
    hash as usize
}

impl Index {
    fn new(columns: Vec<usize>) -> Index {
        Index { columns, first: vec![NOWHERE; 8], keys: 0, next: Vec::new(), before: Vec::new() }
    }

    /// The place in the table of the key: that of its first row, or a free one.
    fn place(&self, cells: &[u32], arity: usize, key: impl Fn(usize) -> u32) -> usize {
        let mask = self.first.len() - 1;
        let mut place = mixed((0..self.columns.len()).map(&key)) & mask;
        loop {
            let row = self.first[place];
            let is = |(i, column): (usize, &usize)| cells[row as usize * arity + column] == key(i);
            if row == NOWHERE || self.columns.iter().enumerate().all(is) {
                return place;
            }
            place = (place + 1) & mask;
        }
    }

    fn of_row(&self, cells: &[u32], arity: usize, row: u32) -> usize {
        self.place(cells, arity, |i| cells[row as usize * arity + self.columns[i]])
    }

    fn enter(&mut self, cells: &[u32], arity: usize, row: u32) {
        let at = row as usize;
        if self.next.len() <= at {
            self.next.resize(at + 1, NOWHERE);
            self.before.resize(at + 1, NOWHERE);
        }
        if (self.keys + 1) * 4 > self.first.len() * 3 {
            let twice = vec![NOWHERE; self.first.len() * 2];
            for first in std::mem::replace(&mut self.first, twice).into_iter().filter(|f| *f != NOWHERE) {
                let place = self.of_row(cells, arity, first);
                self.first[place] = first;
            }
        }
        let place = self.of_row(cells, arity, row);
        let first = std::mem::replace(&mut self.first[place], row);
        (self.next[at], self.before[at]) = (first, NOWHERE);
        if first == NOWHERE {
            self.keys += 1;
        } else {
            self.before[first as usize] = row;
        }
    }

    fn leave(&mut self, cells: &[u32], arity: usize, row: u32) {
        let (next, before) = (self.next[row as usize], self.before[row as usize]);
        if next != NOWHERE {
            self.before[next as usize] = before;
        }
        if before != NOWHERE {
            self.next[before as usize] = next;
            return;
        }
        let mut hole = self.of_row(cells, arity, row);
        self.first[hole] = next;
        if next != NOWHERE {
            return;
        }
        // The key is gone. Those that stand behind it because this place was taken move up.
        self.keys -= 1;
        let mask = self.first.len() - 1;
        let mut place = hole;
        loop {
            place = (place + 1) & mask;
            let first = self.first[place];
            if first == NOWHERE {
                return;
            }
            let key = self.columns.iter().map(|column| cells[first as usize * arity + column]);
            let wanted = mixed(key) & mask;
            // How far each is behind the place that the key wants.
            if (place.wrapping_sub(wanted) & mask) >= (place.wrapping_sub(hole) & mask) {
                self.first[hole] = std::mem::replace(&mut self.first[place], NOWHERE);
                hole = place;
            }
        }
    }
}

/// The rows of a relation, each at a place of its own.
pub(crate) struct Relation {
    arity: usize,
    cells: Vec<u32>,
    /// Whether the row at a place counts at the moment, for whoever reads.
    visible: Vec<bool>,
    /// How many derivations the row has, and whether somebody has marked it: for whoever keeps the relation.
    pub count: Vec<i32>,
    pub marked: Vec<bool>,
    free: Vec<u32>,
    rows: usize,
    /// The first one is that of all columns.
    indexes: Vec<Index>,
}

impl Relation {
    pub fn new(arity: usize) -> Relation {
        Relation {
            arity,
            cells: Vec::new(),
            visible: Vec::new(),
            count: Vec::new(),
            marked: Vec::new(),
            free: Vec::new(),
            rows: 0,
            indexes: vec![Index::new((0..arity).collect())],
        }
    }

    /// About how many rows a look-up by the index finds.
    pub fn found_by(&self, index: usize) -> usize {
        let keys = if self.indexes[index].columns.is_empty() { 1 } else { self.indexes[index].keys.max(1) };
        self.placed() / keys
    }

    /// The number of rows that have a place, visible or not yet.
    pub fn placed(&self) -> usize {
        self.visible.len() - self.free.len()
    }

    /// The number of visible rows.
    pub fn rows(&self) -> usize {
        self.rows
    }

    /// The number of the index by these columns, which ascend; it is made if there is none.
    pub fn index(&mut self, columns: &[usize]) -> usize {
        if let Some(known) = self.indexes.iter().position(|index| index.columns == columns) {
            return known;
        }
        let mut index = Index::new(columns.to_vec());
        let free: std::collections::BTreeSet<u32> = self.free.iter().copied().collect();
        for row in (0..self.visible.len() as u32).filter(|row| !free.contains(row)) {
            index.enter(&self.cells, self.arity, row);
        }
        self.indexes.push(index);
        self.indexes.len() - 1
    }

    pub fn row(&self, at: u32) -> &[u32] {
        let from = at as usize * self.arity;
        &self.cells[from..from + self.arity]
    }

    pub fn is_visible(&self, at: u32) -> bool {
        self.visible[at as usize]
    }

    pub fn show(&mut self, at: u32, visible: bool) {
        let before = std::mem::replace(&mut self.visible[at as usize], visible);
        self.rows = self.rows + usize::from(visible) - usize::from(before);
    }

    /// Where the row is, visible or not.
    pub fn find(&self, row: &[u32]) -> Option<u32> {
        let index = &self.indexes[0];
        let first = index.first[index.place(&self.cells, self.arity, |i| row[i])];
        (first != NOWHERE).then_some(first)
    }

    /// The place of the row; a new one is not visible yet.
    pub fn place(&mut self, row: &[u32]) -> u32 {
        if let Some(at) = self.find(row) {
            return at;
        }
        let at = self.free.pop().unwrap_or_else(|| {
            self.cells.resize(self.cells.len() + self.arity, 0);
            self.visible.push(false);
            self.count.push(0);
            self.marked.push(false);
            self.visible.len() as u32 - 1
        });
        self.cells[at as usize * self.arity..][..self.arity].copy_from_slice(row);
        for index in &mut self.indexes {
            index.enter(&self.cells, self.arity, at);
        }
        at
    }

    /// Takes a row out that is not visible.
    pub fn remove(&mut self, at: u32) {
        debug_assert!(!self.is_visible(at), "a row goes that somebody may read");
        for index in &mut self.indexes {
            index.leave(&self.cells, self.arity, at);
        }
        (self.count[at as usize], self.marked[at as usize]) = (0, false);
        self.free.push(at);
    }

    /// The visible rows whose columns of the index have the values of `key`, in no particular order.
    pub fn matching(&self, index: usize, key: impl Fn(usize) -> u32) -> impl Iterator<Item = u32> + '_ {
        let index = &self.indexes[index];
        let mut row = index.first[index.place(&self.cells, self.arity, key)];
        std::iter::from_fn(move || {
            while row != NOWHERE {
                let here = row;
                row = index.next[here as usize];
                if self.is_visible(here) {
                    return Some(here);
                }
            }
            None
        })
    }

    /// All visible rows.
    #[cfg(test)]
    fn all(&self) -> impl Iterator<Item = u32> + '_ {
        (0..self.visible.len() as u32).filter(|at| self.is_visible(*at))
    }

    /// The numbers that it keeps in memory, about.
    pub fn size(&self) -> usize {
        let of_index = |index: &Index| index.first.len() + 2 * index.next.len();
        self.cells.len() + 2 * self.visible.len() + self.indexes.iter().map(of_index).sum::<usize>()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::conformance::Rng;
    use std::collections::BTreeSet;

    /// Rows come and go at random; every index has those that are there.
    #[test]
    fn every_index_has_the_rows_that_are_there() {
        for seed in 0..40 {
            let rng = &mut Rng::new(seed);
            let arity = rng.below(4);
            let most = 1 + rng.below(12);
            let mut relation = Relation::new(arity);
            let choices: Vec<Vec<usize>> =
                (0..1 << arity).map(|mask| (0..arity).filter(|j| mask >> j & 1 == 1).collect()).collect();
            let early = rng.below(choices.len() + 1);
            choices[..early].iter().for_each(|columns| assert!(relation.index(columns) <= choices.len()));
            let mut there: BTreeSet<Vec<u32>> = BTreeSet::new();
            for step in 0..400 {
                let row: Vec<u32> = (0..arity).map(|_| rng.below(most) as u32).collect();
                if rng.below(100) < if step / 100 % 2 == 0 { 70 } else { 25 } {
                    let at = relation.place(&row);
                    relation.show(at, true);
                    there.insert(row);
                } else if there.remove(&row) {
                    let at = relation.find(&row).expect("it is there");
                    relation.show(at, false);
                    if rng.below(8) > 0 {
                        relation.remove(at);
                    }
                }
                if step % 40 != 39 {
                    continue;
                }
                assert_eq!(relation.rows(), there.len());
                assert_eq!(
                    relation.all().map(|at| relation.row(at).to_vec()).collect::<BTreeSet<_>>(),
                    there
                );
                for columns in &choices {
                    let index = relation.index(columns);
                    let key: Vec<u32> = columns.iter().map(|_| rng.below(most) as u32).collect();
                    let found: Vec<Vec<u32>> =
                        relation.matching(index, |i| key[i]).map(|at| relation.row(at).to_vec()).collect();
                    let is = |row: &&Vec<u32>| columns.iter().zip(&key).all(|(column, x)| row[*column] == *x);
                    assert_eq!(found.len(), there.iter().filter(is).count(), "seed {seed}, {columns:?}");
                    assert!(found.iter().all(|row| there.contains(row) && is(&row)));
                }
            }
        }
    }
}
