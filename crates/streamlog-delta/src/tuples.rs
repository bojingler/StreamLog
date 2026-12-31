//! Relations as the engines give them: distinct rows of constants, ascending in the canonical
//! order, as terms or as the codes that a device left.
//!
//! The extension of a predicate may have many millions of rows. Making terms of them all, only
//! for the engine to code them again, took longer than to compute them, so they stay codes from
//! the evaluation at load to the task that asks: it reads the constants of its own answer.

use crate::columnar::Dictionary;
use crate::datalog::{Coding, Kind};
use crate::device::NONE;
use crate::engine::Rows;
use crate::request::Template;
use std::borrow::Cow;
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::fmt;
use std::ops::Range;
use std::sync::Arc;
use streamlog_core::threads::in_parts;
use streamlog_core::{Elems, Symbol, Table, Term, canon_cmp};

/// `ext(p)` of predicates, by name.
pub type Extensions = BTreeMap<Symbol, Tuples>;

/// The canonical order `≺` on tuples of one length: lexicographic.
pub fn tuple_cmp(a: &[Term], b: &[Term]) -> Ordering {
    for (x, y) in a.iter().zip(b) {
        match canon_cmp(x, y) {
            Ordering::Equal => {}
            other => return other,
        }
    }
    a.len().cmp(&b.len())
}

/// Distinct rows of constants, ascending in the canonical order on tuples. A copy shares them.
#[derive(Clone, Default)]
pub struct Tuples(Held);

#[derive(Clone)]
enum Held {
    Terms(Rows),
    Codes(Codes),
    /// The set of what a template makes of each row, or of the constants of the only column. Others may have it too.
    Set(Elems, Option<Arc<Template>>),
}

impl Default for Held {
    fn default() -> Held {
        Held::Terms(Rows::default())
    }
}

/// Rows of a table of codes, which others may share: a column that is not part of them (zeros, or
/// the number of the request that a row answers), then their columns, each `stride` long.
#[derive(Clone)]
pub(crate) struct Codes {
    pub(crate) table: Arc<Vec<u32>>,
    pub(crate) stride: usize,
    /// The rows of the table that are meant.
    pub(crate) from: usize,
    pub(crate) rows: usize,
    /// What the columns hold.
    pub(crate) kinds: Vec<Kind>,
    pub(crate) coding: Coding,
}

/// What is wrong with a table that a device gave.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Wrong {
    /// A number that is no code.
    NoCode(u32),
    /// A row that is not above the one before it.
    Order,
}

impl Codes {
    pub(crate) fn column(&self, w: usize) -> &[u32] {
        let at = (1 + w) * self.stride + self.from;
        &self.table[at..at + self.rows]
    }

    /// Whether the numbers are codes and the rows ascend. The codes ascend as the constants do, so
    /// their order is the order of the rows.
    fn check(&self) -> Result<(), Wrong> {
        let columns: Vec<&[u32]> = (0..self.kinds.len()).map(|w| self.column(w)).collect();
        for (column, kind) in columns.iter().zip(&self.kinds) {
            let end = match kind {
                Kind::Rank => self.coding.dictionary.len() as u32,
                Kind::Int => NONE,
            };
            // The greatest first: that is found in one pass without a branch.
            let most = in_parts(column, |_, part| part.iter().copied().max().unwrap_or(0));
            if most.iter().any(|most| *most >= end) {
                if let Some(code) = column.iter().find(|code| **code >= end) {
                    return Err(Wrong::NoCode(*code));
                }
            }
        }
        // Without a column there is one row at most.
        let Some(some) = columns.first() else {
            return if self.rows > 1 { Err(Wrong::Order) } else { Ok(()) };
        };
        let ascend = in_parts(some, |start, part| ascending(&columns, start.max(1)..start + part.len()));
        if ascend.contains(&false) { Err(Wrong::Order) } else { Ok(()) }
    }
}

/// Whether each of these rows is above the one before it, for some hundred rows at a time: by the last
/// column alone, then by the one before it unless it is equal there, and so on.
fn ascending(columns: &[&[u32]], rows: Range<usize>) -> bool {
    const PIECE: usize = 1 << 10;
    rows.clone().step_by(PIECE).all(|first| {
        let last = (first + PIECE).min(rows.end);
        let mut above = [0u32; PIECE];
        for column in columns.iter().rev() {
            let (before, here) = (&column[first - 1..last - 1], &column[first..last]);
            for ((above, x), y) in above.iter_mut().zip(before).zip(here) {
                *above = u32::from(x < y) | (u32::from(x == y) & *above);
            }
        }
        !above[..last - first].contains(&0)
    })
}

/// A constant that a column of the rows asked for must have.
enum Known {
    Code(u32),
    Term(Term),
}

impl Tuples {
    /// The given rows, in any order and with repetitions.
    pub fn from_rows(mut rows: Vec<Vec<Term>>) -> Tuples {
        rows.sort_by(|a, b| tuple_cmp(a, b));
        rows.dedup();
        Tuples::from(rows)
    }

    /// These rows, which ascend and are distinct.
    pub(crate) fn ascending(rows: Vec<Vec<Term>>) -> Tuples {
        debug_assert!(rows.windows(2).all(|pair| tuple_cmp(&pair[0], &pair[1]) == Ordering::Less));
        Tuples::from(rows)
    }

    /// The `n` rows of a table that begins with a column of zeros, with `columns` further ones of ranks in the dictionary; they
    /// ascend and are distinct.
    pub(crate) fn of_ranks(table: Vec<u32>, n: usize, columns: usize, dictionary: Arc<Dictionary>) -> Tuples {
        let kinds = vec![Kind::Rank; columns];
        let codes = Codes {
            table: Arc::new(table),
            stride: n,
            from: 0,
            rows: n,
            kinds,
            coding: Coding { dictionary },
        };
        debug_assert_eq!(codes.check(), Ok(()));
        Tuples(Held::Codes(codes))
    }

    /// The rows of one column that has these constants; or those of which the template, in which every column stands, has made these terms.
    /// The latter are in the order of the terms.
    pub(crate) fn of_set(set: Elems, by: Option<Arc<Template>>) -> Tuples {
        Tuples(Held::Set(set, by))
    }

    /// What the template makes of the rows, if they came as that set.
    pub fn as_set(&self, template: &Template) -> Option<&Elems> {
        match &self.0 {
            Held::Set(set, None) if *template == Template::Column(0) => Some(set),
            Held::Set(set, Some(by)) if **by == *template => Some(set),
            _ => None,
        }
    }

    /// Whether the rows are in the order of what a template has made of them.
    fn is_made(&self) -> bool {
        matches!(self.0, Held::Set(_, Some(_)))
    }

    /// What a device gave, if it is that.
    pub(crate) fn of_codes(codes: Codes) -> Result<Tuples, Wrong> {
        codes.check()?;
        Ok(Tuples(Held::Codes(codes)))
    }

    /// The rows as codes, if they are.
    pub(crate) fn codes(&self) -> Option<&Codes> {
        if let Held::Codes(codes) = &self.0 { Some(codes) } else { None }
    }

    /// The number of rows.
    pub fn len(&self) -> usize {
        match &self.0 {
            Held::Terms(rows) => rows.len(),
            Held::Codes(codes) => codes.rows,
            Held::Set(set, _) => set.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The number of columns; rows of terms do not tell it if there are none.
    pub fn columns(&self) -> Option<usize> {
        match &self.0 {
            Held::Terms(rows) => (!rows.is_empty()).then(|| rows.width(0)),
            Held::Codes(codes) => Some(codes.kinds.len()),
            Held::Set(_, None) => Some(1),
            Held::Set(_, Some(by)) => Some(by.columns()),
        }
    }

    /// The number of columns of row `i`.
    pub fn width(&self, i: usize) -> usize {
        match &self.0 {
            Held::Terms(rows) => rows.width(i),
            Held::Codes(codes) => codes.kinds.len(),
            Held::Set(_, by) => by.as_ref().map_or(1, |by| by.columns()),
        }
    }

    /// The constant in column `w` of row `i`; both are there.
    pub fn constant(&self, i: usize, w: usize) -> Cow<'_, Term> {
        match &self.0 {
            Held::Terms(rows) => rows.cell(i, w),
            Held::Codes(codes) => {
                let code = codes.column(w)[i];
                codes.coding.read(codes.kinds[w], code).expect("the codes were looked at when they came")
            }
            Held::Set(set, by) => {
                let made = set.get(i).expect("a row that is there");
                let constant = by.as_ref().map_or(Some(made), |by| by.read(made, w));
                Cow::Borrowed(constant.expect("a column that is there"))
            }
        }
    }

    /// The numbers of the rows that have these constants in these columns, ascending; `known` names
    /// each column once, in their order. Known first columns select a range, since the rows ascend,
    /// and the others are compared in every row of it.
    pub fn matching(&self, known: Vec<(usize, Term)>) -> Result<impl Iterator<Item = usize> + '_, String> {
        let (mut low, mut high) = (0, self.len());
        let mut rest: Vec<(usize, Known)> = Vec::new();
        for (k, (w, c)) in known.into_iter().enumerate() {
            let constant = match &self.0 {
                Held::Terms(_) | Held::Set(..) => Known::Term(c),
                Held::Codes(codes) => match codes.coding.code(codes.kinds[w], &c)? {
                    Some(code) => Known::Code(code),
                    // A constant without a code is in no row.
                    None => {
                        high = low;
                        break;
                    }
                },
            };
            if w == k && !self.is_made() {
                let (first, last) = self.range(low, high, w, &constant);
                (low, high) = (first, last);
            } else {
                rest.push((w, constant));
            }
        }
        Ok((low..high).filter(move |i| {
            rest.iter().all(|(w, constant)| self.compared(*i, *w, constant) == Ordering::Equal)
        }))
    }

    /// The constant in column `w` of row `i`, compared with the known one.
    fn compared(&self, i: usize, w: usize, known: &Known) -> Ordering {
        match (&self.0, known) {
            (Held::Codes(codes), Known::Code(code)) => codes.column(w)[i].cmp(code),
            (_, Known::Term(c)) => canon_cmp(&self.constant(i, w), c),
            (_, Known::Code(_)) => unreachable!("rows of terms are compared with terms"),
        }
    }

    /// The rows of `low..high`, which are the same in all columns before `w`, that have the constant
    /// in `w`.
    fn range(&self, low: usize, high: usize, w: usize, known: &Known) -> (usize, usize) {
        let point = |below: &dyn Fn(Ordering) -> bool| {
            let (mut from, mut to) = (low, high);
            while from < to {
                let middle = from + (to - from) / 2;
                if below(self.compared(middle, w, known)) { from = middle + 1 } else { to = middle }
            }
            from
        };
        (point(&|o| o == Ordering::Less), point(&|o| o != Ordering::Greater))
    }

    /// The rows as terms.
    pub fn rows(&self) -> Vec<Vec<Term>> {
        match &self.0 {
            Held::Terms(rows) => rows.to_rows(),
            Held::Codes(codes) => {
                let row = |i| (0..codes.kinds.len()).map(|w| self.constant(i, w).into_owned()).collect();
                (0..codes.rows).map(row).collect()
            }
            Held::Set(set, None) => set.iter().map(|c| vec![c.clone()]).collect(),
            Held::Set(set, Some(by)) => {
                let constant = |made, w| by.read(made, w).expect("a column that is there").clone();
                let row = |made| (0..by.columns()).map(|w| constant(made, w)).collect();
                let mut rows: Vec<Vec<Term>> = set.iter().map(row).collect();
                rows.sort_by(|a, b| tuple_cmp(a, b));
                rows
            }
        }
    }

    /// As [`rows`](Tuples::rows); shared if they are terms already.
    pub(crate) fn terms(&self) -> Rows {
        match &self.0 {
            Held::Terms(rows) => rows.clone(),
            Held::Codes(_) | Held::Set(..) => Table::from(self.rows()).into(),
        }
    }
}

/// Rows that are distinct and ascend already.
impl From<Rows> for Tuples {
    fn from(rows: Rows) -> Tuples {
        Tuples(Held::Terms(rows))
    }
}

impl From<Vec<Vec<Term>>> for Tuples {
    fn from(rows: Vec<Vec<Term>>) -> Tuples {
        Tuples::from(Rows::from(Table::from(rows)))
    }
}

impl PartialEq for Tuples {
    fn eq(&self, other: &Tuples) -> bool {
        if self.is_made() || other.is_made() {
            return self.rows() == other.rows();
        }
        let same = |i: usize| {
            self.width(i) == other.width(i)
                && (0..self.width(i)).all(|w| self.constant(i, w) == other.constant(i, w))
        };
        self.len() == other.len() && (0..self.len()).all(same)
    }
}

impl Eq for Tuples {}

impl fmt::Debug for Tuples {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.rows()).finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::columnar::Dictionary;

    fn constant(i: usize) -> Term {
        Term::Str(format!("c{i}").into())
    }

    /// Rows `(rank, number, rank)` as codes: every combination of `n` constants, numbers and
    /// constants whose sum is even, after one row of the table that is not meant.
    fn codes(n: usize) -> Codes {
        let constants: Vec<Vec<Term>> = (0..n).map(|i| vec![constant(i)]).collect();
        let coding = Coding { dictionary: Arc::new(Dictionary::of(constants.iter()).unwrap()) };
        let number = |j: usize| coding.code(Kind::Int, &Term::int(j as i64 - 2)).unwrap().unwrap();
        let mut rows = vec![[9, 9, 9]];
        for (i, j, k) in (0..n * n * n).map(|x| (x / n / n, x / n % n, x % n)) {
            if (i + j + k) % 2 == 0 {
                rows.push([i as u32, number(j), k as u32]);
            }
        }
        let mut table = vec![0; rows.len()];
        (0..3).for_each(|w| table.extend(rows.iter().map(|row| row[w])));
        let (stride, kinds) = (rows.len(), vec![Kind::Rank, Kind::Int, Kind::Rank]);
        Codes { table: Arc::new(table), stride, from: 1, rows: stride - 1, kinds, coding }
    }

    #[test]
    fn codes_are_read_as_the_rows_they_stand_for() {
        let coded = Tuples::of_codes(codes(5)).unwrap();
        let rows = coded.rows();
        assert_eq!(rows.len(), 63);
        assert_eq!(rows[1], [constant(0), Term::int(-2), constant(2)]);
        assert!(rows.windows(2).all(|w| tuple_cmp(&w[0], &w[1]) == Ordering::Less));
        let terms = Tuples::from(rows.clone());
        assert_eq!(coded, terms);
        assert_eq!((coded.columns(), terms.columns(), coded.width(7)), (Some(3), Some(3), 3));
        // Other rows are not the same, in any place, nor are fewer.
        for (i, w) in [(0, 0), (31, 1), (62, 2)] {
            let mut other = rows.clone();
            other[i][w] = Term::int(77);
            assert_ne!(coded, Tuples::from(other));
        }
        assert_ne!(coded, Tuples::from(rows[..62].to_vec()));
        assert_eq!(Tuples::from_rows(rows.iter().rev().chain(&rows[..9]).cloned().collect()), coded);
    }

    #[test]
    fn a_number_that_is_no_code_and_a_row_out_of_order_are_found_everywhere() {
        let good = codes(5);
        let (n, last) = (good.stride, good.stride - 1);
        let with = |at: usize, code: u32| {
            let mut table = good.table.to_vec();
            table[at] = code;
            Tuples::of_codes(Codes { table: Arc::new(table), ..good.clone() }).map(|_| ())
        };
        for i in [1, 2, 31, last] {
            assert_eq!(with(n + i, 5), Err(Wrong::NoCode(5)), "row {i}, a rank");
            assert_eq!(with(2 * n + i, NONE), Err(Wrong::NoCode(NONE)), "row {i}, a number");
            assert_eq!(with(3 * n + i, 5), Err(Wrong::NoCode(5)), "row {i}, the last column");
        }
        // The row that is not meant may hold anything.
        assert_eq!(with(n, NONE), Ok(()));
        for i in [2, 31, last] {
            let mut table = good.table.to_vec();
            (1..=3).for_each(|w| table[w * n + i] = table[w * n + i - 1]);
            let twice = Codes { table: Arc::new(table), ..good.clone() };
            assert_eq!(Tuples::of_codes(twice).map(|_| ()), Err(Wrong::Order), "row {i} twice");
        }
        assert_eq!(with(n + 31, 0), Err(Wrong::Order), "a row below the one before it");
        // In a table of several pieces, wherever two rows of it meet.
        let long: Vec<u32> = (0..5000).collect();
        let numbers = |rows: &[u32]| {
            let table = [vec![0; rows.len()], vec![0; rows.len()], rows.to_vec()].concat();
            let kinds = vec![Kind::Rank, Kind::Int];
            let (table, stride) = (Arc::new(table), rows.len());
            Tuples::of_codes(Codes { table, stride, from: 0, rows: stride, kinds, ..good.clone() })
                .map(|_| ())
        };
        assert_eq!(numbers(&long), Ok(()));
        for i in [1, 1023, 1024, 1025, 2047, 2048, 2049, 4999] {
            let mut twice = long.clone();
            twice[i] = twice[i - 1];
            assert_eq!(numbers(&twice), Err(Wrong::Order), "row {i} of 5000 twice");
        }
        // In one that several threads look at, also where their parts meet.
        let mut long: Vec<u32> = (0..150_000).collect();
        assert_eq!(numbers(&long), Ok(()));
        let mut starts = Vec::from([1, 149_999]);
        for (start, _) in in_parts(&long, |start, part| (start, part.len())) {
            starts.extend([start, start + 1].into_iter().filter(|i| *i > 0));
        }
        for i in starts {
            let right = std::mem::replace(&mut long[i], i as u32 - 1);
            assert_eq!(numbers(&long), Err(Wrong::Order), "row {i} of 150000 twice");
            long[i] = NONE;
            assert_eq!(numbers(&long), Err(Wrong::NoCode(NONE)), "row {i} of 150000");
            long[i] = right;
        }
        // Without columns there is one row at most, the empty one.
        let none = |rows| Codes {
            table: Arc::new(vec![0; 3]),
            stride: 3,
            from: 0,
            rows,
            kinds: vec![],
            ..good.clone()
        };
        assert_eq!(Tuples::of_codes(none(1)).unwrap().rows(), [Vec::<Term>::new()]);
        assert_eq!(Tuples::of_codes(none(2)).map(|_| ()), Err(Wrong::Order));
    }

    /// The rows with some constants known, against every row looked at: every choice of columns, with
    /// constants that occur, that occur in other columns only, and that have no code.
    #[test]
    fn the_rows_with_known_constants_are_found() {
        let coded = Tuples::of_codes(codes(5)).unwrap();
        let rows = coded.rows();
        let terms = Tuples::from(rows.clone());
        let values = |w: usize| -> Vec<Option<Term>> {
            let mut values = vec![None];
            values.extend((0..6).map(|i| Some(if w == 1 { Term::int(i - 3) } else { constant(i as usize) })));
            values
        };
        let mut found = 0;
        for (a, b, c) in values(0).iter().flat_map(|a| {
            values(1)
                .into_iter()
                .flat_map(move |b| values(2).into_iter().map(move |c| (a.clone(), b.clone(), c)))
        }) {
            let known: Vec<(usize, Term)> =
                [a, b, c].into_iter().enumerate().filter_map(|(w, c)| Some((w, c?))).collect();
            let expected: Vec<usize> =
                (0..rows.len()).filter(|i| known.iter().all(|(w, c)| rows[*i][*w] == *c)).collect();
            for (what, tuples) in [("codes", &coded), ("terms", &terms)] {
                let these: Vec<usize> = tuples.matching(known.clone()).unwrap().collect();
                assert_eq!(these, expected, "{what}: {known:?}");
            }
            found += expected.len();
        }
        assert!(found > 500, "{found}");
        assert_eq!(Tuples::default().matching(vec![(0, constant(1))]).unwrap().count(), 0);
    }
}
