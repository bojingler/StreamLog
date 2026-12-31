//! The rows of a table.
//!
//! A table written in a program has a few rows, and a host may hand over any: these are kept as
//! rows of terms. A table read from a file may have millions, and as rows each of them is a list of
//! its own with a term of 48 bytes for every cell. So these are kept by columns: the numbers of a
//! column as numbers, and for everything else the place of each cell's constant in a list that has
//! every constant of the column once. The lists ascend in the canonical order, so rows are compared
//! as numbers, and whoever numbers the constants of a table has to look at those of the lists alone.
//!
//! Nobody has to know which of the two it is: [`Table::cell`], [`Table::row`] and [`Table::iter`]
//! give the same for both, and tables are equal if their rows are.

use crate::ranks::{self, Cells, ranks};
use crate::term::Term;
use crate::threads::{at_once, fill_parts, in_parts, parts_for};
use std::borrow::Cow;
use std::cmp::Ordering;
use std::ops::Range;

/// Rows of constants: of a table a set, ascending in the canonical order.
#[derive(Clone, Debug)]
pub struct Table(Held);

#[derive(Clone, Debug)]
enum Held {
    Rows(Vec<Vec<Term>>),
    Columns { rows: usize, columns: Vec<Column> },
}

/// The cells of a column.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Column {
    /// Integers of 64 bits, each the term [`Term::Int`].
    Ints(Vec<i64>),
    /// For each cell the place of its constant in the list.
    Coded { codes: Vec<u32>, constants: Vec<Term> },
}

impl Column {
    pub fn len(&self) -> usize {
        match self {
            Column::Ints(numbers) => numbers.len(),
            Column::Coded { codes, .. } => codes.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The column with these cells.
    pub fn of(cells: Vec<Term>) -> Column {
        let small = |c: &Term| if let Term::Int(n) = c { n.small() } else { None };
        match cells.iter().map(small).collect() {
            Some(numbers) => Column::Ints(numbers),
            None => Column::Coded { codes: (0..cells.len()).map(|i| i as u32).collect(), constants: cells },
        }
    }

    /// The list of its constants; of a column of numbers there is none.
    pub fn constants(&self) -> &[Term] {
        match self {
            Column::Ints(_) => &[],
            Column::Coded { constants, .. } => constants,
        }
    }

    /// The constant of cell `i`.
    pub fn cell(&self, i: usize) -> Cow<'_, Term> {
        match self {
            Column::Ints(numbers) => Cow::Owned(Term::int(numbers[i])),
            Column::Coded { codes, constants } => Cow::Borrowed(&constants[codes[i] as usize]),
        }
    }

    /// The column with every number in the list of constants; the list need not ascend, and may have a number twice.
    pub fn coded(self) -> Column {
        match self {
            Column::Ints(numbers) => {
                let mut distinct = numbers.clone();
                distinct.sort_unstable();
                distinct.dedup();
                let place = |n: &i64| distinct.binary_search(n).expect("every number is there") as u32;
                let mut codes = vec![0; numbers.len()];
                fill_parts(&mut codes, |start, out| {
                    out.iter_mut().zip(&numbers[start..]).for_each(|(code, n)| *code = place(n));
                });
                Column::Coded { codes, constants: distinct.into_iter().map(Term::int).collect() }
            }
            coded => coded,
        }
    }

    /// The columns one after the other, as one whose constants ascend and are there once each. `None` if there are more
    /// constants than numbers of 32 bits.
    fn joined(mut parts: Vec<Column>) -> Option<Column> {
        if parts.iter().all(|part| matches!(part, Column::Ints(_))) {
            if parts.len() == 1 {
                return parts.pop();
            }
            let mut all = Vec::with_capacity(parts.iter().map(Column::len).sum());
            for part in parts {
                let Column::Ints(numbers) = part else { unreachable!("all of them are") };
                all.extend_from_slice(&numbers);
            }
            return Some(Column::Ints(all));
        }
        let parts: Vec<(Vec<u32>, Vec<Term>)> = parts
            .into_iter()
            .map(|part| match part.coded() {
                Column::Coded { codes, constants } => (codes, constants),
                Column::Ints(_) => unreachable!("it was coded"),
            })
            .collect();
        let lists: Vec<Cells> = parts.iter().map(|(_, constants)| Cells::Terms(constants)).collect();
        let ranked = ranks(&lists)?;
        let mut place = ranked.codes.as_slice();
        let mut codes = Vec::with_capacity(parts.iter().map(|(codes, _)| codes.len()).sum());
        for (own, constants) in &parts {
            let (here, others) = place.split_at(constants.len());
            codes.extend(own.iter().map(|code| here[*code as usize]));
            place = others;
        }
        Some(Column::Coded { codes, constants: ranked.distinct.into_iter().cloned().collect() })
    }

    /// Of these cells those at the places in `order`.
    fn picked(&self, order: &[(u64, usize)]) -> Column {
        fn pick<T: Copy + Default + Send + Sync>(from: &[T], order: &[(u64, usize)]) -> Vec<T> {
            let mut to = vec![T::default(); order.len()];
            fill_parts(&mut to, |start, to| {
                to.iter_mut().zip(&order[start..]).for_each(|(to, (_, i))| *to = from[*i]);
            });
            to
        }
        match self {
            Column::Ints(numbers) => Column::Ints(pick(numbers, order)),
            Column::Coded { codes, constants } => {
                Column::Coded { codes: pick(codes, order), constants: constants.clone() }
            }
        }
    }

    /// A number for each cell that orders the cells as the canonical order does, and how many bits the largest has. The
    /// constants ascend.
    fn keys(&self) -> (Keys<'_>, u32) {
        let (keys, most) = match self {
            Column::Ints(numbers) => {
                let ends =
                    in_parts(numbers, |_, part| (part.iter().min().copied(), part.iter().max().copied()));
                let least = ends.iter().filter_map(|(least, _)| *least).min().unwrap_or(0);
                let most = ends.iter().filter_map(|(_, most)| *most).max().unwrap_or(0);
                (Keys::Ints(numbers, least), most.wrapping_sub(least) as u64)
            }
            Column::Coded { codes, constants } => {
                (Keys::Codes(codes), constants.len().saturating_sub(1) as u64)
            }
        };
        (keys, u64::BITS - most.leading_zeros())
    }
}

#[derive(Clone, Copy)]
enum Keys<'a> {
    /// Numbers, and the least of them.
    Ints(&'a [i64], i64),
    Codes(&'a [u32]),
}

impl Keys<'_> {
    #[inline]
    fn of(&self, i: usize) -> u64 {
        match self {
            // As far above the least as it is, which has 64 bits whatever the two are.
            Keys::Ints(numbers, least) => numbers[i].wrapping_sub(*least) as u64,
            Keys::Codes(codes) => u64::from(codes[i]),
        }
    }
}

impl Default for Table {
    fn default() -> Table {
        Table(Held::Rows(Vec::new()))
    }
}

impl Table {
    /// The rows as a set: ascending in the canonical order, each once.
    pub fn of_rows(rows: Vec<Vec<Term>>) -> Table {
        Table(Held::Rows(ranks::ascending(rows)))
    }

    /// The rows of the pieces, one piece after the other, as a set. A piece has a column for each column of the table, all
    /// of one length, whose lists of constants may be in any order. (Constants as a file has them: terms with their types, which
    /// are equal in the order and different, have no place here.)
    ///
    /// # Panics
    ///
    /// If the columns are not so, or have more than 2³² different constants.
    pub fn of_pieces(pieces: Vec<Vec<Column>>) -> Table {
        let width = pieces.first().map_or(0, Vec::len);
        let len = |piece: &Vec<Column>| piece.first().map_or(0, Column::len);
        assert!(
            pieces.iter().all(|piece| piece.len() == width && piece.iter().all(|c| c.len() == len(piece))),
            "the pieces of a table have its columns, all of one length"
        );
        let rows = pieces.iter().map(len).sum();
        if rows == 0 {
            return Table::default();
        }
        let mut columns: Vec<Vec<Column>> = (0..width).map(|_| Vec::with_capacity(pieces.len())).collect();
        for piece in pieces {
            columns.iter_mut().zip(piece).for_each(|(column, part)| column.push(part));
        }
        let mut columns: Vec<Column> = columns
            .into_iter()
            .map(|parts| Column::joined(parts).expect("fewer constants than numbers of 32 bits"))
            .collect();
        let Some(order) = order(&columns, rows) else { return Table(Held::Columns { rows, columns }) };
        // One column after the other, so that only one of them is there twice.
        columns.iter_mut().for_each(|column| *column = column.picked(&order));
        Table(Held::Columns { rows: order.len(), columns })
    }

    pub fn len(&self) -> usize {
        match &self.0 {
            Held::Rows(rows) => rows.len(),
            Held::Columns { rows, .. } => *rows,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The rows, if they are kept so.
    pub fn as_rows(&self) -> Option<&[Vec<Term>]> {
        match &self.0 {
            Held::Rows(rows) => Some(rows),
            Held::Columns { .. } => None,
        }
    }

    /// The columns, if the table is kept by columns.
    pub fn as_columns(&self) -> Option<&[Column]> {
        match &self.0 {
            Held::Rows(_) => None,
            Held::Columns { columns, .. } => Some(columns),
        }
    }

    /// The number of cells of row `i`.
    pub fn width(&self, i: usize) -> usize {
        match &self.0 {
            Held::Rows(rows) => rows[i].len(),
            Held::Columns { columns, .. } => columns.len(),
        }
    }

    /// Cell `j` of row `i`.
    #[inline]
    pub fn cell(&self, i: usize, j: usize) -> Cow<'_, Term> {
        match &self.0 {
            Held::Rows(rows) => Cow::Borrowed(&rows[i][j]),
            Held::Columns { columns, .. } => columns[j].cell(i),
        }
    }

    /// The cells of row `i`.
    pub fn cells(&self, i: usize) -> impl ExactSizeIterator<Item = Cow<'_, Term>> {
        (0..self.width(i)).map(move |j| self.cell(i, j))
    }

    /// Row `i`.
    pub fn row(&self, i: usize) -> Cow<'_, [Term]> {
        match &self.0 {
            Held::Rows(rows) => Cow::Borrowed(&rows[i]),
            Held::Columns { .. } => Cow::Owned(self.cells(i).map(Cow::into_owned).collect()),
        }
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = Cow<'_, [Term]>> {
        (0..self.len()).map(|i| self.row(i))
    }

    /// The rows as terms, a copy.
    pub fn to_rows(&self) -> Vec<Vec<Term>> {
        self.iter().map(Cow::into_owned).collect()
    }

    /// The rows as terms, a copy only if they are not kept so.
    pub fn to_written(&self) -> Cow<'_, [Vec<Term>]> {
        self.as_rows().map_or_else(|| Cow::Owned(self.to_rows()), Cow::Borrowed)
    }

    /// Whether `test` holds of a constant of the table. It says the same of all integers of 64 bits, so that a column of
    /// numbers is looked at once and not number by number.
    pub fn any_constant(&self, test: impl Fn(&Term) -> bool + Sync) -> bool {
        match &self.0 {
            Held::Rows(rows) => in_parts(rows, |_, rows| rows.iter().flatten().any(&test)).contains(&true),
            Held::Columns { columns, .. } => columns.iter().any(|column| match column {
                Column::Ints(_) => test(&Term::int(0)),
                Column::Coded { constants, .. } => constants.iter().any(&test),
            }),
        }
    }

    /// What `f` makes of parts of the rows, in their order, on several threads if there are many.
    pub fn in_parts<R: Send>(&self, f: impl Fn(Range<usize>) -> R + Sync) -> Vec<R> {
        let size = self.len().div_ceil(parts_for(self.len())).max(1);
        at_once((0..self.len()).step_by(size), |from| f(from..self.len().min(from + size)))
    }
}

/// The places of the rows in the canonical order, of equal ones only one; `None` if they are so already.
fn order(columns: &[Column], rows: usize) -> Option<Vec<(u64, usize)>> {
    let keys: Vec<(Keys, u32)> = columns.iter().map(Column::keys).collect();
    let compared = |i: usize, j: usize| {
        let of_columns = keys.iter().map(|(keys, _)| keys.of(i).cmp(&keys.of(j)));
        of_columns.into_iter().find(|o| o.is_ne()).unwrap_or(Ordering::Equal)
    };
    let size = rows.div_ceil(parts_for(rows)).max(1);
    let ascend = |from: usize| (from.max(1)..rows.min(from + size)).all(|i| compared(i - 1, i).is_lt());
    if !at_once((0..rows).step_by(size), ascend).contains(&false) {
        return None;
    }
    // As many columns as have room in one word are compared at once.
    let mut bits = 0;
    let first = keys.iter().take_while(|(_, own)| {
        bits += own;
        bits <= u64::BITS
    });
    let (first, others) = keys.split_at(first.count());
    let word = |i: usize| {
        first.iter().fold(0u64, |word, (keys, bits)| word.checked_shl(*bits).unwrap_or(0) | keys.of(i))
    };
    let mut order = vec![(0, 0); rows];
    fill_parts(&mut order, |start, out| {
        out.iter_mut().zip(start..).for_each(|(place, i)| *place = (word(i), i));
    });
    order.sort_unstable();
    let rest = |i: usize| others.iter().map(move |(keys, _)| keys.of(i));
    if !others.is_empty() {
        for run in order.chunk_by_mut(|(a, _), (b, _)| a == b).filter(|run| run.len() > 1) {
            run.sort_unstable_by(|(_, i), (_, j)| rest(*i).cmp(rest(*j)));
        }
    }
    order.dedup_by(|(a, i), (b, j)| a == b && rest(*i).eq(rest(*j)));
    Some(order)
}

/// These rows, in the order they have.
impl From<Vec<Vec<Term>>> for Table {
    fn from(rows: Vec<Vec<Term>>) -> Table {
        Table(Held::Rows(rows))
    }
}

impl PartialEq for Table {
    fn eq(&self, other: &Table) -> bool {
        match (&self.0, &other.0) {
            (Held::Rows(a), Held::Rows(b)) => a == b,
            _ => {
                self.len() == other.len()
                    && (0..self.len())
                        .all(|i| self.width(i) == other.width(i) && self.cells(i).eq(other.cells(i)))
            }
        }
    }
}

impl Eq for Table {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rat::Number;
    use crate::term::canon_cmp;

    /// Numbers that look like chance and are the same on every run.
    struct Draw(u64);

    impl Draw {
        fn below(&mut self, n: usize) -> usize {
            self.0 = self.0.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            ((self.0 >> 33) % n as u64) as usize
        }
    }

    /// Constants of one type each, near each other and at the ends of what a word holds.
    fn constants(kind: usize) -> Vec<Term> {
        let strings = ["", "a", "ab", "b", "é", "a longer string than fits", "a longer string than fitt"];
        match kind {
            0 => [0, 1, -1, 7, 255, 256].map(Term::int).to_vec(),
            1 => [i64::MIN, i64::MAX, 0, -1, i64::MIN + 1].map(Term::int).to_vec(),
            2 => strings.map(|s| Term::Str(s.into())).to_vec(),
            3 => ["red", "green", "blue"].iter().zip(0..).map(|(c, i)| Term::constant(c, i)).collect(),
            _ => {
                let half = Number::make(&1.into(), &2.into()).expect("no zero below");
                vec![Term::int(2), Term::number(half), Term::int(-3)]
            }
        }
    }

    /// The column of these cells: numbers as such where all are and `plain` says so, else a list in the order in which
    /// the constants come, some of them twice.
    fn column(cells: &[Term], plain: bool, draw: &mut Draw) -> Column {
        let numbers = cells.iter().map(|c| if let Term::Int(n) = c { n.small() } else { None });
        if let (true, Some(numbers)) = (plain, numbers.collect()) {
            return Column::Ints(numbers);
        }
        let mut constants: Vec<Term> = Vec::new();
        let code = |c: &Term| {
            let known = constants.iter().position(|k| k == c).filter(|_| draw.below(4) > 0);
            known.unwrap_or_else(|| {
                constants.push(c.clone());
                constants.len() - 1
            }) as u32
        };
        Column::Coded { codes: cells.iter().map(code).collect(), constants }
    }

    #[test]
    fn a_table_by_columns_has_the_rows_of_one_by_rows() {
        let mut draw = Draw(1);
        for case in 0..400 {
            let kinds: Vec<Vec<Term>> = (0..1 + draw.below(4)).map(|_| constants(draw.below(5))).collect();
            let many = [0, 1, 6, 60, 2000][draw.below(5)];
            let rows: Vec<Vec<Term>> =
                (0..many).map(|_| kinds.iter().map(|k| k[draw.below(k.len())].clone()).collect()).collect();
            let size = 1 + draw.below(many + 1);
            let plain: Vec<bool> = kinds.iter().map(|_| draw.below(4) > 0).collect();
            let pieces = rows.chunks(size).map(|rows| {
                let cells = |j: usize| rows.iter().map(|row| row[j].clone()).collect::<Vec<_>>();
                (0..kinds.len())
                    .map(|j| column(&cells(j), plain[j] || draw.below(2) == 0, &mut draw))
                    .collect()
            });
            let by_columns = Table::of_pieces(pieces.collect());
            let by_rows = Table::of_rows(rows.clone());
            assert_eq!(by_columns, by_rows, "case {case}");
            assert_eq!(by_rows, by_columns, "case {case}");
            assert_eq!(by_columns.to_rows(), by_rows.as_rows().expect("kept so"), "case {case}");
            assert_eq!(by_columns.as_columns().is_none(), many == 0, "case {case}");
            // The lists ascend and have nothing twice.
            for column in by_columns.as_columns().into_iter().flatten() {
                if let Column::Coded { constants, .. } = column {
                    assert!(constants.is_sorted_by(|a, b| canon_cmp(a, b).is_lt()), "case {case}");
                }
            }
            for (i, row) in by_rows.iter().enumerate() {
                assert_eq!(by_columns.row(i), row);
                assert!(row.iter().enumerate().all(|(j, c)| *by_columns.cell(i, j) == *c));
            }
            let tests: [fn(&Term) -> bool; 3] = [
                |c| *c == Term::Str("ab".into()),
                |c| matches!(c, Term::Int(_)),
                |c| matches!(c, Term::Rat(_)),
            ];
            for test in tests {
                assert_eq!(by_columns.any_constant(test), by_rows.any_constant(test), "case {case}");
            }
            // A row fewer, or another cell, is another table.
            if let Some(last) = by_rows.len().checked_sub(1) {
                let mut fewer = by_rows.to_rows();
                let mut row = fewer.pop().expect("there is one");
                assert_ne!(by_columns, Table::from(fewer.clone()), "case {case}");
                assert_ne!(Table::from(fewer.clone()), by_columns, "case {case}");
                *row.last_mut().expect("a cell") = Term::Str("another".into());
                fewer.push(row);
                assert_ne!(by_columns, Table::from(fewer), "case {case}, row {last}");
            }
        }
    }

    #[test]
    fn many_rows_are_sorted_on_several_threads_and_the_parts_cover_them() {
        let n = 200_000;
        let numbers = |f: fn(i64) -> i64| Column::Ints((0..n).map(f).collect());
        let texts = |f: fn(i64) -> i64| Column::Coded {
            codes: (0..n).map(|i| f(i) as u32).collect(),
            constants: (0..1000).map(|i| Term::Str(format!("t{}", 999 - i).into())).collect(),
        };
        let piece = || vec![numbers(|i| i * 7919 % 500), texts(|i| i % 1000), numbers(|i| i % 3 - 1)];
        let table = Table::of_pieces(vec![piece(), piece()]);
        let rows = [piece(), piece()]
            .into_iter()
            .flat_map(|piece| Table(Held::Columns { rows: n as usize, columns: piece }).to_rows());
        assert_eq!(table, Table::of_rows(rows.collect()));
        let parts = table.in_parts(|part| part);
        assert_eq!(parts.iter().map(ExactSizeIterator::len).sum::<usize>(), table.len());
        assert!(parts.windows(2).all(|two| two[0].end == two[1].start));
    }

    #[test]
    fn two_rows_in_the_wrong_order_are_seen_wherever_they_stand() {
        let n = 100_000;
        let size = n / parts_for(n);
        let sorted = Table::of_pieces(vec![vec![Column::Ints((0..n as i64).collect())]]);
        // At the ends, and all around the places where the part of one thread may end.
        let near = (1..=parts_for(n)).flat_map(|k| (k * size).saturating_sub(4)..k * size + 4);
        for i in near.chain([0]).filter(|i| i + 1 < n) {
            let mut numbers: Vec<i64> = (0..n as i64).collect();
            numbers.swap(i, i + 1);
            assert!(Table::of_pieces(vec![vec![Column::Ints(numbers)]]) == sorted, "row {i}");
        }
    }

    #[test]
    fn numbers_as_far_apart_as_can_be_are_in_order() {
        let ends = vec![i64::MAX, 0, i64::MIN, -1, i64::MAX, 1];
        let table = Table::of_pieces(vec![vec![Column::Ints(ends.clone()), Column::Ints(ends)]]);
        let firsts: Vec<Term> = table.iter().map(|row| row[0].clone()).collect();
        assert_eq!(firsts, [i64::MIN, -1, 0, 1, i64::MAX].map(Term::int));
    }

    #[test]
    #[should_panic(expected = "all of one length")]
    fn columns_of_other_lengths_are_no_table() {
        Table::of_pieces(vec![vec![Column::Ints(vec![1, 2]), Column::Ints(vec![1])]]);
    }
}
