//! The rows of the file a table is read from (docs/reference/files.md, *Tables read from files*), as the
//! program takes them: as terms, from the start.
//!
//! [`crate::data`] says what a cell stands for, and where a wrong one is. Its terms of the source
//! hold a position and a string of its own for each cell, and a file may have millions of rows. So
//! the loader reads them here into columns ([`streamlog_core::Column`]): numbers stay numbers, a
//! string that a file holds again and again is one string in memory, and the names of constants,
//! whose declarations it does not know yet, are listed once each, with the place where they stand
//! first. The lines of a large file are read in several pieces, each on
//! a thread of its own; the rows, and the first thing wrong, are the same for any number of them.

use crate::ast::STerm;
use crate::data::{Column as Kind, Format, cell_term, json_rows, jsonl_rows, tsv_lines};
use crate::lexer::{Diag, Pos};
use crate::lower::rational;
use std::collections::HashMap;
use streamlog_core::hash::Seed;
use streamlog_core::threads::{at_once, parts_for};
use streamlog_core::{Column, Integer, Term, Text};

/// The rows read from a file: its pieces in their order.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct FileRows {
    pub pieces: Vec<Piece>,
}

/// The rows of some lines of a file.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Piece {
    /// The cells of each column. Those of a data type have no constants until the lowering puts them there: the code of a
    /// cell is the place of its name among the names of its column.
    pub columns: Vec<Column>,
    /// The names in the columns of data types, once for each column, as they come in the file.
    pub names: Vec<Named>,
}

/// A name in a column of a data type, and where it stands first.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Named {
    pub column: usize,
    pub name: String,
    pub pos: Pos,
}

/// The rows of a text in this format, each cell read at the kind of its column.
pub(crate) fn read(format: Format, text: &str, columns: &[Kind], file: u32) -> Result<FileRows, Diag> {
    // A row may stand on several lines only in JSON.
    let parts = if format == Format::Json { 1 } else { parts_for(text.len() / ROW) };
    read_in(format, &pieces(text, parts), columns, file)
}

/// The rows of a text that was cut into these pieces.
fn read_in(format: Format, pieces: &[&str], columns: &[Kind], file: u32) -> Result<FileRows, Diag> {
    let taken = |rows: Vec<Vec<STerm>>, reader: &mut Reader| rows.into_iter().for_each(|row| reader.row(row));
    read_lines(pieces, columns, |text, reader| match format {
        Format::Tsv => tsv_lines(text, columns, file, |cells, pos| {
            cells.iter().enumerate().try_for_each(|(j, cell)| reader.cell(j, cell, || pos(j)))
        }),
        Format::Jsonl => jsonl_rows(text, columns, file).map(|rows| taken(rows, reader)),
        Format::Json => json_rows(text, columns, file).map(|rows| taken(rows, reader)),
    })
}

/// About how many bytes a row has, or more: a file is cut into pieces as if it had so many.
const ROW: usize = 16;

/// The text in so many pieces, or fewer, of about one length, each but the last with the end of
/// its last line.
fn pieces(text: &str, parts: usize) -> Vec<&str> {
    let size = text.len().div_ceil(parts).max(1);
    let mut pieces = Vec::with_capacity(parts);
    let mut rest = text;
    while rest.len() > size {
        let Some(end) = rest.as_bytes()[size..].iter().position(|b| *b == b'\n') else { break };
        let (piece, after) = rest.split_at(size + end + 1);
        pieces.push(piece);
        rest = after;
    }
    pieces.push(rest);
    pieces
}

/// The rows of these pieces of a file, each read by `read`, for which the first line of its piece
/// is line 1.
fn read_lines(
    pieces: &[&str],
    columns: &[Kind],
    read: impl Fn(&str, &mut Reader) -> Result<(), Diag> + Sync,
) -> Result<FileRows, Diag> {
    let done = at_once(pieces, |text| {
        let mut reader = Reader::new(columns);
        let rows = read(text, &mut reader).map(|()| reader.piece());
        (rows, text.bytes().filter(|b| *b == b'\n').count())
    });
    let mut out = FileRows { pieces: Vec::with_capacity(done.len()) };
    let mut above = 0;
    for (rows, lines) in done {
        let below =
            |pos: Pos| Pos { line: pos.line.saturating_add(u32::try_from(above).unwrap_or(u32::MAX)), ..pos };
        let mut piece = rows.map_err(|d| Diag { pos: d.pos.map(below), ..d })?;
        piece.names.iter_mut().for_each(|named| named.pos = below(named.pos));
        out.pieces.push(piece);
        above += lines;
    }
    Ok(out)
}

/// What reads the cells of a piece.
struct Reader<'c> {
    kinds: &'c [Kind],
    columns: Vec<Read>,
    names: Vec<Named>,
}

/// What was read of a column.
struct Read {
    cells: Column,
    /// The codes of the names, of the strings and of the numbers met. A column has one of the three.
    names: HashMap<String, u32, Seed>,
    strings: HashMap<Text, u32, Seed>,
    numbers: HashMap<Term, u32, Seed>,
    /// How many of its constants had been met before, and how many not.
    met: (usize, usize),
}

impl Read {
    /// Another cell with the constant of this code.
    fn again(&mut self, code: u32) {
        self.met.0 += 1;
        if let Column::Coded { codes, .. } = &mut self.cells {
            codes.push(code);
        }
    }

    /// Whether its constants are nearly all different, as in a column of names that are each written once: remembering
    /// them costs time and memory.
    fn differ(&self) -> bool {
        /// So many new constants of a column are remembered, whatever comes again.
        const TRIED: usize = 1 << 14;
        let (again, new) = self.met;
        new > TRIED && again < new / 4
    }

    /// Another cell with a constant that is put into the list: its code.
    fn listed(&mut self, constant: Term) -> u32 {
        let Column::Coded { codes, constants } = &mut self.cells else { unreachable!("it has a list") };
        let code = u32::try_from(constants.len()).expect("fewer constants than numbers of 32 bits");
        constants.push(constant);
        codes.push(code);
        code
    }

    fn string(&mut self, s: &str) {
        if self.differ() {
            self.listed(Term::Str(s.into()));
            return;
        }
        if let Some(code) = self.strings.get(s).copied() {
            return self.again(code);
        }
        let string: Text = s.into();
        let code = self.listed(Term::Str(string.clone()));
        self.strings.insert(string, code);
        self.met.1 += 1;
    }

    fn number(&mut self, number: Term) {
        if let (Column::Ints(numbers), Term::Int(n)) = (&mut self.cells, &number) {
            if let Some(n) = n.small() {
                return numbers.push(n);
            }
        }
        // The first that is no integer of 64 bits: from now on the column has a list.
        if matches!(self.cells, Column::Ints(_)) {
            self.cells = std::mem::replace(&mut self.cells, Column::Ints(Vec::new())).coded();
            if let Column::Coded { constants, .. } = &self.cells {
                self.numbers = constants.iter().cloned().zip(0..).collect();
            }
        }
        if self.differ() {
            self.listed(number);
            return;
        }
        if let Some(code) = self.numbers.get(&number).copied() {
            return self.again(code);
        }
        let code = self.listed(number.clone());
        self.numbers.insert(number, code);
        self.met.1 += 1;
    }
}

impl<'c> Reader<'c> {
    fn new(kinds: &'c [Kind]) -> Reader<'c> {
        let seed = Seed::default();
        let column = |kind: &Kind| Read {
            cells: match kind {
                Kind::Int | Kind::Rat => Column::Ints(Vec::new()),
                Kind::Str | Kind::Constant => Column::Coded { codes: Vec::new(), constants: Vec::new() },
            },
            names: HashMap::with_hasher(seed),
            strings: HashMap::with_hasher(seed),
            numbers: HashMap::with_hasher(seed),
            met: (0, 0),
        };
        Reader { kinds, columns: kinds.iter().map(column).collect(), names: Vec::new() }
    }

    fn piece(self) -> Piece {
        Piece { columns: self.columns.into_iter().map(|column| column.cells).collect(), names: self.names }
    }

    /// Reads a cell of column `j`.
    fn cell(&mut self, j: usize, cell: &str, pos: impl Fn() -> Pos) -> Result<(), Diag> {
        // What most cells are, and what needs no place in the file.
        let column = &mut self.columns[j];
        match self.kinds[j] {
            Kind::Int => {
                if let Some(n) = Integer::parse(cell) {
                    column.number(Term::Int(n));
                    return Ok(());
                }
            }
            Kind::Str if !cell.contains('\\') => {
                column.string(cell);
                return Ok(());
            }
            Kind::Constant => {
                if let Some(code) = column.names.get(cell).copied() {
                    column.again(code);
                    return Ok(());
                }
            }
            _ => {}
        }
        self.term(j, cell_term(cell, self.kinds[j], pos())?);
        Ok(())
    }

    fn row(&mut self, row: Vec<STerm>) {
        row.into_iter().enumerate().for_each(|(j, t)| self.term(j, t));
    }

    /// Another cell of column `j`, as [`crate::data`] reads it.
    fn term(&mut self, j: usize, t: STerm) {
        let column = &mut self.columns[j];
        match t {
            STerm::Int(n, _) => column.number(Term::Int(n)),
            STerm::Rat(n, d, _) => column.number(rational(&n, &d)),
            STerm::Str(s, _) => column.string(&s),
            STerm::Ident(name, pos) => {
                if let Some(code) = column.names.get(&name).copied() {
                    return column.again(code);
                }
                let code = column.names.len() as u32;
                if let Column::Coded { codes, .. } = &mut column.cells {
                    codes.push(code);
                }
                column.names.insert(name.clone(), code);
                self.names.push(Named { column: j, name, pos });
            }
            _ => unreachable!("a cell is a literal or the name of a constant"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const COLUMNS: [Kind; 4] = [Kind::Int, Kind::Str, Kind::Rat, Kind::Constant];

    /// The rows as [`crate::data`] reads them, with a name in place of each constant.
    fn plainly(format: Format, text: &str) -> Result<Vec<Vec<Result<Term, String>>>, Diag> {
        let rows = format.rows(text, &COLUMNS, 3)?;
        let term = |t| match t {
            STerm::Int(n, _) => Ok(Term::Int(n)),
            STerm::Rat(n, d, _) => Ok(rational(&n, &d)),
            STerm::Str(s, _) => Ok(Term::Str(s.as_str().into())),
            STerm::Ident(name, _) => Err(name),
            other => panic!("{other:?} is no cell"),
        };
        Ok(rows.into_iter().map(|row| row.into_iter().map(term).collect()).collect())
    }

    fn named(rows: FileRows) -> Vec<Vec<Result<Term, String>>> {
        let mut out = Vec::new();
        for Piece { columns, names } in rows.pieces {
            assert!(names.iter().all(|named| COLUMNS[named.column] == Kind::Constant));
            let cell = |i: usize, j: usize| match &columns[j] {
                Column::Coded { codes, constants } if COLUMNS[j] == Kind::Constant => {
                    assert!(constants.is_empty());
                    let mut own = names.iter().filter(|named| named.column == j);
                    Err(own.nth(codes[i] as usize).expect("a place").name.clone())
                }
                column => Ok(column.cell(i).into_owned()),
            };
            out.extend((0..columns[0].len()).map(|i| (0..COLUMNS.len()).map(|j| cell(i, j)).collect()));
        }
        out
    }

    /// Texts of this format read in every number of pieces, against the rows and the messages of
    /// [`crate::data`]; how many were taken and how many refused.
    fn compared(format: Format, lines: &[&str], wrong: &[&str]) -> (usize, usize) {
        let mut state = 11u64;
        let mut below = |n: usize| {
            state = state.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(0x1405_7B7E_F767_814F);
            (state >> 33) as usize % n
        };
        let (mut taken, mut refused) = (0, 0);
        for _ in 0..600 {
            let mut text = String::new();
            for _ in 0..below(12) {
                let line = if below(20) == 0 { wrong[below(wrong.len())] } else { lines[below(lines.len())] };
                text.push_str(line);
                text.push_str(["\n", "\n", "\r\n"][below(3)]);
            }
            if below(3) == 0 {
                text.truncate(text.trim_end().len());
            }
            let expected = plainly(format, &text);
            taken += usize::from(expected.is_ok());
            refused += usize::from(expected.is_err());
            for parts in 1..9 {
                let cut = pieces(&text, parts);
                assert_eq!(cut.concat(), text);
                assert!(cut.len() <= parts);
                let read = read_in(format, &cut, &COLUMNS, 3);
                if let Ok(rows) = &read {
                    let first = |j, name: &str| {
                        let all = format.rows(&text, &COLUMNS, 3).expect("read above");
                        all.into_iter().find_map(|row| match &row[j] {
                            STerm::Ident(n, pos) if n == name => Some(*pos),
                            _ => None,
                        })
                    };
                    if let Some(named) = rows.pieces.iter().find_map(|piece| piece.names.first()) {
                        assert_eq!(Some(named.pos), first(named.column, &named.name), "{text:?}");
                    }
                }
                assert_eq!(read.map(named), expected, "{parts} pieces of {text:?}");
            }
        }
        (taken, refused)
    }

    #[test]
    fn lines_with_tabs_are_read_as_by_the_plain_reader_in_every_number_of_pieces() {
        let lines = [
            "1\ta\t1/2\tred",
            "-9223372036854775809\t\t3\tblue",
            "0\tx\\ty\\\\\t0.25\tred",
            "12\té😀\t-1/3\tgreen",
            "",
            "# no row",
        ];
        let wrong = [
            "007\ta\t1\tred",
            "+1\ta\t1\tred",
            " 1\ta\t1\tred",
            "1\té\\q\t1\tred",
            "1\ta\tx\tred",
            "1\ta\t1\t9red",
            "1\ta\t1",
            "\t\t\t",
        ];
        let (taken, refused) = compared(Format::Tsv, &lines, &wrong);
        assert!(taken > 100 && refused > 100, "{taken} taken, {refused} refused");
    }

    #[test]
    fn json_is_read_as_by_the_plain_reader_in_every_number_of_pieces() {
        let lines = [
            r#"[1, "a", 0.5, "red"]"#,
            r#"[-9223372036854775809, "é\u0041\n", {"rat": "1/3"}, "blue"]"#,
            r#"  [0, "", 3, "red"] "#,
            "",
            " \t",
        ];
        let wrong = [r#"[1, "a", 0.5]"#, r#"[1, 2, 3, "red"]"#, r#"{"é": 1}"#, "[1, ", r#"[1, "a", 1, "9"]"#];
        let (taken, refused) = compared(Format::Jsonl, &lines, &wrong);
        assert!(taken > 100 && refused > 100, "{taken} taken, {refused} refused");
        let text = r#"[[1, "a", 0.5, "red"],
            [2, "a", {"rat": "1/3"}, "blue"], [2, "b", 1, "red"]]"#;
        let rows = read(Format::Json, text, &COLUMNS, 3).map(named);
        assert_eq!(rows, plainly(Format::Json, text));
        assert_eq!(rows.map(|rows| rows.len()), Ok(3));
    }

    /// A column whose strings are nearly all different, and one with few: neither what is
    /// remembered nor that it stops being remembered changes a row.
    #[test]
    fn strings_are_the_same_whether_remembered_or_not() {
        let text: String = (0..40_000).map(|i| format!("name {i}\tgroup {}\n", i % 7)).collect();
        let columns = [Kind::Str; 2];
        let mut reader = Reader::new(&columns);
        for (i, line) in text.lines().enumerate() {
            for (j, cell) in line.split('\t').enumerate() {
                reader.columns[j].string(cell);
                assert_eq!(*reader.columns[j].cells.cell(i), Term::Str(cell.into()), "row {i}");
            }
        }
        let met = [0, 1].map(|j: usize| reader.columns[j].met);
        assert!(met[0].1 < 20_000 && met[1] == (39_993, 7), "{met:?}");
        let rows = read_in(Format::Tsv, &pieces(&text, 5), &columns, 0).expect("strings");
        assert_eq!(rows.pieces.len(), 5);
        assert_eq!(rows.pieces.iter().map(|piece| piece.columns[0].len()).sum::<usize>(), 40_000);
    }
}
