//! The rows of the file a table is read from (docs/syntax.md, *Tables read from files*), as the
//! program takes them: as terms, from the start.
//!
//! [`crate::data`] says what a cell stands for, and where a wrong one is. Its terms of the source
//! hold a position and a string of its own for each cell, and a file may have millions of rows. So
//! the loader reads them here: a string that a file holds again and again is one string in memory,
//! and the names of constants, whose declarations it does not know yet, are listed once each, with
//! the place where they stand first. The lines of a large file are read in several pieces, each on
//! a thread of its own; the rows, and the first thing wrong, are the same for any number of them.

use crate::ast::STerm;
use crate::data::{Column, Format, cell_term, json_rows, jsonl_rows, tsv_lines};
use crate::lexer::{Diag, Pos};
use crate::lower::rational;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;
use streamlog_core::hash::Seed;
use streamlog_core::threads::{at_once, parts_for};
use streamlog_core::{Integer, Term};

/// The rows read from a file: its pieces in their order.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct FileRows {
    pub pieces: Vec<Piece>,
}

/// The rows of some lines of a file.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Piece {
    /// The cells in columns of data types are numbers until the lowering puts the constants there:
    /// each the place of its name in `names`.
    pub rows: Vec<Vec<Term>>,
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
pub(crate) fn read(format: Format, text: &str, columns: &[Column], file: u32) -> Result<FileRows, Diag> {
    match format {
        Format::Tsv => read_lines(&pieces(text, parts_for(text.len() / ROW)), columns, |text, reader| {
            tsv_lines(text, columns, file, |cells, pos| {
                let mut row = Vec::with_capacity(cells.len());
                for (j, cell) in cells.iter().enumerate() {
                    row.push(reader.cell(j, cell, || pos(j))?);
                }
                reader.piece.rows.push(row);
                Ok(())
            })
        }),
        Format::Jsonl => read_lines(&pieces(text, parts_for(text.len() / ROW)), columns, |text, reader| {
            jsonl_rows(text, columns, file).map(|rows| rows.into_iter().for_each(|row| reader.row(row)))
        }),
        Format::Json => read_lines(&[text], columns, |text, reader| {
            json_rows(text, columns, file).map(|rows| rows.into_iter().for_each(|row| reader.row(row)))
        }),
    }
}

/// About how many bytes a row has, or more: a file is cut into pieces as if it had so many.
const ROW: usize = 16;

/// The text in so many pieces, or fewer, of about one length, each but the last with the end of
/// its last line.
fn pieces(text: &str, parts: usize) -> Vec<&str> {
    let size = text.len().div_ceil(parts).max(1);
    let mut pieces = Vec::with_capacity(parts);
    let mut rest = text;
    while rest.len() > size
        && let Some(end) = rest.as_bytes()[size..].iter().position(|b| *b == b'\n')
    {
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
    columns: &[Column],
    read: impl Fn(&str, &mut Reader) -> Result<(), Diag> + Sync,
) -> Result<FileRows, Diag> {
    let done = at_once(pieces, |text| {
        let mut reader = Reader::new(columns);
        let rows = read(text, &mut reader).map(|()| reader.piece);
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
    columns: &'c [Column],
    piece: Piece,
    /// For each column the places of its names in the piece's list.
    names: Vec<HashMap<String, usize, Seed>>,
    /// The strings met.
    strings: HashSet<Arc<str>, Seed>,
    /// For each column how many of its strings had been met before, and how many not.
    met: Vec<(usize, usize)>,
}

impl<'c> Reader<'c> {
    fn new(columns: &'c [Column]) -> Reader<'c> {
        let seed = Seed::default();
        Reader {
            columns,
            piece: Piece::default(),
            names: vec![HashMap::with_hasher(seed); columns.len()],
            strings: HashSet::with_hasher(seed),
            met: vec![(0, 0); columns.len()],
        }
    }

    /// The term a cell of column `j` stands for.
    fn cell(&mut self, j: usize, cell: &str, pos: impl Fn() -> Pos) -> Result<Term, Diag> {
        // What most cells are, and what needs no place in the file.
        match self.columns[j] {
            Column::Int => {
                if let Some(n) = Integer::parse(cell) {
                    return Ok(Term::Int(n));
                }
            }
            Column::Str if !cell.contains('\\') => return Ok(self.string(j, cell)),
            Column::Constant => {
                if let Some(at) = self.names[j].get(cell) {
                    return Ok(place(*at));
                }
            }
            _ => {}
        }
        cell_term(cell, self.columns[j], pos()).map(|t| self.term(j, t))
    }

    fn row(&mut self, row: Vec<STerm>) {
        let row = row.into_iter().enumerate().map(|(j, t)| self.term(j, t)).collect();
        self.piece.rows.push(row);
    }

    /// The term of a cell of column `j` as [`crate::data`] reads it.
    fn term(&mut self, j: usize, t: STerm) -> Term {
        match t {
            STerm::Int(n, _) => Term::Int(n),
            STerm::Rat(n, d, _) => rational(&n, &d),
            STerm::Str(s, _) => self.string(j, &s),
            STerm::Ident(name, pos) => {
                if let Some(at) = self.names[j].get(&name) {
                    return place(*at);
                }
                let at = self.piece.names.len();
                self.names[j].insert(name.clone(), at);
                self.piece.names.push(Named { column: j, name, pos });
                place(at)
            }
            _ => unreachable!("a cell is a literal or the name of a constant"),
        }
    }

    /// A string of column `j`: the one met before, if there was one.
    fn string(&mut self, j: usize, s: &str) -> Term {
        /// So many new strings of a column are remembered, whatever comes again.
        const TRIED: usize = 1 << 14;
        let (again, new) = &mut self.met[j];
        // A column of names that are each written once: remembering them costs time and memory.
        if *new > TRIED && *again < *new / 4 {
            return Term::Str(s.into());
        }
        if let Some(met) = self.strings.get(s) {
            *again += 1;
            return Term::Str(met.clone());
        }
        *new += 1;
        let string: Arc<str> = s.into();
        self.strings.insert(string.clone());
        Term::Str(string)
    }
}

/// What a cell holds that will be the constant whose name is there in the list.
fn place(at: usize) -> Term {
    Term::int(at as i64)
}
