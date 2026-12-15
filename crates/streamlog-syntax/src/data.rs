//! Tables read from files (docs/syntax.md, *Tables read from files*): the encoding of a data
//! file and its rows, read at the types of the table's columns.
//!
//! A file is decoded to Unicode scalar values first: its byte order mark decides the
//! encoding, else the encoding its declaration names, else UTF-8. A byte sequence that is no
//! scalar value is an error, never a replacement character, since a string read must be the
//! string written (§1.2). The rows are then read from the text, each cell at the type of its
//! column, into the terms a row written in the declaration would be, so that every check of
//! a written row applies to them.

use crate::ast::{STerm, STy};
use crate::lexer::{Diag, Pos, is_ident_continue, is_ident_start};
use streamlog_core::Integer;

/// The encodings of a data file: UTF-8, the standard, and UTF-16 and UTF-32 in both byte
/// orders. There are no others (the owner's decision of 2026-12-15).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Encoding {
    Utf8,
    Utf16Le,
    Utf16Be,
    Utf32Le,
    Utf32Be,
}

impl Encoding {
    /// The names a declaration may give, in the order they are listed in messages.
    pub const NAMES: &'static str = "utf-8, utf-16le, utf-16be, utf-32le, utf-32be";

    pub fn name(self) -> &'static str {
        match self {
            Encoding::Utf8 => "utf-8",
            Encoding::Utf16Le => "utf-16le",
            Encoding::Utf16Be => "utf-16be",
            Encoding::Utf32Le => "utf-32le",
            Encoding::Utf32Be => "utf-32be",
        }
    }

    /// The encoding of a name, in any case; `utf8` is `utf-8`.
    pub fn parse(name: &str) -> Option<Encoding> {
        match name.to_ascii_lowercase().as_str() {
            "utf-8" | "utf8" => Some(Encoding::Utf8),
            "utf-16le" => Some(Encoding::Utf16Le),
            "utf-16be" => Some(Encoding::Utf16Be),
            "utf-32le" => Some(Encoding::Utf32Le),
            "utf-32be" => Some(Encoding::Utf32Be),
            _ => None,
        }
    }

    /// The byte order mark at the start of a file, with its length. UTF-32LE is tested
    /// before UTF-16LE, whose mark is its prefix.
    pub fn of_mark(bytes: &[u8]) -> Option<(Encoding, usize)> {
        if bytes.starts_with(&[0xFF, 0xFE, 0, 0]) {
            Some((Encoding::Utf32Le, 4))
        } else if bytes.starts_with(&[0, 0, 0xFE, 0xFF]) {
            Some((Encoding::Utf32Be, 4))
        } else if bytes.starts_with(&[0xEF, 0xBB, 0xBF]) {
            Some((Encoding::Utf8, 3))
        } else if bytes.starts_with(&[0xFF, 0xFE]) {
            Some((Encoding::Utf16Le, 2))
        } else if bytes.starts_with(&[0xFE, 0xFF]) {
            Some((Encoding::Utf16Be, 2))
        } else {
            None
        }
    }
}

/// Why a file could not be decoded: at which byte, and the text decoded before it (for the
/// line and column of the message).
#[derive(Debug)]
pub struct DecodeError {
    pub offset: usize,
    pub msg: String,
    pub before: String,
}

impl DecodeError {
    /// The position of the error in the file whose index is `file`: the line and column (in
    /// scalar values) after the text decoded before it.
    pub fn pos(&self, file: u32) -> Pos {
        let line = 1 + self.before.matches('\n').count();
        let col = 1 + self.before.rsplit('\n').next().map_or(0, |l| l.chars().count());
        Pos {
            line: u32::try_from(line).unwrap_or(u32::MAX),
            col: u32::try_from(col).unwrap_or(u32::MAX),
            file,
        }
    }
}

/// Decodes a file: its byte order mark decides the encoding, else `declared`, else UTF-8.
/// The mark is dropped. A mark that contradicts the declaration is an error.
pub fn decode(bytes: &[u8], declared: Option<Encoding>) -> Result<(String, Encoding), DecodeError> {
    let (encoding, start) = match (Encoding::of_mark(bytes), declared) {
        (Some((marked, _)), Some(named)) if marked != named => {
            return Err(DecodeError {
                offset: 0,
                msg: format!(
                    "the file starts with the byte order mark of {}, and its declaration says {}",
                    marked.name(),
                    named.name()
                ),
                before: String::new(),
            });
        }
        (Some((marked, len)), _) => (marked, len),
        (None, named) => (named.unwrap_or(Encoding::Utf8), 0),
    };
    let body = &bytes[start..];
    let text = match encoding {
        Encoding::Utf8 => match std::str::from_utf8(body) {
            Ok(s) => s.to_string(),
            Err(e) => {
                let good = e.valid_up_to();
                let before = String::from_utf8_lossy(&body[..good]).into_owned();
                let msg = match e.error_len() {
                    Some(_) => format!("the byte 0x{:02X} begins no UTF-8 character", body[good]),
                    None => "the file ends inside a UTF-8 character".to_string(),
                };
                return Err(DecodeError { offset: start + good, msg, before });
            }
        },
        Encoding::Utf16Le | Encoding::Utf16Be => {
            if body.len() % 2 != 0 {
                return Err(DecodeError {
                    offset: bytes.len() - 1,
                    msg: format!(
                        "a {} file has an even number of bytes; this one ends in half a unit",
                        encoding.name()
                    ),
                    before: String::new(),
                });
            }
            let units = body.chunks_exact(2).map(|b| {
                if encoding == Encoding::Utf16Le {
                    u16::from_le_bytes([b[0], b[1]])
                } else {
                    u16::from_be_bytes([b[0], b[1]])
                }
            });
            let mut text = String::with_capacity(body.len() / 2);
            let mut used = 0usize;
            for c in char::decode_utf16(units) {
                match c {
                    Ok(c) => {
                        used += c.len_utf16();
                        text.push(c);
                    }
                    Err(e) => {
                        return Err(DecodeError {
                            offset: start + 2 * used,
                            msg: format!(
                                "the UTF-16 unit 0x{:04X} is a surrogate without its partner, which is no character (a string is a sequence of scalar values, §1.2)",
                                e.unpaired_surrogate()
                            ),
                            before: text,
                        });
                    }
                }
            }
            text
        }
        Encoding::Utf32Le | Encoding::Utf32Be => {
            if body.len() % 4 != 0 {
                return Err(DecodeError {
                    offset: bytes.len() - body.len() % 4,
                    msg: format!(
                        "a {} file has a multiple of four bytes; this one ends inside a unit",
                        encoding.name()
                    ),
                    before: String::new(),
                });
            }
            let mut text = String::with_capacity(body.len() / 4);
            for (i, b) in body.chunks_exact(4).enumerate() {
                let unit = if encoding == Encoding::Utf32Le {
                    u32::from_le_bytes([b[0], b[1], b[2], b[3]])
                } else {
                    u32::from_be_bytes([b[0], b[1], b[2], b[3]])
                };
                match char::from_u32(unit) {
                    Some(c) => text.push(c),
                    None => {
                        return Err(DecodeError {
                            offset: start + 4 * i,
                            msg: format!(
                                "the UTF-32 unit 0x{unit:08X} is no Unicode scalar value (a string is a sequence of scalar values, §1.2)"
                            ),
                            before: text,
                        });
                    }
                }
            }
            text
        }
    };
    Ok((text, encoding))
}

/// The text in `encoding`, with its byte order mark first if `mark`: what [`decode`] reads
/// back as `text`.
pub fn encode(text: &str, encoding: Encoding, mark: bool) -> Vec<u8> {
    let mut out = Vec::with_capacity(text.len() + 4);
    match encoding {
        Encoding::Utf8 => {
            if mark {
                out.extend_from_slice(&[0xEF, 0xBB, 0xBF]);
            }
            out.extend_from_slice(text.as_bytes());
        }
        Encoding::Utf16Le | Encoding::Utf16Be => {
            let le = encoding == Encoding::Utf16Le;
            for u in mark.then_some(0xFEFF).into_iter().chain(text.encode_utf16()) {
                out.extend_from_slice(&if le { u.to_le_bytes() } else { u.to_be_bytes() });
            }
        }
        Encoding::Utf32Le | Encoding::Utf32Be => {
            let le = encoding == Encoding::Utf32Le;
            for u in mark.then_some(0xFEFF).into_iter().chain(text.chars().map(u32::from)) {
                out.extend_from_slice(&if le { u.to_le_bytes() } else { u.to_be_bytes() });
            }
        }
    }
    out
}

/// How a cell of a column is read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Column {
    /// `int`: a numeral, with `-` in front if negative.
    Int,
    /// `rat`: a numeral or a rational literal `n/d`.
    Rat,
    /// `string`: the raw text, with `\t`, `\n`, `\r` and `\\` for a tab, a line break, a
    /// carriage return and a backslash.
    Str,
    /// A data type: the name of one of its constants.
    Constant,
}

impl Column {
    /// The kind of a column of the type `ty`, if a file may hold it: `int`, `rat`, `string`
    /// or a data type without type arguments.
    pub fn of(ty: &STy) -> Option<Column> {
        match ty {
            STy::Named(name, args, _) if args.is_empty() => Some(match name.as_str() {
                "int" => Column::Int,
                "rat" => Column::Rat,
                "string" => Column::Str,
                _ => Column::Constant,
            }),
            _ => None,
        }
    }
}

/// The format of a data file: the declaration's `format "…"`, else the file's extension.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Format {
    /// Tab-separated: one row per line, its cells separated by tabs.
    Tsv,
    /// JSON: one array of rows, each row an array of cells.
    Json,
    /// JSON Lines: one row per line, an array of cells.
    Jsonl,
}

impl Format {
    pub const NAMES: &'static str = "tsv, json, jsonl";
    pub const EXTENSIONS: &'static str = "`.tsv`, `.tab`, `.json`, `.jsonl`, `.ndjson`";

    pub fn parse(name: &str) -> Option<Format> {
        match name.to_ascii_lowercase().as_str() {
            "tsv" | "tab" => Some(Format::Tsv),
            "json" => Some(Format::Json),
            "jsonl" | "ndjson" => Some(Format::Jsonl),
            _ => None,
        }
    }

    /// The rows of a text in this format (see [`tsv_rows`], [`json_rows`], [`jsonl_rows`]).
    pub fn rows(self, text: &str, columns: &[Column], file: u32) -> Result<Vec<Vec<STerm>>, Diag> {
        match self {
            Format::Tsv => tsv_rows(text, columns, file),
            Format::Json => json_rows(text, columns, file),
            Format::Jsonl => jsonl_rows(text, columns, file),
        }
    }

    /// The format a path's extension names: `.tsv` and `.tab` are tab-separated, `.json`
    /// is JSON, `.jsonl` and `.ndjson` are JSON Lines.
    pub fn of_path(path: &str) -> Option<Format> {
        let ext = std::path::Path::new(path).extension()?.to_str()?;
        Format::parse(ext)
    }
}

/// Reads the rows of a tab-separated text, each cell at the kind of its column, into the
/// terms of the file with index `file`. An empty line, and a line starting with `#`, is no
/// row; a line may end in `\r\n`.
pub fn tsv_rows(text: &str, columns: &[Column], file: u32) -> Result<Vec<Vec<STerm>>, Diag> {
    let mut rows = Vec::new();
    for (k, raw) in text.split('\n').enumerate() {
        let line = u32::try_from(k + 1).unwrap_or(u32::MAX);
        let raw = raw.strip_suffix('\r').unwrap_or(raw);
        if raw.is_empty() || raw.starts_with('#') {
            continue;
        }
        let cells: Vec<&str> = raw.split('\t').collect();
        if cells.len() != columns.len() {
            return Err(Diag::at(
                Pos { line, col: 1, file },
                format!(
                    "this row has {} cell(s) separated by tabs, and the table has {} column(s)",
                    cells.len(),
                    columns.len()
                ),
            ));
        }
        let mut col = 1u32;
        let mut row = Vec::with_capacity(columns.len());
        for (cell, kind) in cells.iter().zip(columns) {
            row.push(cell_term(cell, *kind, Pos { line, col, file })?);
            col =
                col.saturating_add(u32::try_from(cell.chars().count()).unwrap_or(u32::MAX)).saturating_add(1);
        }
        rows.push(row);
    }
    Ok(rows)
}

/// The term a cell stands for, at the kind of its column.
pub fn cell_term(cell: &str, kind: Column, pos: Pos) -> Result<STerm, Diag> {
    match kind {
        Column::Int => Integer::parse(cell).map(|n| STerm::Int(n, pos)).ok_or_else(|| {
            Diag::at(pos, format!("`{cell}` is not an integer: a cell of an `int` column is a numeral, with `-` in front if negative"))
        }),
        Column::Rat => {
            if let Some((n, d)) = cell.split_once('/') {
                let num = Integer::parse(n);
                let den = if d.starts_with('-') { None } else { Integer::parse(d) };
                match (num, den) {
                    (Some(num), Some(den)) if den.small() != Some(0) => Ok(STerm::Rat(num, den, pos)),
                    _ => Err(Diag::at(
                        pos,
                        format!("`{cell}` is not a rational: a cell of a `rat` column is a numeral or `n/d`, with a denominator that is not zero (§1.2)"),
                    )),
                }
            } else {
                Integer::parse(cell).map(|n| STerm::Int(n, pos)).ok_or_else(|| {
                    Diag::at(pos, format!("`{cell}` is not a rational: a cell of a `rat` column is a numeral or `n/d` (§1.2)"))
                })
            }
        }
        Column::Str => unescape(cell).map(|s| STerm::Str(s, pos)).map_err(|(i, msg)| {
            let col = pos.col.saturating_add(u32::try_from(i).unwrap_or(u32::MAX));
            Diag::at(Pos { col, ..pos }, msg)
        }),
        Column::Constant => {
            if is_name(cell) {
                Ok(STerm::Ident(cell.to_string(), pos))
            } else {
                Err(Diag::at(pos, format!("`{cell}` is not the name of a constant, which a cell of a column of a data type is")))
            }
        }
    }
}

/// A JSON value as read (RFC 8259), with where each element begins.
#[derive(Clone, PartialEq, Debug)]
pub enum Json {
    Null,
    Bool(bool),
    /// A number, as written: its text is valid JSON number syntax.
    Num(String),
    Str(String),
    Arr(Vec<(Json, Pos)>),
    Obj(Vec<(String, Json, Pos)>),
}

/// How deep arrays and objects may nest in a file that is read, so that a hostile file
/// cannot exhaust the stack.
pub const JSON_DEPTH: usize = 1000;

/// A reader of JSON text, over its UTF-8 bytes, counting lines and columns in scalar values.
struct JsonReader<'a> {
    bytes: &'a [u8],
    at: usize,
    line: u32,
    col: u32,
    file: u32,
}

impl<'a> JsonReader<'a> {
    fn new(text: &'a str, line: u32, file: u32) -> Self {
        JsonReader { bytes: text.as_bytes(), at: 0, line, col: 1, file }
    }

    fn pos(&self) -> Pos {
        Pos { line: self.line, col: self.col, file: self.file }
    }

    fn error(&self, msg: impl Into<String>) -> Diag {
        Diag::at(self.pos(), msg)
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.at).copied()
    }

    /// Moves past one byte; a column is counted at the first byte of each scalar value.
    fn bump(&mut self) {
        if let Some(b) = self.peek() {
            self.at += 1;
            if b == b'\n' {
                self.line = self.line.saturating_add(1);
                self.col = 1;
            } else if b & 0xC0 != 0x80 {
                self.col = self.col.saturating_add(1);
            }
        }
    }

    fn ws(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\n' | b'\r')) {
            self.bump();
        }
    }

    fn found(&self) -> String {
        match self.peek() {
            None => "the end of the text".to_string(),
            Some(_) => {
                let rest = std::str::from_utf8(&self.bytes[self.at..]).unwrap_or("");
                format!("`{}`", rest.chars().next().unwrap_or('?'))
            }
        }
    }

    fn value(&mut self, depth: usize) -> Result<(Json, Pos), Diag> {
        self.ws();
        let pos = self.pos();
        let value = match self.peek() {
            Some(b'[') => {
                if depth >= JSON_DEPTH {
                    return Err(
                        self.error(format!("arrays and objects nest deeper than {JSON_DEPTH} levels"))
                    );
                }
                self.bump();
                let mut items = Vec::new();
                self.ws();
                if self.peek() == Some(b']') {
                    self.bump();
                } else {
                    loop {
                        items.push(self.value(depth + 1)?);
                        self.ws();
                        match self.peek() {
                            Some(b',') => self.bump(),
                            Some(b']') => {
                                self.bump();
                                break;
                            }
                            _ => {
                                return Err(self.error(format!(
                                    "expected `,` or `]` in an array, found {}",
                                    self.found()
                                )));
                            }
                        }
                    }
                }
                Json::Arr(items)
            }
            Some(b'{') => {
                if depth >= JSON_DEPTH {
                    return Err(
                        self.error(format!("arrays and objects nest deeper than {JSON_DEPTH} levels"))
                    );
                }
                self.bump();
                let mut members = Vec::new();
                self.ws();
                if self.peek() == Some(b'}') {
                    self.bump();
                } else {
                    loop {
                        self.ws();
                        if self.peek() != Some(b'"') {
                            return Err(self.error(format!(
                                "expected a string as the key of a member, found {}",
                                self.found()
                            )));
                        }
                        let key = self.string()?;
                        self.ws();
                        if self.peek() != Some(b':') {
                            return Err(
                                self.error(format!("expected `:` after the key, found {}", self.found()))
                            );
                        }
                        self.bump();
                        let (v, at) = self.value(depth + 1)?;
                        members.push((key, v, at));
                        self.ws();
                        match self.peek() {
                            Some(b',') => self.bump(),
                            Some(b'}') => {
                                self.bump();
                                break;
                            }
                            _ => {
                                return Err(self.error(format!(
                                    "expected `,` or `}}` in an object, found {}",
                                    self.found()
                                )));
                            }
                        }
                    }
                }
                Json::Obj(members)
            }
            Some(b'"') => Json::Str(self.string()?),
            Some(b'-' | b'0'..=b'9') => Json::Num(self.number()?),
            Some(b't') => self.literal("true", Json::Bool(true))?,
            Some(b'f') => self.literal("false", Json::Bool(false))?,
            Some(b'n') => self.literal("null", Json::Null)?,
            _ => return Err(self.error(format!("expected a JSON value, found {}", self.found()))),
        };
        Ok((value, pos))
    }

    fn literal(&mut self, word: &str, value: Json) -> Result<Json, Diag> {
        if self.bytes[self.at..].starts_with(word.as_bytes()) {
            for _ in 0..word.len() {
                self.bump();
            }
            Ok(value)
        } else {
            Err(self.error(format!("expected a JSON value, found {}", self.found())))
        }
    }

    /// A number: `-? (0 | [1-9][0-9]*) (. [0-9]+)? ([eE] [+-]? [0-9]+)?`, as written.
    fn number(&mut self) -> Result<String, Diag> {
        let start = self.at;
        let digits = |r: &mut Self| {
            let from = r.at;
            while matches!(r.peek(), Some(b'0'..=b'9')) {
                r.bump();
            }
            r.at - from
        };
        if self.peek() == Some(b'-') {
            self.bump();
        }
        match self.peek() {
            Some(b'0') => self.bump(),
            Some(b'1'..=b'9') => {
                digits(self);
            }
            _ => return Err(self.error("a JSON number has a digit after its sign")),
        }
        if self.peek() == Some(b'.') {
            self.bump();
            if digits(self) == 0 {
                return Err(self.error("a JSON number has a digit after its decimal point"));
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.bump();
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.bump();
            }
            if digits(self) == 0 {
                return Err(self.error("a JSON number has a digit in its exponent"));
            }
        }
        if matches!(self.peek(), Some(b'0'..=b'9')) {
            return Err(self.error("a JSON number does not start with `0` followed by digits"));
        }
        Ok(String::from_utf8_lossy(&self.bytes[start..self.at]).into_owned())
    }

    /// A string, its escapes read: `\uXXXX` pairs of surrogates are one scalar value, and
    /// a surrogate without its partner is an error, as in a file (a string is a sequence of
    /// scalar values, §1.2).
    fn string(&mut self) -> Result<String, Diag> {
        self.bump();
        let mut out = String::new();
        loop {
            let Some(b) = self.peek() else {
                return Err(self.error("the text ends inside a string"));
            };
            match b {
                b'"' => {
                    self.bump();
                    return Ok(out);
                }
                b'\\' => {
                    let at = self.pos();
                    self.bump();
                    let Some(e) = self.peek() else {
                        return Err(self.error("the text ends inside a string"));
                    };
                    self.bump();
                    match e {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{8}'),
                        b'f' => out.push('\u{c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let hi = self.hex4()?;
                            let c = if (0xD800..0xDC00).contains(&hi) {
                                if !self.bytes[self.at..].starts_with(b"\\u") {
                                    return Err(Diag::at(
                                        at,
                                        format!(
                                            "`\\u{hi:04X}` is a surrogate without its partner, which is no character"
                                        ),
                                    ));
                                }
                                self.bump();
                                self.bump();
                                let lo = self.hex4()?;
                                if !(0xDC00..0xE000).contains(&lo) {
                                    return Err(Diag::at(
                                        at,
                                        format!(
                                            "`\\u{hi:04X}` is a surrogate without its partner, which is no character"
                                        ),
                                    ));
                                }
                                char::from_u32(
                                    0x10000 + ((u32::from(hi) - 0xD800) << 10) + (u32::from(lo) - 0xDC00),
                                )
                            } else {
                                char::from_u32(u32::from(hi))
                            };
                            match c {
                                Some(c) => out.push(c),
                                None => {
                                    return Err(Diag::at(
                                        at,
                                        format!(
                                            "`\\u{hi:04X}` is a surrogate without its partner, which is no character"
                                        ),
                                    ));
                                }
                            }
                        }
                        other => {
                            return Err(Diag::at(
                                at,
                                format!("`\\{}` is no escape of a JSON string", char::from(other)),
                            ));
                        }
                    }
                }
                0..=0x1F => {
                    return Err(self.error("a JSON string holds no control character; write it as an escape"));
                }
                _ => {
                    // Copy one scalar value, all of its bytes.
                    let start = self.at;
                    self.bump();
                    while matches!(self.peek(), Some(c) if c & 0xC0 == 0x80) {
                        self.bump();
                    }
                    out.push_str(std::str::from_utf8(&self.bytes[start..self.at]).unwrap_or("\u{FFFD}"));
                }
            }
        }
    }

    fn hex4(&mut self) -> Result<u16, Diag> {
        let mut n = 0u16;
        for _ in 0..4 {
            let d = match self.peek() {
                Some(c @ b'0'..=b'9') => c - b'0',
                Some(c @ b'a'..=b'f') => c - b'a' + 10,
                Some(c @ b'A'..=b'F') => c - b'A' + 10,
                _ => return Err(self.error("`\\u` is followed by four hexadecimal digits")),
            };
            self.bump();
            n = n * 16 + u16::from(d);
        }
        Ok(n)
    }

    /// The one value of the text, and nothing after it but white space.
    fn whole(&mut self) -> Result<(Json, Pos), Diag> {
        let v = self.value(0)?;
        self.ws();
        if self.peek().is_some() {
            return Err(self.error(format!("expected the end of the value, found {}", self.found())));
        }
        Ok(v)
    }
}

/// Reads a JSON text: one value.
pub fn parse_json(text: &str, file: u32) -> Result<(Json, Pos), Diag> {
    JsonReader::new(text, 1, file).whole()
}

/// The rows of a JSON text: one array of rows, each an array of cells.
pub fn json_rows(text: &str, columns: &[Column], file: u32) -> Result<Vec<Vec<STerm>>, Diag> {
    let (value, pos) = parse_json(text, file)?;
    let Json::Arr(rows) = value else {
        return Err(Diag::at(pos, "a JSON table file is one array of rows, each an array of cells"));
    };
    rows.into_iter().map(|(row, at)| json_row(row, at, columns)).collect()
}

/// The rows of a JSON Lines text: one row per line, an array of cells. A line of white
/// space only is no row.
pub fn jsonl_rows(text: &str, columns: &[Column], file: u32) -> Result<Vec<Vec<STerm>>, Diag> {
    let mut rows = Vec::new();
    for (k, raw) in text.split('\n').enumerate() {
        if raw.trim_matches([' ', '\t', '\r']).is_empty() {
            continue;
        }
        let line = u32::try_from(k + 1).unwrap_or(u32::MAX);
        let (row, at) = JsonReader::new(raw, line, file).whole()?;
        rows.push(json_row(row, at, columns)?);
    }
    Ok(rows)
}

fn json_row(row: Json, at: Pos, columns: &[Column]) -> Result<Vec<STerm>, Diag> {
    let Json::Arr(cells) = row else {
        return Err(Diag::at(at, "a row is a JSON array of cells"));
    };
    if cells.len() != columns.len() {
        return Err(Diag::at(
            at,
            format!("this row has {} cell(s), and the table has {} column(s)", cells.len(), columns.len()),
        ));
    }
    cells.into_iter().zip(columns).map(|((cell, pos), kind)| json_cell(cell, *kind, pos)).collect()
}

/// The term a JSON cell stands for, at the kind of its column.
pub fn json_cell(cell: Json, kind: Column, pos: Pos) -> Result<STerm, Diag> {
    let what = |cell: &Json| match cell {
        Json::Null => "`null`".to_string(),
        Json::Bool(b) => format!("`{b}`"),
        Json::Num(n) => format!("the number `{n}`"),
        Json::Str(s) => format!("the string {s:?}"),
        Json::Arr(_) => "an array".to_string(),
        Json::Obj(_) => "an object".to_string(),
    };
    match (kind, cell) {
        (Column::Int | Column::Rat, Json::Num(n)) => match Integer::parse(&n) {
            Some(i) => Ok(STerm::Int(i, pos)),
            None if kind == Column::Int => Err(Diag::at(
                pos,
                format!(
                    "`{n}` is not an integer: a cell of an `int` column is a whole JSON number, without a fraction or an exponent"
                ),
            )),
            None => Err(Diag::at(
                pos,
                format!(
                    "`{n}` is not read: a `rat` cell of a JSON file is a whole number for now; read rationals from a tab-separated file"
                ),
            )),
        },
        (Column::Str, Json::Str(s)) => Ok(STerm::Str(s, pos)),
        (Column::Constant, Json::Str(s)) => {
            if is_name(&s) {
                Ok(STerm::Ident(s, pos))
            } else {
                Err(Diag::at(
                    pos,
                    format!(
                        "{s:?} is not the name of a constant, which a cell of a column of a data type is"
                    ),
                ))
            }
        }
        (kind, cell) => {
            let wanted = match kind {
                Column::Int => "a JSON number",
                Column::Rat => "a JSON number",
                Column::Str => "a JSON string",
                Column::Constant => "a JSON string naming a constant",
            };
            Err(Diag::at(pos, format!("this cell is {}, and its column wants {wanted}", what(&cell))))
        }
    }
}

/// Whether the text is an identifier or a qualified name `ns::name` (§1.1).
fn is_name(s: &str) -> bool {
    let ident = |t: &str| {
        let mut cs = t.chars();
        cs.next().is_some_and(is_ident_start) && cs.all(is_ident_continue)
    };
    match s.split_once("::") {
        Some((ns, name)) => ident(ns) && ident(name),
        None => ident(s),
    }
}

/// The string a cell of a `string` column holds: its text, with `\t`, `\n`, `\r` and `\\`
/// for a tab, a line break, a carriage return and a backslash. Any other backslash is an
/// error, at its index in scalar values.
fn unescape(cell: &str) -> Result<String, (usize, String)> {
    let mut out = String::with_capacity(cell.len());
    let mut chars = cell.chars().enumerate();
    while let Some((i, c)) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match chars.next() {
            Some((_, 't')) => out.push('\t'),
            Some((_, 'n')) => out.push('\n'),
            Some((_, 'r')) => out.push('\r'),
            Some((_, '\\')) => out.push('\\'),
            Some((_, other)) => {
                return Err((
                    i,
                    format!(
                        "`\\{other}` is no escape of a string cell; they are `\\t`, `\\n`, `\\r` and `\\\\`"
                    ),
                ));
            }
            None => return Err((i, "a string cell ends in a backslash; write `\\\\` for one".to_string())),
        }
    }
    Ok(out)
}

/// The text of a string cell: `s` with a tab, a line break, a carriage return and a
/// backslash escaped, so that [`unescape`] gives `s` back.
pub fn escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '\t' => out.push_str("\\t"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\\' => out.push_str("\\\\"),
            c => out.push(c),
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn enc16le(s: &str, bom: bool) -> Vec<u8> {
        let mut out = if bom { vec![0xFF, 0xFE] } else { Vec::new() };
        for u in s.encode_utf16() {
            out.extend_from_slice(&u.to_le_bytes());
        }
        out
    }

    fn enc16be(s: &str) -> Vec<u8> {
        let mut out = vec![0xFE, 0xFF];
        for u in s.encode_utf16() {
            out.extend_from_slice(&u.to_be_bytes());
        }
        out
    }

    fn enc32(s: &str, le: bool) -> Vec<u8> {
        let mut out = if le { vec![0xFF, 0xFE, 0, 0] } else { vec![0, 0, 0xFE, 0xFF] };
        for c in s.chars() {
            let u = c as u32;
            out.extend_from_slice(&if le { u.to_le_bytes() } else { u.to_be_bytes() });
        }
        out
    }

    #[test]
    fn every_encoding_gives_the_same_scalar_values() {
        let text = "a\tb\nπ\t😀\n";
        let cases: Vec<(Vec<u8>, Encoding)> = vec![
            (text.as_bytes().to_vec(), Encoding::Utf8),
            ([&[0xEF, 0xBB, 0xBF][..], text.as_bytes()].concat(), Encoding::Utf8),
            (enc16le(text, true), Encoding::Utf16Le),
            (enc16be(text), Encoding::Utf16Be),
            (enc32(text, true), Encoding::Utf32Le),
            (enc32(text, false), Encoding::Utf32Be),
        ];
        for (bytes, expected) in cases {
            let (decoded, enc) = decode(&bytes, None).expect("decodes");
            assert_eq!(decoded, text);
            assert_eq!(enc, expected);
        }
    }

    #[test]
    fn without_a_mark_the_declaration_decides_and_utf8_is_the_standard() {
        let text = "x\ty";
        assert_eq!(decode(text.as_bytes(), None).unwrap(), (text.to_string(), Encoding::Utf8));
        let le = enc16le(text, false);
        assert_eq!(decode(&le, Some(Encoding::Utf16Le)).unwrap(), (text.to_string(), Encoding::Utf16Le));
        // Read as UTF-8, the same bytes are text with zero bytes in it, not an error: the tool
        // does not guess.
        assert_ne!(decode(&le, None).unwrap().0, text);
    }

    #[test]
    fn encode_is_read_back_by_decode() {
        let text = "a\tπ\n😀\r\n";
        for enc in
            [Encoding::Utf8, Encoding::Utf16Le, Encoding::Utf16Be, Encoding::Utf32Le, Encoding::Utf32Be]
        {
            assert_eq!(decode(&encode(text, enc, true), None).unwrap(), (text.to_string(), enc));
            assert_eq!(decode(&encode(text, enc, false), Some(enc)).unwrap(), (text.to_string(), enc));
        }
    }

    #[test]
    fn a_mark_that_contradicts_the_declaration_is_an_error() {
        let e = decode(&enc16le("x", true), Some(Encoding::Utf8)).unwrap_err();
        assert!(e.msg.contains("utf-16le") && e.msg.contains("utf-8"), "{}", e.msg);
    }

    #[test]
    fn invalid_sequences_are_errors_with_their_place() {
        // Invalid UTF-8 on the second line.
        let mut bytes = b"ab\ncd".to_vec();
        bytes.push(0xFF);
        let e = decode(&bytes, None).unwrap_err();
        assert_eq!((e.offset, e.pos(0).line, e.pos(0).col), (5, 2, 3));
        // An unpaired surrogate in UTF-16LE.
        let mut bytes = enc16le("x\ny", true);
        bytes.extend_from_slice(&0xD800u16.to_le_bytes());
        let e = decode(&bytes, None).unwrap_err();
        assert!(e.msg.contains("0xD800"), "{}", e.msg);
        assert_eq!((e.pos(0).line, e.pos(0).col), (2, 2));
        // A UTF-32 unit above U+10FFFF, and one in the surrogate range.
        for unit in [0x0011_0000u32, 0xDFFF] {
            let mut bytes = enc32("", true);
            bytes.extend_from_slice(&unit.to_le_bytes());
            assert!(decode(&bytes, None).is_err());
        }
        // Half a unit.
        assert!(decode(&[0xFF, 0xFE, 0x41], None).is_err());
        assert!(decode(&[0, 0, 0xFE, 0xFF, 0, 0], None).is_err());
    }

    #[test]
    fn cells_are_read_at_their_column() {
        let cols = [Column::Int, Column::Rat, Column::Str, Column::Constant];
        let rows =
            tsv_rows("# a comment\n-12\t7/2\ttab\\there\tgeo::north\r\n\n3\t-4\t\tb\n", &cols, 1).unwrap();
        assert_eq!(rows.len(), 2);
        assert!(
            matches!(&rows[0][0], STerm::Int(n, p) if n.to_string() == "-12" && p.line == 2 && p.file == 1)
        );
        assert!(matches!(&rows[0][1], STerm::Rat(n, d, _) if n.to_string() == "7" && d.to_string() == "2"));
        assert!(matches!(&rows[0][2], STerm::Str(s, _) if s == "tab\there"));
        assert!(matches!(&rows[0][3], STerm::Ident(s, p) if s == "geo::north" && p.col == 19));
        assert!(matches!(&rows[1][1], STerm::Int(n, _) if n.to_string() == "-4"));
        assert!(matches!(&rows[1][2], STerm::Str(s, _) if s.is_empty()));
    }

    #[test]
    fn bad_cells_and_rows_are_errors_at_their_place() {
        let cols = [Column::Int, Column::Constant];
        let e = tsv_rows("1\ta\n2\n", &cols, 0).unwrap_err();
        assert_eq!(e.pos.map(|p| p.line), Some(2));
        let e = tsv_rows("1\ta\nx\tb\n", &cols, 0).unwrap_err();
        assert_eq!(e.pos.map(|p| (p.line, p.col)), Some((2, 1)));
        let e = tsv_rows("1\t3a\n", &cols, 0).unwrap_err();
        assert_eq!(e.pos.map(|p| p.col), Some(3));
        assert!(cell_term("1/0", Column::Rat, Pos::default()).is_err());
        assert!(cell_term("1/-2", Column::Rat, Pos::default()).is_err());
        let e = cell_term("ab\\q", Column::Str, Pos { line: 1, col: 5, file: 0 }).unwrap_err();
        assert_eq!(e.pos.map(|p| p.col), Some(7));
    }

    #[test]
    fn json_and_json_lines_give_the_rows_of_tab_separated_text() {
        let cols = [Column::Int, Column::Str, Column::Constant];
        let tsv = tsv_rows("-12\tπ \\t😀\ta\n3\t\tb\n", &cols, 0).unwrap();
        let json =
            json_rows("[[-12, \"\\u03c0 \\t\\ud83d\\ude00\", \"a\"],\n [3, \"\", \"b\"]]", &cols, 0).unwrap();
        let jsonl = jsonl_rows("[-12, \"π \\t😀\", \"a\"]\r\n\n  [3,\"\",\"b\"]\n", &cols, 0).unwrap();
        let strip = |rows: Vec<Vec<STerm>>| -> Vec<Vec<String>> {
            rows.iter()
                .map(|r| {
                    r.iter().map(|t| format!("{t:?}").split(", Pos").next().unwrap().to_string()).collect()
                })
                .collect()
        };
        assert_eq!(strip(tsv.clone()), strip(json));
        assert_eq!(strip(tsv), strip(jsonl.clone()));
        assert!(matches!(&jsonl[1][0], STerm::Int(_, p) if p.line == 3 && p.col == 4));
    }

    #[test]
    fn bad_json_is_an_error_at_its_place() {
        let cols = [Column::Int, Column::Constant];
        for (text, line, col) in [
            ("[[1, \"a\"], [2, null]]", 1, 16),
            ("[[1, \"a\"],\n [1.5, \"b\"]]", 2, 3),
            ("[[1, \"a\"] [2, \"b\"]]", 1, 11),
            ("[[1, \"a\"], [2]]", 1, 12),
            ("{\"rows\": []}", 1, 1),
            ("[[01, \"a\"]]", 1, 4),
            ("[[1, \"\\ud800\"]]", 1, 7),
        ] {
            let e = json_rows(text, &cols, 0).unwrap_err();
            assert_eq!(e.pos.map(|p| (p.line, p.col)), Some((line, col)), "{text}: {}", e.msg);
        }
        let deep = format!("{}{}", "[".repeat(JSON_DEPTH + 1), "]".repeat(JSON_DEPTH + 1));
        assert!(parse_json(&deep, 0).unwrap_err().msg.contains("nest"));
        assert!(parse_json(&format!("{}{}", "[".repeat(JSON_DEPTH), "]".repeat(JSON_DEPTH)), 0).is_ok());
        // Integers have no size limit.
        let big = json_rows("[[123456789012345678901234567890, \"a\"]]", &cols, 0).unwrap();
        assert!(matches!(&big[0][0], STerm::Int(n, _) if n.to_string() == "123456789012345678901234567890"));
    }

    #[test]
    fn escape_and_unescape_are_inverse() {
        for s in ["", "plain", "a\tb\nc\\d\re", "\\\\t"] {
            assert_eq!(unescape(&escape(s)).unwrap(), s);
        }
    }
}
