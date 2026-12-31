//! Values written to files of data (docs/reference/files.md, *Sets written to files*): a set of rows
//! as tab-separated text, JSON or JSON Lines, in the form a table file is read from, and
//! any other value as JSON. The command line's `--write` and a host that embeds StreamLog
//! use the same text.
//!
//! A rational is written exactly: as its decimal when that is finite (`25/2` is `12.5`),
//! else as `n/d`, which a table file reads back (`"n/d"` in JSON). With a number of places,
//! every rational is written with exactly that many, rounded half to even: a fixed-point
//! decimal, which loses what lies beyond the last place, and so is written only when asked.

use crate::data::{Format, escape, json_quote};
use streamlog_core::{Elems, Integer, Number, Program, Term, Ty};

/// How a cell of a row is written: the kind of its column.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cell {
    Int,
    Rat,
    Str,
    Constant,
}

/// What a channel's values are, for writing: sets of rows with these columns, or values
/// of any other type (JSON only).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Shape {
    Rows(Vec<Cell>),
    Value,
}

/// The kind of a column of type `ty`: `int`, `rat`, `string`, or a data type all of whose
/// alternatives are constants.
fn cell(prog: &Program, ty: &Ty) -> Option<Cell> {
    match ty {
        Ty::Int => Some(Cell::Int),
        Ty::Rat => Some(Cell::Rat),
        Ty::Str => Some(Cell::Str),
        Ty::Data(name, _) => {
            let decl = prog.data(name)?;
            decl.alts.iter().all(|(_, args)| args.is_empty()).then_some(Cell::Constant)
        }
        _ => None,
    }
}

/// The columns of a row of type `ty`: one cell, or the arguments of the one constructor of
/// a data type that has one constructor with arguments (`pair(node, node)`, `link(a, b)`).
pub fn row_columns(prog: &Program, ty: &Ty) -> Option<Vec<Cell>> {
    if let Some(c) = cell(prog, ty) {
        return Some(vec![c]);
    }
    let Ty::Data(name, args) = ty else { return None };
    let decl = prog.data(name)?;
    let [(_, fields)] = decl.alts.as_slice() else { return None };
    let sigma = decl.sigma(args);
    fields.iter().map(|f| cell(prog, &f.instantiate(&sigma))).collect()
}

/// The shape of the values of a channel with payload type `payload`, written in `format`:
/// tab-separated text and JSON Lines hold sets of rows only, JSON any value.
pub fn shape(prog: &Program, payload: &Ty, format: Format) -> Result<Shape, String> {
    let rows = match payload {
        Ty::Set(element) => row_columns(prog, element),
        _ => None,
    };
    match (rows, format) {
        (Some(columns), _) => Ok(Shape::Rows(columns)),
        (None, Format::Json) => Ok(Shape::Value),
        (None, _) => Err(format!(
            "a {} file holds a set of rows, and the channel carries {}: a row is an int, a rat, a string, a constant, or a constructor with one alternative whose arguments are such values; a JSON file (`.json`) holds any value",
            match format {
                Format::Tsv => "tab-separated",
                _ => "JSON Lines",
            },
            payload
        )),
    }
}

/// How rationals are written: exactly, or with a fixed number of places.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Layout {
    /// Places after the decimal point for every rational, rounded half to even.
    pub decimals: Option<usize>,
}

/// A number as it is written: a decimal, or a fraction `n/d` for a rational whose decimal
/// expansion does not end.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum NumberText {
    Decimal(String),
    Fraction(String),
}

impl NumberText {
    pub fn text(&self) -> &str {
        match self {
            NumberText::Decimal(s) | NumberText::Fraction(s) => s,
        }
    }
}

fn ten_to(k: usize) -> Integer {
    Integer::parse(&format!("1{}", "0".repeat(k))).expect("a power of ten")
}

/// `q` with `k` digits after the decimal point: `q / 10^k` written out, `-0` written `0`.
fn with_point(q: &Integer, k: usize) -> String {
    let negative = q.is_negative();
    let digits = if negative { q.neg().to_string() } else { q.to_string() };
    let body = if k == 0 {
        digits
    } else {
        let padded = format!("{digits:0>width$}", width = k + 1);
        let (whole, fraction) = padded.split_at(padded.len() - k);
        format!("{whole}.{fraction}")
    };
    if negative && body.bytes().any(|b| (b'1'..=b'9').contains(&b)) { format!("-{body}") } else { body }
}

/// How many times `d` divides by `p`, and what is left.
fn strip(d: &Integer, p: i64) -> (usize, Integer) {
    let p = Integer::from(p);
    let (mut d, mut times) = (d.clone(), 0);
    while let Some((q, r)) = d.div_mod_floor(&p) {
        if r.small() != Some(0) {
            break;
        }
        d = q;
        times += 1;
    }
    (times, d)
}

/// The text of the rational `n/d` (`d` positive, any sign on `n`, not necessarily reduced).
pub fn number_text(n: &Integer, d: &Integer, layout: Layout) -> NumberText {
    let (n, d) = match Number::make(n, d).expect("a denominator that is not zero") {
        Number::Int(v) => (v, Integer::from(1)),
        Number::Rat(q) => (q.num().clone(), q.den().clone()),
    };
    if let Some(k) = layout.decimals {
        // n·10^k / d rounded half to even, from the floor quotient and its remainder.
        let (q, r) = n.mul(&ten_to(k)).div_mod_floor(&d).expect("d is not zero");
        let twice = r.add(&r);
        let up = match twice.cmp(&d) {
            std::cmp::Ordering::Greater => true,
            std::cmp::Ordering::Less => false,
            std::cmp::Ordering::Equal => q.mod_floor(&Integer::from(2)).and_then(|m| m.small()) == Some(1),
        };
        let q = if up { q.add(&Integer::from(1)) } else { q };
        return NumberText::Decimal(with_point(&q, k));
    }
    let (twos, rest) = strip(&d, 2);
    let (fives, rest) = strip(&rest, 5);
    if rest.small() != Some(1) {
        return NumberText::Fraction(format!("{n}/{d}"));
    }
    // d = 2^a·5^b divides 10^max(a, b): the decimal has exactly that many places.
    let k = twos.max(fives);
    let q = n.mul(&ten_to(k)).div_floor(&d).expect("d is not zero");
    NumberText::Decimal(with_point(&q, k))
}

/// The cells of one element of a set of rows: the element itself, or the arguments of its
/// constructor.
fn cells(value: &Term) -> Vec<&Term> {
    match value {
        Term::Ctor(_, args) if !args.is_empty() => args.iter().collect(),
        other => vec![other],
    }
}

/// A number of a column or a value of type `rat`: an integer among the rationals is written
/// with the places asked for too (`3.00`).
fn rat_text(value: &Term, layout: Layout) -> Option<NumberText> {
    match value {
        Term::Int(n) => Some(number_text(n, &Integer::from(1), layout)),
        Term::Rat(q) => Some(number_text(q.num(), q.den(), layout)),
        Term::Asc(a) => rat_text(&a.0, layout),
        _ => None,
    }
}

/// A cell as tab-separated text.
fn tsv_cell(value: &Term, kind: Cell, layout: Layout) -> Result<String, String> {
    Ok(match (kind, value) {
        (_, Term::Asc(a)) => return tsv_cell(&a.0, kind, layout),
        (Cell::Rat, v) => match rat_text(v, layout) {
            Some(t) => t.text().to_string(),
            None => return Err(format!("`{v}` is no rational")),
        },
        (_, Term::Int(n)) => n.to_string(),
        (_, Term::Str(s)) => escape(s),
        (_, Term::Ctor(c, args)) if args.is_empty() => c.name.to_string(),
        (_, other) => return Err(format!("`{other}` is no cell of a row")),
    })
}

/// A cell as JSON: a number, or a string.
fn json_cell(value: &Term, kind: Cell, layout: Layout, out: &mut String) -> Result<(), String> {
    match (kind, value) {
        (_, Term::Asc(a)) => return json_cell(&a.0, kind, layout, out),
        (Cell::Rat, v) => match rat_text(v, layout) {
            Some(NumberText::Decimal(s)) => out.push_str(&s),
            // Tagged, so that a rational and a string never look the same (0.3.13).
            Some(NumberText::Fraction(s)) => {
                out.push_str("{\"rat\": ");
                json_quote(&s, out);
                out.push('}');
            }
            None => return Err(format!("`{v}` is no rational")),
        },
        (_, Term::Int(n)) => out.push_str(&n.to_string()),
        (_, Term::Str(s)) => json_quote(s, out),
        (_, Term::Ctor(c, args)) if args.is_empty() => json_quote(c.name.as_str(), out),
        (_, other) => return Err(format!("`{other}` is no cell of a row")),
    }
    Ok(())
}

fn elements(value: &Term) -> Result<&Elems, String> {
    match value {
        Term::Set(items) => Ok(items),
        Term::Asc(a) => elements(&a.0),
        other => Err(format!("`{other}` is not a set of rows")),
    }
}

/// The cells of a row with their columns.
fn row_cells<'a>(row: &'a Term, columns: &[Cell]) -> Result<Vec<(Cell, &'a Term)>, String> {
    let cs = cells(row);
    if cs.len() != columns.len() {
        return Err(format!("`{row}` is no row of {} column(s)", columns.len()));
    }
    Ok(columns.iter().copied().zip(cs).collect())
}

/// The text of a set of rows in `format`, each line ending in `\n`: what a table file of
/// that format holds. The rows are the set's elements in the canonical order `≺`.
pub fn rows_text(value: &Term, columns: &[Cell], format: Format, layout: Layout) -> Result<String, String> {
    let rows = elements(value)?;
    let row_cells = |row| row_cells(row, columns);
    let mut out = String::new();
    match format {
        Format::Tsv => {
            for row in rows {
                let line: Result<Vec<String>, String> =
                    row_cells(row)?.into_iter().map(|(k, c)| tsv_cell(c, k, layout)).collect();
                let line = line?.join("\t");
                // A line that starts with `#` is read as a comment, and an empty one as no row.
                if line.is_empty() {
                    return Err("a row whose only cell is the empty string cannot be written \
                                tab-separated; JSON and JSON Lines hold it"
                        .into());
                }
                if line.starts_with('#') {
                    out.push('\\');
                }
                out.push_str(&line);
                out.push('\n');
            }
        }
        Format::Jsonl | Format::Json => {
            let json = format == Format::Json;
            if json {
                out.push_str("[\n");
            }
            for (i, row) in rows.iter().enumerate() {
                if json {
                    out.push_str(if i == 0 { "  " } else { ",\n  " });
                }
                out.push('[');
                for (j, (k, c)) in row_cells(row)?.into_iter().enumerate() {
                    if j > 0 {
                        out.push_str(", ");
                    }
                    json_cell(c, k, layout, &mut out)?;
                }
                out.push(']');
                if !json {
                    out.push('\n');
                }
            }
            if json {
                out.push_str(if rows.is_empty() { "]\n" } else { "\n]\n" });
            }
        }
    }
    Ok(out)
}

/// A value of type `ty` as JSON, on one line ending in `\n`: an integer as a number, a
/// rational as a number or `{"rat": "n/d"}`, a string or a constant as a string, a set or a list as
/// an array (a set in the order `≺`), and a constructor applied to arguments as an object
/// with one member, `{"f": [a, b]}`. The spine of a list is walked, not recursed into, so a
/// long list is written in constant stack; nested constructors recurse (run it on a deep
/// stack, `streamlog_core::deep`, for deep terms).
pub fn value_json(prog: &Program, value: &Term, ty: &Ty, layout: Layout) -> Result<String, String> {
    let mut out = String::new();
    json_value(prog, value, ty, layout, &mut out)?;
    out.push('\n');
    Ok(out)
}

/// The types of the arguments of the constructor `name` at the instance `ty`.
fn field_types(prog: &Program, ty: &Ty, name: &streamlog_core::Symbol) -> Vec<Ty> {
    let Ty::Data(d, args) = ty else { return Vec::new() };
    let Some(decl) = prog.data(d) else { return Vec::new() };
    let sigma = decl.sigma(args);
    decl.alts
        .iter()
        .find(|(alt, _)| alt == name)
        .map(|(_, fields)| fields.iter().map(|f| f.instantiate(&sigma)).collect())
        .unwrap_or_default()
}

fn json_value(prog: &Program, value: &Term, ty: &Ty, layout: Layout, out: &mut String) -> Result<(), String> {
    let list = |t: &Ty| matches!(t, Ty::Data(d, _) if d.as_str() == "list");
    match value {
        Term::Asc(a) => json_value(prog, &a.0, ty, layout, out)?,
        Term::Int(_) | Term::Rat(_) if *ty == Ty::Rat => json_cell(value, Cell::Rat, layout, out)?,
        Term::Int(_) | Term::Str(_) => json_cell(value, Cell::Int, layout, out)?,
        Term::Rat(_) => json_cell(value, Cell::Rat, layout, out)?,
        Term::Ctor(..) if list(ty) => {
            let element = match ty {
                Ty::Data(_, args) => args.first().cloned().unwrap_or(Ty::Int),
                _ => Ty::Int,
            };
            out.push('[');
            let mut at = value;
            let mut first = true;
            loop {
                match at {
                    Term::Ctor(c, args) if c.name.as_str() == "cons" && args.len() == 2 => {
                        if !first {
                            out.push_str(", ");
                        }
                        first = false;
                        json_value(prog, &args[0], &element, layout, out)?;
                        at = &args[1];
                    }
                    Term::Ctor(c, args) if c.name.as_str() == "nil" && args.is_empty() => break,
                    Term::Asc(a) => at = &a.0,
                    other => return Err(format!("`{other}` ends no list")),
                }
            }
            out.push(']');
        }
        Term::Ctor(c, args) if args.is_empty() => json_quote(c.name.as_str(), out),
        Term::Ctor(c, args) => {
            let fields = field_types(prog, ty, &c.name);
            out.push('{');
            json_quote(c.name.as_str(), out);
            out.push_str(": [");
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                json_value(prog, a, fields.get(i).unwrap_or(&Ty::Int), layout, out)?;
            }
            out.push_str("]}");
        }
        Term::Set(items) => {
            let element = match ty {
                Ty::Set(e) => (**e).clone(),
                _ => Ty::Int,
            };
            out.push('[');
            for (i, a) in items.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                json_value(prog, a, &element, layout, out)?;
            }
            out.push(']');
        }
        other => {
            return Err(format!(
                "`{other}` cannot be written to a file: values that leave a program hold no channels or futures (§3.2)"
            ));
        }
    }
    Ok(())
}

/// A JSON value read at the type `ty`, as the written value it stands for (`docs/reference/host-protocol.md`,
/// *JSON at the boundary*): the inverse of [`value_json`]. The text is then read and checked
/// as a line of the text protocol is. Types that no value of the boundary has (channels,
/// futures, parameters) are refused.
pub fn json_value_text(prog: &Program, json: &crate::data::Json, ty: &Ty) -> Result<String, String> {
    use crate::data::{Exact, Json, decimal, fraction, is_name};
    let what = |j: &Json| match j {
        Json::Null => "`null`".to_string(),
        Json::Bool(b) => format!("`{b}`"),
        Json::Num(n) => format!("the number `{n}`"),
        Json::Str(s) => format!("the string {s:?}"),
        Json::Arr(_) => "an array".to_string(),
        Json::Obj(_) => "an object".to_string(),
    };
    let exact = |n: &str| match decimal(n) {
        Some(Ok(e)) => Ok(e),
        Some(Err(why)) => Err(why),
        None => Err(format!("`{n}` is no number")),
    };
    let mismatch = |j: &Json| Err(format!("{} is no JSON value of type {ty}", what(j)));
    match (ty, json) {
        (Ty::Int, Json::Num(n)) => match exact(n)? {
            Exact::Int(i) => Ok(i.to_string()),
            Exact::Rat(p, q) => match Number::make(&p, &q) {
                Some(Number::Int(i)) => Ok(i.to_string()),
                _ => Err(format!("the number `{n}` is not whole, and the type is int")),
            },
        },
        (Ty::Rat, Json::Num(n)) => match exact(n)? {
            Exact::Int(i) => Ok(i.to_string()),
            Exact::Rat(p, q) => Ok(format!("{p}/{q}")),
        },
        (Ty::Rat, Json::Obj(members)) if members.len() == 1 && members[0].0 == "rat" => match &members[0].1 {
            Json::Str(s) if fraction(s).is_some() => Ok(s.clone()),
            other => Err(format!(
                "a tagged rational is {{\"rat\": \"n/d\"}} with a denominator that is not zero, not {}",
                what(other)
            )),
        },
        (Ty::Str, Json::Str(s)) => Ok(Term::Str(s.as_str().into()).to_string()),
        (Ty::Set(element), Json::Arr(items)) => {
            let items: Vec<String> =
                items.iter().map(|(j, _)| json_value_text(prog, j, element)).collect::<Result<_, _>>()?;
            Ok(format!("{{{}}}", items.join(", ")))
        }
        (Ty::Data(d, args), Json::Arr(items)) if d.as_str() == "list" => {
            let element = args.first().cloned().unwrap_or(Ty::Int);
            // As a list, not as nested `cons`, whose depth the parser limits.
            let items: Vec<String> =
                items.iter().map(|(j, _)| json_value_text(prog, j, &element)).collect::<Result<_, _>>()?;
            Ok(format!("[{}]", items.join(", ")))
        }
        (Ty::Data(..), Json::Str(s)) if is_name(s) => Ok(s.clone()),
        (Ty::Data(..), Json::Obj(members)) if members.len() == 1 => {
            let (name, value, _) = &members[0];
            let Json::Arr(items) = value else {
                return Err(format!("the arguments of `{name}` are {}, and want an array", what(value)));
            };
            if !is_name(name) {
                return Err(format!("{name:?} is no name of a constructor"));
            }
            let fields = field_types(prog, ty, &streamlog_core::Symbol::new(name));
            if fields.len() != items.len() {
                return Err(format!(
                    "`{name}` of type {ty} takes {} arguments, and the array has {}",
                    fields.len(),
                    items.len()
                ));
            }
            let args: Vec<String> = items
                .iter()
                .zip(&fields)
                .map(|((j, _), f)| json_value_text(prog, j, f))
                .collect::<Result<_, _>>()?;
            Ok(format!("{name}({})", args.join(", ")))
        }
        (Ty::Ch(..) | Ty::Fut(_) | Ty::Param(..) | Ty::Meta(_), _) => {
            Err(format!("no value of type {ty} crosses the boundary (§3.2)"))
        }
        (_, j) => mismatch(j),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::data::{Column, tsv_rows};

    fn int(s: &str) -> Integer {
        Integer::parse(s).unwrap()
    }

    fn text(n: &str, d: &str, decimals: Option<usize>) -> String {
        number_text(&int(n), &int(d), Layout { decimals }).text().to_string()
    }

    #[test]
    fn rationals_are_written_exactly() {
        for (n, d, expected) in [
            ("25", "2", "12.5"),
            ("1", "8", "0.125"),
            ("-1", "1000", "-0.001"),
            ("3", "20", "0.15"),
            ("6", "4", "1.5"),
            ("4", "2", "2"),
            ("0", "7", "0"),
            ("1", "3", "1/3"),
            ("-7", "6", "-7/6"),
            ("2", "6", "1/3"),
        ] {
            assert_eq!(text(n, d, None), expected, "{n}/{d}");
        }
    }

    #[test]
    fn fixed_places_round_half_to_even() {
        for (n, d, k, expected) in [
            ("25", "2", 2, "12.50"),
            ("1", "3", 2, "0.33"),
            ("2", "3", 2, "0.67"),
            ("1", "8", 2, "0.12"),
            ("3", "8", 2, "0.38"),
            ("-1", "8", 2, "-0.12"),
            ("-3", "8", 2, "-0.38"),
            ("5", "2", 0, "2"),
            ("7", "2", 0, "4"),
            ("-5", "2", 0, "-2"),
            ("-1", "1000", 2, "0.00"),
            ("1", "1", 3, "1.000"),
            ("-1", "3", 4, "-0.3333"),
        ] {
            assert_eq!(text(n, d, Some(k)), expected, "{n}/{d} at {k}");
        }
    }

    #[test]
    fn decimals_written_read_back_as_the_same_rationals() {
        for (n, d) in [("25", "2"), ("1", "3"), ("-7", "6"), ("-1", "1000"), ("123456789", "1024")] {
            let written = text(n, d, None);
            let read = tsv_rows(&written, &[Column::Rat], 0).unwrap();
            let back = match &read[0][0] {
                crate::ast::STerm::Int(v, _) => Number::Int(v.clone()),
                crate::ast::STerm::Rat(a, b, _) => Number::make(a, b).unwrap(),
                other => panic!("{other:?}"),
            };
            assert_eq!(back, Number::make(&int(n), &int(d)).unwrap(), "{written}");
        }
    }
}
