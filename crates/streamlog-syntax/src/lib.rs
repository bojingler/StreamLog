//! Concrete syntax of StreamLog. The specification defines abstract syntax only; this crate
//! defines how programs are written (docs/language/syntax.md) and lowers them to `streamlog-core`.
//!
//! Two front-ends share one surface tree and one lowering:
//! the *formal* syntax, which mirrors the specification's notation, and the *KL1-flavoured*
//! syntax, which is sugar over it.

mod anon;
mod ast;
mod clauses;
mod coverage;
pub mod data;
mod facts;
mod files;
mod kl1;
mod kl1_print;
mod lexer;
mod lower;
mod parser;
mod query;
mod recover;
mod singletons;
mod value;
pub mod write;

pub use ast::{SProgram, STerm};
pub use files::{MODULES, PUBLIC, Parsed, Public, QUERY_FILE, has_initial_process, module_source};
pub use kl1::parse_kl1;
pub use kl1_print::{expansion_to_kl1, program_to_kl1};
pub use lexer::{Diag, Pos, comments};
pub use lower::{lower, lower_value, lower_with_warnings};
pub use parser::{MAX_NESTING, parse_formal, parse_term};

use std::path::Path;
use streamlog_core::{Program, Term};

/// The two concrete syntaxes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Syntax {
    /// The notation of the specification (`.sl`).
    Formal,
    /// The KL1-flavoured syntax (`.kl1`).
    Kl1,
}

impl Syntax {
    /// The syntax a file is written in, by its extension: `.kl1` is KL1-flavoured, and
    /// everything else is formal.
    pub fn of_path(path: &str) -> Syntax {
        if path.ends_with(".kl1") { Syntax::Kl1 } else { Syntax::Formal }
    }
}

/// Parses and lowers a program written in the formal syntax. Runs on a stack that holds
/// the deepest program the parser accepts ([`MAX_NESTING`], `streamlog_core::deep`), as do
/// [`load_kl1`] and [`parse_value`]. It may include modules of the standard library; to
/// include files, read it with [`load_file`] or [`load_in`].
pub fn load_formal(src: &str) -> Result<Program, Vec<Diag>> {
    load_in(src, Syntax::Formal, None).map(|(prog, _)| prog)
}

/// Parses and lowers a program written in the KL1-flavoured syntax.
pub fn load_kl1(src: &str) -> Result<Program, Vec<Diag>> {
    load_in(src, Syntax::Kl1, None).map(|(prog, _)| prog)
}

/// Parses and lowers a program in the given syntax.
pub fn load(src: &str, syntax: Syntax) -> Result<Program, Vec<Diag>> {
    load_with_warnings(src, syntax).map(|(prog, _)| prog)
}

/// Parses and lowers a program in the given syntax, with its warnings: each named variable
/// that occurs only once in its clause (docs/language/syntax.md, *The anonymous variable*).
pub fn load_with_warnings(src: &str, syntax: Syntax) -> Result<(Program, Vec<Diag>), Vec<Diag>> {
    load_in(src, syntax, None)
}

/// Reads the text of a program source (docs/language/syntax.md, *Lexical rules*): a byte order mark
/// at its start decides the encoding (UTF-8, UTF-16LE/BE, UTF-32LE/BE) and is not part of
/// the text; without one the file is UTF-8. Bytes that are no character are an error
/// (`InvalidData`) with their line, column and byte, never replaced.
pub fn read_source(path: &Path) -> std::io::Result<String> {
    decode_source(&std::fs::read(path)?)
}

/// The text of a program source given as bytes, as [`read_source`] reads it.
pub fn decode_source(bytes: &[u8]) -> std::io::Result<String> {
    data::decode(bytes, None).map(|(text, _)| text).map_err(|e| {
        let pos = e.pos(0);
        std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            format!("{} at line {}, column {} (byte {})", e.msg, pos.line, pos.col, e.offset),
        )
    })
}

/// The encoding a source's byte order mark names, if it starts with one: what to write it
/// back in, mark included, so that a changed source keeps its encoding.
pub fn source_mark(bytes: &[u8]) -> Option<data::Encoding> {
    data::Encoding::of_mark(bytes).map(|(e, _)| e)
}

/// How the files of a program are read. A program names files of two kinds, its sources and those of its tables, and who
/// keeps reads inside a directory has to answer for both: one interface with two functions, and neither has a default.
pub trait Files {
    /// The text of a source file, decoded as [`read_source`] does.
    fn source(&mut self, path: &Path) -> std::io::Result<String>;
    /// The bytes of the file of a table (`from "edges.tsv"`).
    fn table(&mut self, path: &Path) -> std::io::Result<Vec<u8>>;
}

/// Every file that the process may read, from the disk: what the command line and a host in Rust use.
pub struct Disk;

impl Files for Disk {
    fn source(&mut self, path: &Path) -> std::io::Result<String> {
        read_source(path)
    }

    fn table(&mut self, path: &Path) -> std::io::Result<Vec<u8>> {
        std::fs::read(path)
    }
}

/// Reads a program from its root file, with the files and library modules it includes
/// (docs/language/syntax.md, *Included files*), and its warnings. The syntax of each file is the one
/// its name says. A diagnostic about an included file names it ([`Diag::file`];
/// [`Diag::located`] prints it in front).
pub fn load_file(path: impl AsRef<Path>) -> Result<(Program, Vec<Diag>), Vec<Diag>> {
    let path = path.as_ref();
    let src =
        read_source(path).map_err(|e| vec![Diag::new(format!("cannot read `{}`: {e}", path.display()))])?;
    load_in(&src, Syntax::of_path(&path.to_string_lossy()), Some(path))
}

/// Reads a program given as text in `syntax`, with `path` the file the text comes from:
/// its include lines are relative to that file's directory, and one that leads back to it
/// reads nothing. Without a path, the program may include modules of the standard library
/// but no files.
pub fn load_in(src: &str, syntax: Syntax, path: Option<&Path>) -> Result<(Program, Vec<Diag>), Vec<Diag>> {
    load_with(src, syntax, path, None, &mut Disk).map(|(prog, _, warnings)| (prog, warnings))
}

/// A program asked a query (docs/reference/queries.md, *Queries*): the program of [`load_in`], with a
/// generated predicate whose clause is the query and an initial process that asks it in
/// place of its own, `(∃x₁:τ₁) … (∃xₙ:τₙ) once query(x₁, …, xₙ) . 0`; and the names of the
/// variables `x₁, …, xₙ` of the query, in order of first occurrence. The query is written
/// in the syntax of the root file; a diagnostic about it names the file [`QUERY_FILE`].
/// `streamlog_pim::Answers` gives its answers one at a time.
pub fn load_query(
    src: &str,
    syntax: Syntax,
    path: Option<&Path>,
    query: &str,
) -> Result<(Program, Vec<String>), Vec<Diag>> {
    load_with(src, syntax, path, Some(query), &mut Disk).map(|(prog, vars, _)| (prog, vars))
}

/// Reads, parses and lowers a program as [`load_in`] does, asked `query` if there is one
/// (as [`load_query`]), with every file that an include line or a table leads to read by `read`:
/// what the workspace server uses to keep reads inside its directory and to check a
/// program with a file it is editing. The program, the variables of the query (none
/// without one), and the warnings; or every error of the text and of its names that is no mere
/// consequence of another, in the order of the text.
pub fn load_with(
    src: &str,
    syntax: Syntax,
    path: Option<&Path>,
    query: Option<&str>,
    read: &mut (dyn Files + Send),
) -> LoadedWith {
    load_keeping(src, syntax, path, query, read, None)
}

/// As [`load_with`]; the files as parsed are put into `keep`, for the queries that are asked later.
pub fn load_keeping(
    src: &str,
    syntax: Syntax,
    path: Option<&Path>,
    query: Option<&str>,
    read: &mut (dyn Files + Send),
    keep: Option<&mut Option<Parsed>>,
) -> LoadedWith {
    streamlog_core::deep(|| {
        let load = || lowered(files::assemble(src, syntax, path, query, read, keep)?);
        load().map_err(|first: Vec<Diag>| {
            // An error in the query is told alone: the program has none.
            let asked = first.iter().any(|d| d.file.as_deref() == Some(QUERY_FILE));
            if asked { first } else { recover::every_error(src, syntax, path, query.is_some(), read, first) }
        })
    })
}

/// The program put together from its files, lowered; with the variables of its query and the warnings.
fn lowered((mut surface, names, vars): (ast::SProgram, Vec<String>, Vec<String>)) -> LoadedWith {
    let rows = lower::take_rows(&mut surface);
    let (prog, warnings) = lower::lower_with_rows(&surface, rows)
        .map_err(|ds| ds.into_iter().map(|d| files::named(d, &names)).collect::<Vec<_>>())?;
    Ok((prog, vars, warnings.into_iter().map(|d| files::named(d, &names)).collect()))
}

impl Parsed {
    /// The program of these files asked a query, as [`load_query`] gives it, but the tables that are read
    /// from files are empty: whoever has the program has their rows.
    pub fn ask(&self, query: &str) -> LoadedWith {
        streamlog_core::deep(|| lowered(self.asked(query)?))
    }
}

/// What [`load_with`] gives: the program, the variables of the query and the warnings, or
/// the diagnostics.
pub type LoadedWith = Result<(Program, Vec<String>, Vec<Diag>), Vec<Diag>>;

/// What an item of a file is ([`item_spans`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ItemKind {
    Data,
    Ext,
    Pred,
    Table,
    Proc,
    Clause,
    Main,
}

/// An item of a file as written: its kind, the name it declares or gives a clause to
/// (`main` for the initial process), and where it begins and ends (its first and its last
/// token; the end is just after the last character).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ItemSpan {
    pub kind: ItemKind,
    pub name: String,
    pub start: Pos,
    pub end: Pos,
}

/// The items of the text of one file, in order, as the workspace server needs them to show
/// and to replace definitions. Include lines are not items.
pub fn item_spans(src: &str, syntax: Syntax) -> Result<Vec<ItemSpan>, Diag> {
    use ast::SItem;
    let read = match syntax {
        Syntax::Formal => parser::read_formal(src, 0)?,
        Syntax::Kl1 => kl1::read_kl1(src, 0)?,
    };
    Ok(read
        .items
        .iter()
        .zip(&read.extents)
        .map(|(item, &(start, end))| {
            let (kind, name) = match item {
                SItem::Data { name, .. } => (ItemKind::Data, name.clone()),
                SItem::Ext { name, .. } => (ItemKind::Ext, name.clone()),
                SItem::Pred { name, .. } => (ItemKind::Pred, name.clone()),
                SItem::Table { name, .. } => (ItemKind::Table, name.clone()),
                SItem::Proc { name, .. } => (ItemKind::Proc, name.clone()),
                SItem::Clause { head, .. } => (ItemKind::Clause, head.clone()),
                SItem::Main { .. } => (ItemKind::Main, "main".to_string()),
            };
            ItemSpan { kind, name, start, end }
        })
        .collect())
}

/// The line `line` of `src` with a mark under the column `col`, both counted from 1 in
/// characters, as a diagnostic shows its place (docs/reference/diagnostics.md, *Diagnostics*):
///
/// ```text
///   3 | path(X, Y) :- edge(X, Z), path(Z, Y, W).
///     |                           ^
/// ```
///
/// `None` if `src` has no such line.
pub fn excerpt(src: &str, line: u32, col: u32) -> Option<String> {
    let text = src.lines().nth(usize::try_from(line).ok()?.checked_sub(1)?)?;
    let number = line.to_string();
    // A tab stays a tab under the line, so that the mark stands where the column is.
    let lead: String = text
        .chars()
        .take(col.saturating_sub(1) as usize)
        .map(|c| if c == '\t' { '\t' } else { ' ' })
        .collect();
    Some(format!("  {number} | {text}\n  {} | {lead}^", " ".repeat(number.len())))
}

/// The channel and the value of an input line `c?v` or `c v`: the name ends at the first `?` or
/// white space, so that a `?` inside the value belongs to the value. `None` if the line has
/// neither.
pub fn split_input(line: &str) -> Option<(&str, &str)> {
    let line = line.trim();
    let end = line.find(|c: char| c == '?' || c.is_whitespace())?;
    let (channel, rest) = (&line[..end], line[end..].trim_start());
    Some((channel, rest.strip_prefix('?').unwrap_or(rest).trim()))
}

/// Parses a name-free value of `prog`, such as `{b,c,d}`, `pair(42,done)` or `-1/2`.
pub fn parse_value(prog: &Program, src: &str) -> Result<Term, Diag> {
    parse_written_value(prog, src).map(|v| v.strip())
}

/// Parses a value as written, for reading it at a type (§1.2): a rational literal whose value
/// is an integer, such as `4/2`, comes back ascribed `rat`, so that a check at `int` refuses
/// it. Strip the result ([`Term::strip`]) before it runs. A value may nest as deep as memory allows,
/// so whatever a run writes can be read, a list of any length as `cons(…)` included.
pub fn parse_written_value(prog: &Program, src: &str) -> Result<Term, Diag> {
    streamlog_core::deep(|| value::read_value(prog, src))
}

#[cfg(test)]
mod tests {
    use super::*;
    use streamlog_core::{Style, program_to_string};

    const EX1: &str = r#"
        data atom = done
        Ext: out : ch(pair(int, atom))

        P₀ = (νφ:int)(νc:atom, 2)( (φ! := 42) . c⟨done⟩ . 0
                                  | wait φ(x) . c(y) . out⟨pair(x, y)⟩ . 0 )
    "#;

    const EX2: &str = r#"
        data node = a | b | c | d
        Ext: report : ch(set(node))

        table edge : −node × −node          rows (a,b), (b,c), (c,d)
        pred  path : −node × −node
        path(x, y) :- edge(x, y) . 0
        path(x, y) :- (∃z:node) edge(x, z) . path(z, y) . 0

        P₀ = (∃s:set(node)) (∃y:node) (s = @gpu all(y : path(a, y))) . report⟨s⟩ . 0
    "#;

    const EX3: &str = r#"
        data req = get(ch(int))
        Ext: out : ch(int)

        proc handle : +req × +int
        handle(m, n) :- (∃r:ch(int)) (m = get(r)) . r⟨n⟩ . 0

        proc server : +ch(req) × +int
        server(inbox, n) :- inbox(m) . spawn handle(m, n) . server(inbox, n) . 0

        proc client : +ch(req)
        client(inbox) :- (νreply:int, 1) inbox⟨get(reply)⟩ . reply(v) . out⟨v⟩ . 0

        P₀ = (νinbox:req, 4) spawn server(inbox, 7) . spawn client(inbox) . spawn client(inbox) . 0
    "#;

    fn roundtrip(src: &str) {
        let prog = load_formal(src).unwrap_or_else(|d| panic!("{d:?}"));
        for style in [Style::Unicode, Style::Ascii] {
            let printed = program_to_string(&prog, style);
            let again = load_formal(&printed).unwrap_or_else(|d| panic!("{d:?}\n{printed}"));
            assert_eq!(prog, again, "round trip through {style:?}:\n{printed}");
        }
    }

    #[test]
    fn the_three_examples_of_the_specification_parse_and_round_trip() {
        roundtrip(EX1);
        roundtrip(EX2);
        roundtrip(EX3);
    }

    #[test]
    fn shadowing_becomes_alpha_renaming() {
        let prog = load_formal(
            "ext out : ch(int)\nmain = (exists x:int) (x = 1) . (exists x:int) (x = 2) . out<x> . 0",
        )
        .unwrap();
        let printed = program_to_string(&prog, Style::Ascii);
        assert!(printed.contains("out<x_1>"), "{printed}");
    }

    #[test]
    fn head_must_be_linear_and_tables_have_no_clauses() {
        // N4
        let d = load_formal("proc d : prom(int) * +int\nd(u, u) :- (u := 0) . 0\nmain = 0").unwrap_err();
        assert!(d[0].msg.contains("linear"), "{d:?}");
        // N11
        let d = load_formal("table t : -int rows (1)\nt(x) :- (x = 2) . 0\nmain = 0").unwrap_err();
        assert!(d[0].msg.contains("table"), "{d:?}");
    }

    // -- the KL1-flavoured front-end ---------------------------------------------------

    const EX2_KL1: &str = r#"
        :- data node = a | b | c | d.
        :- ext report : ch(set(node)).

        :- table edge(-node, -node) = {(a,b), (b,c), (c,d)}.
        :- pred path(-node, -node).
        path(X, Y) :- edge(X, Y).
        path(X, Y) :- edge(X, Z), path(Z, Y).

        main :- S = @gpu all(Y : path(a, Y)), report ! S.
    "#;

    const EX3_KL1: &str = r#"
        :- data req = get(ch(int)).
        :- ext out : ch(int).

        :- proc handle(+req, +int).
        handle(M, N) :- M = get(R), R ! N.

        :- proc server(+ch(req), +int).
        server(Inbox, N) :- Inbox ? M, spawn handle(M, N), server(Inbox, N).

        :- proc client(+ch(req)).
        client(Inbox) :- new Reply : ch(int, 1), Inbox ! get(Reply), Reply ? V, out ! V.

        main :- new Inbox : ch(req, 4), spawn server(Inbox, 7), spawn client(Inbox), spawn client(Inbox).
    "#;

    /// The formal rendering with the case of letters ignored: the KL1-flavoured syntax
    /// capitalises variables, and nothing else may differ.
    fn folded(prog: &Program) -> String {
        program_to_string(prog, Style::Ascii).to_lowercase()
    }

    #[test]
    fn kl1_programs_desugar_to_the_programs_of_the_specification() {
        // Implicit variables are bound by ∃ at the front of the clause, in the order in
        // which they are written, at the types the declarations give them.
        for (kl1, formal) in [(EX2_KL1, EX2), (EX3_KL1, EX3)] {
            let sugared = load_kl1(kl1).unwrap_or_else(|d| panic!("{d:?}"));
            let plain = load_formal(formal).unwrap();
            assert_eq!(folded(&sugared), folded(&plain));
        }
    }

    #[test]
    fn every_program_prints_in_kl1_and_reads_back() {
        for src in [EX1, EX2, EX3] {
            let prog = load_formal(src).unwrap();
            let printed = program_to_kl1(&prog).unwrap();
            let again = load_kl1(&printed).unwrap_or_else(|d| panic!("{d:?}\n{printed}"));
            assert_eq!(program_to_kl1(&again).unwrap(), printed);
            assert_eq!(folded(&again), folded(&prog), "{printed}");
        }
    }

    #[test]
    fn kl1_diagnostics() {
        // A type that the declarations do not determine.
        let d = load_kl1(":- ext out : ch(int).\nmain :- X = Y, out ! 1.").unwrap_err();
        assert!(d[0].msg.contains("cannot be inferred"), "{d:?}");
        // The explicit binder settles it.
        load_kl1(":- ext out : ch(int).\nmain :- exists X : int, exists Y : int, X = Y, out ! 1.").unwrap();
        // Variables are capitalised, symbols are not.
        let d = load_kl1(":- ext out : ch(int).\nmain :- new c : ch(int, 1), c ! 1.").unwrap_err();
        assert!(d[0].msg.contains("must be a variable"), "{d:?}");
        let d = load_kl1(":- data Node = a.\nmain :- true.").unwrap_err();
        assert!(d[0].msg.contains("variables"), "{d:?}");
        // `if` and `|` end the sequence they are in.
        let d = load_kl1(":- ext out : ch(int).\nmain :- ( out ! 1 | out ! 2 ), out ! 3.").unwrap_err();
        assert!(d[0].msg.contains("nothing can follow"), "{d:?}");
        // The rules of the language are those of the formal syntax: N4.
        let d = load_kl1(":- proc d(prom(int), +int).\nd(U, U) :- U := 0.\nmain :- true.").unwrap_err();
        assert!(d[0].msg.contains("linear"), "{d:?}");
    }

    #[test]
    fn values_parse_in_canonical_form() {
        let prog = load_formal(EX2).unwrap();
        let v = parse_value(&prog, "{d, b, c, b}").unwrap();
        assert_eq!(v.to_string(), "{b,c,d}");
    }

    fn warnings(src: &str, syntax: Syntax) -> Vec<String> {
        let (_, ws) = load_with_warnings(src, syntax).unwrap();
        ws.iter().map(|d| d.msg.clone()).collect()
    }

    fn refused(src: &str, syntax: Syntax) -> String {
        load(src, syntax).unwrap_err().iter().map(|d| d.msg.clone()).collect::<Vec<_>>().join("; ")
    }

    #[test]
    fn each_anonymous_variable_is_a_variable_of_its_own() {
        // `p(_, _)` takes two arguments that may differ, and prints back as written.
        let src = "pred p : +int × +int\np(_, _) :- 0\nmain = if p(1, 2) then 0 else 0";
        let prog = load_formal(src).unwrap();
        assert!(program_to_string(&prog, Style::Unicode).contains("p(_, _) :- 0"));
        // `_` cannot be bound by `∃`, in either syntax.
        assert!(refused("main = (∃_:int) 0", Syntax::Formal).contains("anonymous variable"));
        assert!(refused("main :- exists _ : int.", Syntax::Kl1).contains("anonymous variable"));
        // Nor stand where nothing could bind it.
        let src = ":- pred first(+list(int), -list(int)).\nfirst([H | _], [H | _]).\nmain :- true.";
        assert!(refused(src, Syntax::Kl1).contains("`_` stands at the output parameter 2"));
    }

    #[test]
    fn a_variable_that_occurs_once_is_warned_about() {
        let src = ":- pred p(+int, -int).\np(X, Y) :- Y = 1.\np(_X, Y) :- Y = 2.\nmain :- true.";
        let ws = warnings(src, Syntax::Kl1);
        assert_eq!(ws.len(), 1, "{ws:?}");
        assert!(ws[0].contains("`X` occurs only once in its clause"), "{ws:?}");
        // In the formal syntax a misspelt constant is a variable, and is warned about.
        let src = "data msg = ping | stop\nproc q : +msg\nq(png) :- 0\nmain = q(stop) . 0";
        let ws = warnings(src, Syntax::Formal);
        assert!(ws.iter().any(|w| w.contains("`png` occurs only once")), "{ws:?}");
        // A declared constant, a channel or a callee is not a variable.
        let src = "ext out : ch(int)\nproc q : +int\nq(x) :- out⟨x⟩ . 0\nmain = q(1) . 0";
        assert!(warnings(src, Syntax::Formal).is_empty());
    }

    #[test]
    fn a_clause_set_covers_every_value() {
        // The witness is the least natural number no clause takes.
        let src = "proc q : +int\nq(0) :- 0\nq(1) :- 0\nmain = q(0) . 0";
        assert!(refused(src, Syntax::Formal).contains("no clause applies to `q(2)`"));
        // Nested constructors, in list notation.
        let src = "proc q : +list(option(int))\nq([]) :- 0\nq([none | _]) :- 0\nmain = q([]) . 0";
        assert!(refused(src, Syntax::Formal).contains("no clause applies to `q([some(_) | _])`"));
        // A guarded clause covers nothing, so a guard on the last clause leaves a gap.
        let src = "proc q : +int\nq(n) :- n > 0 | 0\nmain = q(1) . 0";
        assert!(refused(src, Syntax::Formal).contains("do not cover every value"));
        // So does a clause with a variable twice in its head.
        let src = "proc q : +int × +int\nq(x, x) :- 0\nmain = q(1, 1) . 0";
        assert!(refused(src, Syntax::Formal).contains("no clause applies to `q(_, _)`"));
    }

    #[test]
    fn every_clause_of_a_clause_set_can_apply() {
        // Values are compared, not spellings: at `rat`, `2/2` is `1`.
        let src = "proc q : +rat\nq(1) :- 0\nq(2/2) :- 0\nq(_) :- 0\nmain = q(1) . 0";
        assert!(refused(src, Syntax::Formal).contains("clause 2 of `q` can never apply"));
        let src = "proc q : +string\nq(\"a\") :- 0\nq(\"a\") :- 0\nq(_) :- 0\nmain = q(\"b\") . 0";
        assert!(refused(src, Syntax::Formal).contains("clause 2 of `q` can never apply"));
        // A misspelt constant takes every value, and the message says why.
        let src = "data msg = ping | stop\nproc q : +msg\nq(png) :- 0\nq(stop) :- 0\nmain = q(stop) . 0";
        assert!(refused(src, Syntax::Formal).contains("`png` in clause 1 is a variable"));
    }

    #[test]
    fn a_guard_and_a_send_are_told_apart_by_the_bar() {
        let guard = "ext out : ch(int)\nproc q : +int × +int\nq(x, y) :- x < y | out<x> . 0\nq(_, y) :- out<y> . 0\nmain = q(1, 2) . 0";
        let prog = load_formal(guard).unwrap();
        assert!(prog.written_clauses.values().any(|cs| cs.iter().flatten().any(|c| c.guard.is_some())));
        let send = "ext out : ch(int)\nproc q : +ch(int) × +int\nq(x, y) :- x<y> . 0\nmain = q(out, 2) . 0";
        load_formal(send).unwrap();
        // A body with a `|` of its own is read as a body, for the checker to refuse (§1.6).
        let par = "ext out : ch(int)\nproc q : +int\nq(x) :- out<x> . 0 | out<2> . 0\nmain = q(1) . 0";
        load_formal(par).unwrap();
        let par = ":- ext out : ch(int).\n:- proc q(+int).\nq(X) :- out ! X | out ! 2.\nmain :- q(1).";
        load_kl1(par).unwrap();
    }

    #[test]
    fn the_outputs_of_a_procedure_are_linear_in_its_head() {
        for sig in ["+int × −int", "−int × +int"] {
            let src = format!("proc q : {sig}\nq(x, x) :- 0\nmain = 0");
            assert!(refused(&src, Syntax::Formal).contains("clause heads are linear"), "{sig}");
        }
        // In a pure predicate the same head is a test, or an output equal to an input.
        let src = "pred p : +int × −int\np(x, x) :- 0\nmain = 0";
        load_formal(src).unwrap();
    }

    /// A fresh directory with the given files in it.
    fn files(name: &str, files: &[(&str, &str)]) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("streamlog-files-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        for (path, text) in files {
            let path = dir.join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        dir
    }

    /// The messages that reject the program of a root file.
    fn rejected(dir: &std::path::Path, root: &str) -> Vec<String> {
        match load_file(dir.join(root)) {
            Ok(_) => panic!("{root} is accepted"),
            Err(ds) => ds.iter().map(|d| d.located(root)).collect(),
        }
    }

    #[test]
    fn a_program_is_read_from_its_files_each_once() {
        let dir = files(
            "once",
            &[
                ("main.sl", "include \"sub/a.kl1\"\ninclude \"sub/a.kl1\"\nmain = (∃x:int) once p(x) . 0\n"),
                (
                    "sub/a.kl1",
                    ":- include(\"b.sl\").\n:- include(\"../main.sl\").\n:- pred p(-int).\np(X) :- q(X).\n",
                ),
                ("sub/b.sl", "include \"a.kl1\"\npred q : −int\nq(1) :- 0\n"),
            ],
        );
        let (prog, warnings) = load_file(dir.join("main.sl")).unwrap();
        assert!(warnings.is_empty(), "{warnings:?}");
        // The root's include lines are kept as written, and what the others declare is
        // marked as theirs: the printers of the program as written print the root.
        assert_eq!(prog.sources.includes.len(), 2);
        let included: Vec<&str> = prog.sources.included.keys().map(|s| s.as_str()).collect();
        assert_eq!(included, ["p", "q"]);
        let printed = program_to_string(&prog, Style::Unicode);
        assert!(printed.starts_with("include \"sub/a.kl1\"\ninclude \"sub/a.kl1\"\nmain = "), "{printed}");
        let kl1 = program_to_kl1(&prog).unwrap();
        assert!(kl1.starts_with(":- include(\"sub/a.kl1\").\n"), "{kl1}");
        assert!(!kl1.contains(":- pred"), "{kl1}");
        // The whole program, in the order the files were read.
        let all = streamlog_core::expansion_to_string(&prog, Style::Unicode);
        let (p, q) = (all.find("pred p").unwrap(), all.find("pred q").unwrap());
        assert!(p < q, "{all}");
    }

    #[test]
    fn the_rules_of_included_files_are_kept() {
        let dir = files(
            "rules",
            &[
                ("two.sl", "pred q : −int\nq(1) :- 0\ninclude \"lib.sl\"\nmain = 0\n"),
                ("apart.kl1", ":- include(\"lib.sl\").\nq(2).\nmain :- true.\n"),
                ("main.sl", "include \"other.sl\"\nmain = 0\n"),
                ("other.sl", "main = 0\n"),
                ("missing.sl", "\ninclude \"none.sl\"\nmain = 0\n"),
                ("lib.sl", "pred q : −int\nq(0) :- 0\n"),
            ],
        );
        let two = rejected(&dir, "two.sl");
        assert!(
            two[0].contains("lib.sl:1:1: `q` is declared in two files: in the root file at 1:1"),
            "{two:?}"
        );
        let apart = rejected(&dir, "apart.kl1");
        assert!(apart[0].starts_with("apart.kl1:2:1: a clause of `q` stands apart"), "{apart:?}");
        let main = rejected(&dir, "main.sl");
        assert!(main[0].contains("other.sl:1:1: the initial process stands in the root file"), "{main:?}");
        let missing = rejected(&dir, "missing.sl");
        assert!(missing[0].starts_with("missing.sl:2:1: cannot read the included file"), "{missing:?}");
    }

    #[test]
    fn a_name_of_an_included_file_that_kl1_cannot_spell_is_refused_in_print() {
        let dir = files(
            "spell",
            &[
                ("colors.sl", "data color = Red | Green\next out : ch(color)\n"),
                ("r.sl", "include \"colors.sl\"\nmain = out⟨Red⟩ . 0\n"),
            ],
        );
        let (prog, _) = load_file(dir.join("r.sl")).unwrap();
        // The root alone is printed, and it uses `Red`, which KL1 reads as a variable.
        let why = program_to_kl1(&prog).unwrap_err();
        assert!(why.contains("the constructor `Red`"), "{why}");
        assert!(program_to_string(&prog, Style::Unicode).contains("out⟨Red⟩"));
    }

    #[test]
    fn text_without_a_file_may_include_modules_but_no_files() {
        load_kl1(":- include(numkit).\n:- ext out : ch(int).\nmain :- once numkit::gcd(4, 6, G), out ! G.\n")
            .unwrap();
        let why = refused("include \"a.sl\"\nmain = 0", Syntax::Formal);
        assert!(why.contains("given without a directory") && why.contains("load_file"), "{why}");
        // The parsers alone resolve nothing.
        let why = parse_formal("include listkit\nmain = 0").unwrap_err().msg;
        assert!(why.contains("resolved by the loader"), "{why}");
        let why = refused("include lists\nmain = 0", Syntax::Formal);
        assert!(why.contains("no module `lists`; its modules are listkit, mapkit, numkit"), "{why}");
    }

    #[test]
    fn an_excerpt_marks_the_column_under_the_line() {
        let src = "first\n\tx :- ∃y, z\r\nlast";
        assert_eq!(excerpt(src, 2, 7).unwrap(), "  2 | \tx :- ∃y, z\n    | \t     ^");
        assert_eq!(excerpt(src, 3, 1).unwrap(), "  3 | last\n    | ^");
        assert_eq!(excerpt(src, 4, 1), None);
        assert_eq!(excerpt(src, 0, 1), None);
        // The places of a checker's messages, where they begin.
        let (prog, _) = load_in(
            ":- pred p(-int).\np(1).\np(2).\n:- proc q(+int).\nq(_) :- true.\nmain :- q(1).\n",
            Syntax::Kl1,
            None,
        )
        .unwrap();
        let at = |place: &str| prog.sources.spot(place).map(|s| (s.line, s.col));
        assert_eq!(at("signature of p"), Some((1, 1)));
        assert_eq!(at("clause 2 of p"), Some((3, 1)));
        assert_eq!(at("clause of q"), Some((5, 1)));
        assert_eq!(at("procedure q"), Some((4, 1)));
        assert_eq!(at("main"), Some((6, 1)));
    }

    #[test]
    fn every_name_of_a_module_is_in_its_namespace() {
        for (module, _) in MODULES {
            let (prog, warnings) =
                load_with_warnings(&format!(":- include({module}).\nmain :- true.\n"), Syntax::Kl1).unwrap();
            assert!(warnings.is_empty(), "{module}: {warnings:?}");
            assert!(!prog.sources.included.is_empty(), "{module}");
            for (name, file) in &prog.sources.included {
                // A channel name is never qualified (§1.1): a module's environment channels
                // carry its name as a prefix instead (`host_out`).
                let channel =
                    prog.ext_payload(name).is_some() && name.as_str().starts_with(&format!("{module}_"));
                assert!(
                    channel || name.as_str().starts_with(&format!("{module}::")),
                    "{module} declares `{name}`"
                );
                assert_eq!(file, &format!("<{module}>"));
            }
        }
    }
}
