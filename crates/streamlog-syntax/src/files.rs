//! Programs from several files (docs/language/syntax.md, *Included files*). A program is the items of
//! its root file and of every file that file includes, transitively, each file read once:
//! a file included twice, or a cycle of includes, is read once. Each file is in the syntax
//! its name says, and the modules of the standard library are files that the binary holds.
//!
//! The files are read in a fixed order, which is also the order of their items in the
//! program and in `fmt --expand`: the root first, then each file the first time an include
//! line reaches it, depth first. Each file is then translated in its own syntax
//! (`crate::parser::finish`), with the declarations of all the other files in view, and the
//! items are put together for one lowering.
//!
//! Rules: every symbol and data type is declared once, in one file; the clauses of a
//! predicate or procedure stand in the file that declares it, since their order is their
//! meaning and the order of files has none; the initial process stands in the root file; and
//! what holds between a program and the library modules it includes (§1.1, L1 to L4;
//! [`PUBLIC`]).

use crate::ast::{SInclude, SItem, SParam, SProgram};
use crate::data::{Column, Encoding, Format, decode_owned};
use crate::kl1::read_kl1;
use crate::lexer::{Diag, Pos, Tok, lex_all};
use crate::parser::{finish, read_formal};
use crate::query::ask;
use crate::{Files, Syntax};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use streamlog_core::{Spot, namespace};

/// The modules of the standard library, written in StreamLog (`lib/` in this crate):
/// their names, the namespace of everything they declare, and their sources.
pub const MODULES: &[(&str, &str)] = &[
    ("listkit", include_str!("../lib/listkit.kl1")),
    ("mapkit", include_str!("../lib/mapkit.kl1")),
    ("numkit", include_str!("../lib/numkit.kl1")),
    ("textkit", include_str!("../lib/textkit.kl1")),
    ("host", include_str!("../lib/host.kl1")),
];

/// What a module promises to the programs that include it (§1.1 of the specification, *Library
/// modules*).
pub struct Public {
    pub module: &'static str,
    /// The names a program may use, without the namespace: predicates, procedures, data types and
    /// the constructors of those types that a program may build and take apart. A name can be added
    /// later and never taken back.
    pub names: &'static [&'static str],
    /// The public types with public constructors that are open: the module may add cases at their end,
    /// so a clause set over one ends with a clause for the cases it does not know. A type that is not
    /// here is closed, and stays as it is. An open type can be closed later, never the reverse.
    pub open: &'static [&'static str],
    /// Its channels of `Ext`, which have no namespace: these, for good.
    pub channels: &'static [&'static str],
}

/// The public names of the modules. `docs/reference/standard-library.md`, *The standard library*, says what they mean;
/// a test compares the two.
pub const PUBLIC: &[Public] = &[
    Public {
        module: "listkit",
        names: &[
            "length",
            "append",
            "reverse",
            "nth",
            "last",
            "take",
            "drop",
            "elem",
            "select",
            "permutation",
            "split",
            "zip",
            "concat",
            "sum",
            "rat_sum",
            "msort",
            "to_set",
            "max",
            "min",
        ],
        open: &[],
        channels: &[],
    },
    Public {
        module: "mapkit",
        names: &["get", "has", "put", "del", "keys", "values", "of_list", "put_all"],
        open: &[],
        channels: &[],
    },
    Public {
        module: "numkit",
        names: &[
            "between",
            "numlist",
            "abs",
            "rat_abs",
            "sign",
            "rat_sign",
            "min",
            "max",
            "gcd",
            "lcm",
            "pow",
            "isqrt",
            "divides",
            "even",
            "odd",
            "rat_ceiling",
        ],
        open: &[],
        channels: &[],
    },
    Public {
        module: "textkit",
        names: &[
            "codes",
            "of_codes",
            "concat",
            "join",
            "find",
            "contains",
            "starts_with",
            "ends_with",
            "cut",
            "split",
            "replace",
            "lines",
            "words",
            "trim",
        ],
        open: &[],
        channels: &[],
    },
    Public {
        module: "host",
        names: &[
            // Procedures.
            "start",
            "now",
            "after",
            "random",
            "args",
            "env",
            "alarm",
            "cancel",
            "read_file",
            "write_file",
            "append_file",
            "list_dir",
            "listen",
            "connect",
            "accept",
            "receive",
            "receive_line",
            "send",
            "send_line",
            "finish",
            // Types whose constructors are the module's own: what the ends that a program holds carry.
            "message",
            "order",
            // Types with their constructors.
            "link",
            "no_link",
            "reply",
            "time",
            "fired",
            "number",
            "strings",
            "text",
            "unset",
            "done",
            "failed",
            "cancelled",
            "late",
            "ended",
        ],
        open: &["reply"],
        channels: &["host_out", "host_in"],
    },
];

/// Whether the text has an initial process, as a program does; a file without one is a file
/// for others to include. Text that does not parse counts as a program, so that its
/// errors are reported when it is loaded.
pub fn has_initial_process(src: &str, syntax: Syntax) -> bool {
    read(src, syntax, 0).map_or(true, |prog| prog.items.iter().any(|item| matches!(item, SItem::Main { .. })))
}

/// The source of a module of the standard library, if there is one of that name.
pub fn module_source(name: &str) -> Option<&'static str> {
    MODULES.iter().find(|(m, _)| *m == name).map(|(_, src)| *src)
}

#[derive(Clone)]
pub(crate) struct File {
    /// The name diagnostics give it: the path as the include line leads to it, or
    /// `<listkit>` for a module of the library.
    pub(crate) name: String,
    /// Whether it is a module of the standard library.
    pub(crate) module: bool,
    /// The directory its own include lines are relative to; none for a text given without
    /// one, and for the library.
    pub(crate) dir: Option<PathBuf>,
    pub(crate) prog: SProgram,
    /// The text, for the rules on the names of modules; none for a module, and none for a root
    /// that includes nothing.
    pub(crate) src: Option<String>,
}

/// The files of a program, read and parsed: queries are asked of them without reading a file again
/// ([`Parsed::ask`]). The rows of the tables read from files are not kept here, but in the program.
#[derive(Clone)]
pub struct Parsed {
    files: Vec<File>,
    /// The names of the files, and after them those of the files of the tables.
    names: Vec<String>,
}

impl Parsed {
    fn of(files: &[File], names: &[String]) -> Parsed {
        let mut files = files.to_vec();
        for item in files.iter_mut().flat_map(|f| &mut f.prog.items) {
            if let SItem::Table { file_rows, .. } = item {
                *file_rows = Default::default();
            }
        }
        Parsed { files, names: names.to_vec() }
    }

    /// The program asked `query`, as [`assemble`] puts it together, with the names of its files and
    /// the variables of the query.
    pub(crate) fn asked(&self, query: &str) -> Result<(SProgram, Vec<String>, Vec<String>), Vec<Diag>> {
        let (mut files, mut names) = (self.files.clone(), self.names.clone());
        let vars = pose(query, names.len(), &mut files)?;
        names.push(QUERY_FILE.to_string());
        Ok((put_together(files, &names)?, names, vars))
    }
}

/// Asks the program of the files `query`, which becomes their last, with the number `index` in the
/// positions of its text; the variables whose values an answer gives.
fn pose(query: &str, index: usize, files: &mut Vec<File>) -> Result<Vec<String>, Vec<Diag>> {
    let kl1 = files[0].prog.kl1;
    let syntax = if kl1 { Syntax::Kl1 } else { Syntax::Formal };
    let context: Vec<SItem> =
        files.iter().flat_map(|f| f.prog.items.iter().filter_map(declaration)).collect();
    let index =
        u32::try_from(index).map_err(|_| vec![Diag::new("a program is read from at most 2³² files")])?;
    let asked = ask(query, syntax, index, &context).map_err(|mut d| {
        d.file = Some(QUERY_FILE.to_string());
        vec![d]
    })?;
    // The query's initial process stands in the root, where the rules want it.
    files[0].prog.items.retain(|item| !matches!(item, SItem::Main { .. }));
    files[0].prog.items.push(asked.main);
    let prog = SProgram { items: asked.items, kl1, ..SProgram::default() };
    let src = Some(query.to_string());
    files.push(File { name: QUERY_FILE.to_string(), module: false, dir: None, prog, src });
    Ok(asked.vars)
}

/// The name under which diagnostics about a query stand (`streamlog query`).
pub const QUERY_FILE: &str = "<query>";

/// Puts a program together from its root file, given as text in `syntax`, with `path` the
/// file it was read from, which its include lines are relative to; also the names of its
/// files, in the loader's order, the root's empty. Diagnostics about another file carry that
/// file's name (`Diag::file`); those about the root carry none.
///
/// With a `query`, the program is asked it (`crate::query`): the query is read as the last
/// file, [`QUERY_FILE`], and its initial process takes the place of the root's. The third
/// result is then the variables whose values an answer gives. The files as parsed are put into `keep`,
/// if it is given.
pub(crate) fn assemble(
    src: &str,
    syntax: Syntax,
    path: Option<&Path>,
    query: Option<&str>,
    read_file: &mut dyn Files,
    keep: Option<&mut Option<Parsed>>,
) -> Result<(SProgram, Vec<String>, Vec<String>), Vec<Diag>> {
    let root = read(src, syntax, 0).map_err(|d| vec![d])?;
    let comments = place_comments(src, &root);
    let dir = path.map(|p| p.parent().map(Path::to_path_buf).unwrap_or_default());
    let text = (!root.includes.is_empty()).then(|| src.to_string());
    let mut files = vec![File { name: String::new(), module: false, dir, prog: root, src: text }];
    let mut seen = BTreeMap::new();
    // An include line that leads back to the root reads nothing.
    if let Some(canonical) = path.and_then(|p| std::fs::canonicalize(p).ok()) {
        seen.insert(canonical.display().to_string(), 0);
    }
    let visited = visit(0, &mut files, &mut seen, read_file);
    let names: Vec<String> = files.iter().map(|f| f.name.clone()).collect();
    visited.map_err(|d| vec![named(d, &names)])?;
    let vars = match query {
        Some(text) => pose(text, files.len(), &mut files)?,
        None => Vec::new(),
    };
    let mut names: Vec<String> = files.iter().map(|f| f.name.clone()).collect();
    // The files tables are read from come after the program's own, in the list of names.
    let data = load_tables(&mut files, read_file).map_err(|d| vec![named(d, &names)])?;
    names.extend(data);
    if let Some(keep) = keep {
        *keep = Some(Parsed::of(&files, &names));
    }
    let mut prog = put_together(files, &names)?;
    prog.comments = comments;
    Ok((prog, names, vars))
}

/// The program of the files, once they and the rows of their tables have been read: the rules on what
/// files may hold, and the translation of each. `names` are its files in the loader's order.
pub(crate) fn put_together(mut files: Vec<File>, names: &[String]) -> Result<SProgram, Vec<Diag>> {
    let spots = spots(&files);
    if files.len() == 1 {
        let mut prog = files.pop().expect("the root").prog;
        finish(&mut prog, &[]).map_err(|d| vec![d])?;
        prog.spots = spots;
        prog.names = names.to_vec();
        return Ok(prog);
    }
    let rules = rules(&files);
    if !rules.is_empty() {
        return Err(rules.into_iter().map(|d| named(d, names)).collect());
    }
    let mut merged = SProgram { kl1: files[0].prog.kl1, spots, names: names.to_vec(), ..SProgram::default() };
    merged.includes = files[0].prog.includes.clone();
    for f in &files[1..] {
        let names = declared(&f.prog.items).into_iter().filter(|(name, _)| !name.starts_with("constructor "));
        merged.included.extend(names.map(|(name, _)| (name, f.name.clone())));
    }
    let mut finished = Vec::with_capacity(files.len());
    for (i, f) in files.iter().enumerate() {
        let context: Vec<SItem> = files
            .iter()
            .enumerate()
            .filter(|(j, _)| *j != i)
            .flat_map(|(_, g)| g.prog.items.iter().filter_map(declaration))
            .collect();
        // A module knows all cases of its own types.
        let open = if f.module { BTreeSet::new() } else { open_types(&files) };
        let mut prog = SProgram { items: f.prog.items.clone(), kl1: f.prog.kl1, open, ..SProgram::default() };
        finish(&mut prog, &context).map_err(|d| vec![named(d, names)])?;
        finished.push(prog);
    }
    for prog in finished {
        merged.items.extend(prog.items);
        merged.warnings.extend(prog.warnings.into_iter().map(|d| named(d, names)));
        merged.written.extend(prog.written);
    }
    Ok(merged)
}

/// The diagnostic with the name of its file, if that is not the root: `names` are the files
/// of the program in the loader's order.
pub(crate) fn named(mut d: Diag, names: &[String]) -> Diag {
    if let Some(Pos { file, .. }) = d.pos {
        if file > 0 && d.file.is_none() {
            d.file = names.get(file as usize).cloned();
        }
    }
    d
}

fn read(src: &str, syntax: Syntax, file: u32) -> Result<SProgram, Diag> {
    match syntax {
        Syntax::Formal => read_formal(src, file),
        Syntax::Kl1 => read_kl1(src, file),
    }
}

/// What an include line leads to.
pub(crate) struct Included {
    /// What tells it from every other: a module, or the file it is.
    pub key: String,
    pub name: String,
    pub src: String,
    pub syntax: Syntax,
    /// The directory that its own include lines are relative to.
    pub dir: Option<PathBuf>,
}

/// Finds and reads what an include line at `pos` leads to, in a file of the directory `dir`.
pub(crate) fn resolve(
    target: &SInclude,
    pos: Pos,
    dir: Option<&Path>,
    read_file: &mut dyn Files,
) -> Result<Included, Diag> {
    match target {
        SInclude::Module(module) => {
            let Some(src) = module_source(module) else {
                let known: Vec<&str> = MODULES.iter().map(|(m, _)| *m).collect();
                return Err(Diag::at(
                    pos,
                    format!(
                        "the standard library has no module `{module}`; its modules are {} (docs/reference/standard-library.md, *The standard library*)",
                        known.join(", ")
                    ),
                ));
            };
            Ok(Included {
                key: format!("module {module}"),
                name: format!("<{module}>"),
                src: src.to_string(),
                syntax: Syntax::Kl1,
                dir: None,
            })
        }
        SInclude::File(path) => {
            let Some(dir) = dir else {
                return Err(Diag::at(
                    pos,
                    format!(
                        "`{path}` would be read relative to the file that includes it, and this text was given without a directory: read the program from its file (`streamlog_syntax::load_file`)"
                    ),
                ));
            };
            let full = dir.join(path);
            let cannot =
                |e| Diag::at(pos, format!("cannot read the included file `{}`: {e}", full.display()));
            let canonical = std::fs::canonicalize(&full).map_err(cannot)?;
            let src = read_file.source(&full).map_err(cannot)?;
            Ok(Included {
                key: canonical.display().to_string(),
                name: full.display().to_string(),
                src,
                syntax: Syntax::of_path(path),
                dir: full.parent().map(Path::to_path_buf),
            })
        }
    }
}

/// Reads the files that file `i` includes, depth first, each once.
fn visit(
    i: usize,
    files: &mut Vec<File>,
    seen: &mut BTreeMap<String, usize>,
    read_file: &mut dyn Files,
) -> Result<(), Diag> {
    let includes = files[i].prog.includes.clone();
    for (target, pos) in includes {
        let module = matches!(target, SInclude::Module(_));
        let Included { key, name, src, syntax, dir } =
            resolve(&target, pos, files[i].dir.as_deref(), read_file)?;
        if seen.contains_key(&key) {
            continue;
        }
        let index = files.len();
        let Ok(file) = u32::try_from(index) else {
            return Err(Diag::at(pos, "a program is read from at most 2³² files"));
        };
        let prog = read(&src, syntax, file).map_err(|mut d| {
            // A diagnostic about a file not in the list yet is named here.
            d.file = Some(name.clone());
            d
        })?;
        seen.insert(key, index);
        let src = (!module).then_some(src);
        files.push(File { name, module, dir, prog, src });
        visit(index, files, seen, read_file)?;
    }
    Ok(())
}

/// The declaration an item is, for the other files to see: a table without the rows read
/// from its file, which no other file needs.
fn declaration(item: &SItem) -> Option<SItem> {
    if !is_declaration(item) {
        return None;
    }
    let mut item = item.clone();
    if let SItem::Table { file_rows, .. } = &mut item {
        *file_rows = Default::default();
    }
    Some(item)
}

/// Reads the rows of every table declared `from "file"` (docs/reference/files.md, *Tables read from
/// files*), relative to the directory of the declaring file, when the program is loaded.
/// Each data file gets an index after the program's files, so that a message about one of
/// its cells names it; the names of the data files, in that order.
fn load_tables(files: &mut [File], read_file: &mut dyn Files) -> Result<Vec<String>, Diag> {
    let mut data = Vec::new();
    for i in 0..files.len() {
        for k in 0..files[i].prog.items.len() {
            load_table(files, i, k, read_file, &mut data)?;
        }
    }
    Ok(data)
}

/// Reads the rows of item `k` of file `i`, if it is a table with a file, whose name is added to `data`.
pub(crate) fn load_table(
    files: &mut [File],
    i: usize,
    k: usize,
    read_file: &mut dyn Files,
    data: &mut Vec<String>,
) -> Result<(), Diag> {
    let SItem::Table { name, params, source: Some(source), .. } = &files[i].prog.items[k] else {
        return Ok(());
    };
    let (name, source) = (name.clone(), source.clone());
    let mut columns = Vec::with_capacity(params.len());
    for (j, param) in params.iter().enumerate() {
        let (SParam::Val(_, ty) | SParam::Prom(ty)) = param;
        let Some(column) = Column::of(ty) else {
            return Err(Diag::at(
                source.pos,
                format!(
                    "column {} of `{name}` has a type that a file does not hold: the columns of a table read from a file are of type int, rat, string or a data type without type arguments",
                    j + 1
                ),
            ));
        };
        columns.push(column);
    }
    let Some(dir) = files[i].dir.clone() else {
        return Err(Diag::at(
            source.pos,
            format!(
                "`{}` would be read relative to the file that declares the table, and this text was given without a directory: read the program from its file (`streamlog_syntax::load_file`)",
                source.path
            ),
        ));
    };
    let format = match &source.format {
        Some(f) => Format::parse(f).ok_or_else(|| {
            Diag::at(source.pos, format!("`{f}` is no format of a table file; the formats are {}", Format::NAMES))
        })?,
        None => Format::of_path(&source.path).ok_or_else(|| {
            Diag::at(
                source.pos,
                format!(
                    "the extension of `{}` names no format of a table file ({}); name one with `format \"…\"`",
                    source.path,
                    Format::EXTENSIONS
                ),
            )
        })?,
    };
    let declared = match &source.encoding {
        Some(e) => Some(Encoding::parse(e).ok_or_else(|| {
            Diag::at(
                source.pos,
                format!("`{e}` is no encoding of a table file; the encodings are {}", Encoding::NAMES),
            )
        })?),
        None => None,
    };
    let full = dir.join(&source.path);
    let bytes = read_file
        .table(&full)
        .map_err(|e| Diag::at(source.pos, format!("cannot read the table file `{}`: {e}", full.display())))?;
    let Ok(file) = u32::try_from(files.len() + data.len()) else {
        return Err(Diag::at(source.pos, "a program is read from at most 2³² files"));
    };
    let file_name = full.display().to_string();
    let in_file = |d: Diag| Diag { file: Some(file_name.clone()), ..d };
    let (text, _) = decode_owned(bytes, declared)
        .map_err(|e| in_file(Diag::at(e.pos(file), format!("{} (byte {})", e.msg, e.offset))))?;
    let rows = format.table(&text, &columns, file).map_err(in_file)?;
    data.push(file_name);
    if let SItem::Table { file_rows, .. } = &mut files[i].prog.items[k] {
        *file_rows = Arc::new(rows);
    }
    Ok(())
}

pub(crate) fn is_declaration(item: &SItem) -> bool {
    matches!(
        item,
        SItem::Data { .. }
            | SItem::Ext { .. }
            | SItem::Pred { .. }
            | SItem::Table { .. }
            | SItem::Proc { .. }
    )
}

/// What the items declare, with where: data types, constructors, environment channels,
/// tables, predicates and procedures. A data type is listed under its own name; its
/// constructors are listed with the prefix `constructor `, since the two may coincide.
pub(crate) fn declared(items: &[SItem]) -> Vec<(String, Pos)> {
    let mut out = Vec::new();
    for item in items {
        match item {
            SItem::Data { name, alts, pos, .. } => {
                out.push((name.clone(), *pos));
                out.extend(alts.iter().map(|(c, _)| (format!("constructor {c}"), *pos)));
            }
            SItem::Ext { name, pos, .. }
            | SItem::Pred { name, pos, .. }
            | SItem::Table { name, pos, .. }
            | SItem::Proc { name, pos, .. } => out.push((name.clone(), *pos)),
            _ => {}
        }
    }
    out
}

/// Where the places that a message of the checker names begin, in the items as the files
/// wrote them (`streamlog_core::Sources::spots`). The clauses of a predicate are numbered
/// as the checker numbers them, in the order written, and so are those of a procedure's
/// clause set; `clause of q` is the first clause of `q`.
fn spots(files: &[File]) -> BTreeMap<String, Spot> {
    let mut out = BTreeMap::new();
    let mut clauses: BTreeMap<&str, usize> = BTreeMap::new();
    for f in files {
        let spot = |pos: &Pos| Spot { file: f.name.clone(), line: pos.line, col: pos.col };
        for item in &f.prog.items {
            let mut at = |place: String, pos: &Pos| {
                out.entry(place).or_insert_with(|| spot(pos));
            };
            match item {
                SItem::Data { name, pos, .. } => at(format!("data {name}"), pos),
                SItem::Ext { name, pos, .. } => at(format!("ext {name}"), pos),
                SItem::Pred { name, pos, .. } => at(format!("signature of {name}"), pos),
                SItem::Table { name, pos, .. } => {
                    at(format!("signature of {name}"), pos);
                    at(format!("table {name}"), pos);
                }
                SItem::Proc { name, pos, .. } => {
                    at(format!("signature of {name}"), pos);
                    at(format!("procedure {name}"), pos);
                }
                SItem::Clause { head, pos, .. } => {
                    let n = clauses.entry(head.as_str()).or_insert(0);
                    *n += 1;
                    if *n == 1 {
                        at(format!("clause of {head}"), pos);
                    }
                    at(format!("clause {n} of {head}"), pos);
                }
                SItem::Main { pos, .. } => at("main".to_string(), pos),
            }
        }
    }
    out
}

/// Each comment of the root file under the place of the item that follows it in the
/// source (`streamlog_core::Sources::comments`): `header` before the first token, `end`
/// after the last item. A comment inside an item, or after it on its last line, goes with
/// the next item: the printers keep every comment, near where it stood.
fn place_comments(src: &str, root: &SProgram) -> BTreeMap<String, Vec<String>> {
    let (found, first) = crate::lexer::comments(src);
    let mut starts: Vec<(u32, String)> = Vec::new();
    for (i, (_, pos)) in root.includes.iter().enumerate() {
        starts.push((pos.line, format!("include {}", i + 1)));
    }
    let mut clauses: BTreeMap<&str, usize> = BTreeMap::new();
    for item in &root.items {
        let (line, place) = match item {
            SItem::Data { name, pos, .. } => (pos.line, format!("data {name}")),
            SItem::Ext { name, pos, .. } => (pos.line, format!("ext {name}")),
            SItem::Pred { name, pos, .. }
            | SItem::Table { name, pos, .. }
            | SItem::Proc { name, pos, .. } => (pos.line, format!("signature of {name}")),
            SItem::Clause { head, pos, .. } => {
                let n = clauses.entry(head.as_str()).or_insert(0);
                *n += 1;
                (pos.line, format!("clause {n} of {head}"))
            }
            SItem::Main { pos, .. } => (pos.line, "main".to_string()),
        };
        starts.push((line, place));
    }
    starts.sort_by_key(|(line, _)| *line);
    let mut out: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (line, text) in found {
        let place = if first.is_none_or(|f| line < f) {
            "header".to_string()
        } else {
            starts
                .iter()
                .find(|(start, _)| *start > line)
                .map_or("end".to_string(), |(_, place)| place.clone())
        };
        out.entry(place).or_default().push(text);
    }
    out
}

/// The rules on what files may hold, checked before anything is translated.
fn rules(files: &[File]) -> Vec<Diag> {
    let mut diags = Vec::new();
    let mut home: BTreeMap<String, (usize, Pos)> = BTreeMap::new();
    let mut twice = Vec::new();
    for (i, f) in files.iter().enumerate() {
        for (name, pos) in declared(&f.prog.items) {
            match home.get(&name) {
                Some((j, first)) if *j != i => {
                    let shown = name.strip_prefix("constructor ").unwrap_or(&name);
                    twice.push(name.clone());
                    // The message stands at the program's own declaration, not in a module
                    // of the library; otherwise at the later one.
                    // (A position names its file, `Pos::file`.)
                    let (at, (there, other)) =
                        if f.module && !files[*j].module { (*first, (i, pos)) } else { (pos, (*j, *first)) };
                    diags.push(Diag::at(
                        at,
                        format!(
                            "`{shown}` is declared in two files: in {} at {other}, and here; a name is declared once, in one file (docs/language/syntax.md, *Included files*)",
                            spelled(files, there)
                        ),
                    ));
                }
                Some(_) => {}
                None => {
                    home.insert(name, (i, pos));
                }
            }
        }
    }
    for (i, f) in files.iter().enumerate() {
        for item in &f.prog.items {
            match item {
                SItem::Clause { head, pos, .. } => {
                    // A name declared twice has been reported; where its clauses stand is moot.
                    let apart = home.get(head).filter(|(j, _)| *j != i && !twice.contains(head));
                    if let Some((j, _)) = apart {
                        diags.push(Diag::at(
                            *pos,
                            format!(
                                "a clause of `{head}` stands apart from its declaration, which is in {}: the clauses of a predicate or procedure stand in the file that declares it, since their order is their meaning and the order of files has none (docs/language/syntax.md, *Included files*)",
                                spelled(files, *j)
                            ),
                        ));
                    }
                }
                SItem::Main { pos, .. } if i > 0 => diags.push(Diag::at(
                    *pos,
                    "the initial process stands in the root file, and this file is included (docs/language/syntax.md, *Included files*)",
                )),
                _ => {}
            }
        }
    }
    diags.extend(module_rules(files, &home, &twice));
    diags
}

/// The modules among the files, with what they promise.
fn included(files: &[File]) -> Vec<&'static Public> {
    PUBLIC.iter().filter(|p| files.iter().any(|f| f.module && f.name == format!("<{}>", p.module))).collect()
}

/// The open types of the modules among the files.
fn open_types(files: &[File]) -> BTreeSet<String> {
    included(files).iter().flat_map(|p| p.open.iter().map(|t| format!("{}::{t}", p.module))).collect()
}

/// L2 of §1.1: the program's own part, which is every file that is no module, declares no name in the
/// namespace of a module it includes, mentions no name there that is not public, and does not use
/// the module's channels. A program that does not include the module is free to do all of that.
/// `home` is where each name is declared, and `twice` the names whose second declaration has been
/// reported.
pub(crate) fn module_rules(
    files: &[File],
    home: &BTreeMap<String, (usize, Pos)>,
    twice: &[String],
) -> Vec<Diag> {
    let mut diags = Vec::new();
    let included = included(files);
    if included.is_empty() {
        return diags;
    }
    let of = |name: &str| included.iter().find(|p| namespace(name) == Some(p.module)).copied();
    for (i, f) in files.iter().enumerate().filter(|(_, f)| !f.module) {
        let own: Vec<String> = declared(&f.prog.items)
            .into_iter()
            .filter_map(|(name, pos)| {
                let shown = name.strip_prefix("constructor ").unwrap_or(&name).to_string();
                let module = of(&shown)?.module;
                if home.get(&name).is_some_and(|(j, _)| *j == i) && !twice.contains(&name) {
                    diags.push(Diag::at(
                        pos,
                        format!(
                            "`{shown}` is in the namespace of the module `{module}`, which this program includes: nothing can be declared there (§1.1, L2); a namespace of your own will do"
                        ),
                    ));
                }
                Some(shown)
            })
            .collect();
        let Some((tokens, _)) = f.src.as_deref().map(|src| lex_all(src, i as u32)) else { continue };
        let mut said: Vec<String> = own;
        for t in tokens {
            let Tok::Ident(name) = t.tok else { continue };
            if said.contains(&name) || twice.contains(&name) {
                continue;
            }
            let message = if let Some(p) = included.iter().find(|p| p.channels.contains(&name.as_str())) {
                format!(
                    "`{name}` is a channel of the module `{0}`, and only the module uses it (§1.1, L2): ask through the procedures of `{0}`",
                    p.module
                )
            } else if let Some(p) = of(&name).filter(|p| {
                // A name that the module does not have is reported as unknown, where it stands.
                let short = &name[p.module.len() + 2..];
                !p.names.contains(&short)
                    && (home.contains_key(&name) || home.contains_key(&format!("constructor {name}")))
            }) {
                format!(
                    "`{name}` is not a public name of the module `{}`: only the module itself uses it (§1.1, L2); the public names are in docs/reference/standard-library.md, *The standard library*",
                    p.module
                )
            } else {
                continue;
            };
            diags.push(Diag::at(t.pos, message));
            said.push(name);
        }
    }
    diags
}

/// A file as a message names it.
fn spelled(files: &[File], i: usize) -> String {
    if i == 0 { "the root file".to_string() } else { format!("`{}`", files[i].name) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lexer::lex_file;

    /// A text of the repository with the line ends it has there: Git on Windows may check it out with
    /// CR LF.
    fn lf(text: &str) -> String {
        text.replace("\r\n", "\n")
    }

    fn reference() -> String {
        lf(include_str!("../../../docs/reference/standard-library.md"))
    }

    /// The identifiers of a text, with whether `(` follows.
    fn idents(text: &str) -> Vec<(String, bool)> {
        let tokens = lex_file(text, 0).unwrap();
        let next = tokens.iter().skip(1).map(|t| t.tok == Tok::LParen).chain([false]);
        tokens
            .iter()
            .zip(next)
            .filter_map(|(t, open)| if let Tok::Ident(n) = &t.tok { Some((n.clone(), open)) } else { None })
            .collect()
    }

    /// L1 of §1.1: a module declares names in its own namespace only, no channel but those promised,
    /// and includes no other module. What it promises is there.
    #[test]
    fn a_module_keeps_to_its_namespace() {
        assert_eq!(MODULES.len(), PUBLIC.len());
        for ((module, src), public) in MODULES.iter().zip(PUBLIC) {
            assert_eq!(*module, public.module);
            let prog = read(src, Syntax::Kl1, 0).unwrap();
            assert!(prog.includes.is_empty(), "{module} includes a module");
            assert!(!prog.items.iter().any(|i| matches!(i, SItem::Main { .. })), "{module}");
            let declared: Vec<String> = declared(&prog.items)
                .into_iter()
                .map(|(n, _)| n.strip_prefix("constructor ").unwrap_or(&n).to_string())
                .collect();
            let plain: Vec<&str> =
                declared.iter().map(String::as_str).filter(|n| namespace(n) != Some(module)).collect();
            assert_eq!(plain, public.channels, "{module}: names outside its namespace");
            for name in public.names {
                assert!(declared.contains(&format!("{module}::{name}")), "{module}::{name} is promised only");
            }
        }
    }

    /// What a program can take apart, as it was published: a case is never changed, removed or moved, and
    /// only an open type gets more, at its end.
    #[test]
    fn published_types_keep_their_cases() {
        let published = [
            (
                "host",
                "reply",
                "host::time(int) | host::fired(int) | host::number(int) | host::strings(list(string)) | host::text(string) | host::unset | host::done | host::failed(string) | host::cancelled | host::late | host::ended",
            ),
            ("host", "link", "host::link(snd(host::order), string) | host::no_link(host::reply)"),
        ];
        for (module, ty, cases) in published {
            let src = module_source(module).unwrap().split_whitespace().collect::<Vec<_>>().join(" ");
            let start = format!(":- data {module}::{ty} = {cases}");
            let rest = src.split(&start).nth(1).unwrap_or_else(|| panic!("`{ty}` no longer begins: {start}"));
            let public = PUBLIC.iter().find(|p| p.module == module).unwrap();
            let more = rest.starts_with(" | ") && public.open.contains(&ty);
            assert!(rest.starts_with('.') || more, "`{ty}` is closed and has another case: {rest:.60}");
        }
        for p in PUBLIC {
            assert!(p.open.iter().all(|t| published.iter().any(|(m, ty, _)| *m == p.module && ty == t)));
        }
    }

    /// L3 of §1.1: the signature of a public predicate or procedure, and a public type with public
    /// constructors, mention public types only.
    #[test]
    fn public_signatures_name_public_types() {
        for ((module, src), public) in MODULES.iter().zip(PUBLIC) {
            let is_public =
                |n: &str| namespace(n) != Some(module) || public.names.contains(&&n[module.len() + 2..]);
            // A case that a public type keeps to the module is no public name.
            let prog = read(src, Syntax::Kl1, 0).unwrap();
            let kept = |n: &str| declared(&prog.items).iter().any(|(d, _)| *d == format!("constructor {n}"));
            let mut checked = 0;
            for item in lf(src).split("\n:- ").skip(1) {
                let item = item.split(".\n").next().unwrap();
                let names = idents(item);
                let public_item = match names[0].0.as_str() {
                    "pred" | "proc" => is_public(&names[1].0),
                    // A type is public with its constructors if one of them is.
                    "data" => is_public(&names[1].0) && is_public(&names[2].0),
                    _ => false,
                };
                if public_item {
                    for (n, _) in &names[1..] {
                        let case = names[0].0 == "data" && kept(n);
                        assert!(is_public(n) || case, "{module}: `{n}` in a public declaration: {item}");
                    }
                    checked += 1;
                }
            }
            assert!(checked >= 8, "{module}: only {checked} declarations read");
        }
    }

    /// `docs/language/syntax.md` gives a measure that falls for every public predicate, since it promises that
    /// each search ends.
    #[test]
    fn every_public_predicate_has_a_measure() {
        let doc = reference();
        let table = doc.split("**Every search ends**").nth(1).unwrap().split("\n**").next().unwrap();
        for ((module, src), public) in MODULES.iter().zip(PUBLIC) {
            for item in read(src, Syntax::Kl1, 0).unwrap().items {
                let SItem::Pred { name, .. } = item else { continue };
                let short = &name[module.len() + 2..];
                if public.names.contains(&short) {
                    assert!(table.contains(&format!("`{short}`")), "no measure for `{name}`");
                }
            }
        }
    }

    /// The part of `docs/language/syntax.md` about a module lists its public predicates and procedures, and no
    /// other name that the module declares.
    #[test]
    fn the_reference_lists_the_public_names() {
        let doc = reference();
        let library = doc.split("\n## The standard library\n").nth(1).unwrap().split("\n## ").next().unwrap();
        for ((module, src), public) in MODULES.iter().zip(PUBLIC) {
            let part = library.split(&format!("\n**{module}**")).nth(1).unwrap_or_else(|| panic!("{module}"));
            let part = part.split("\n**").next().unwrap();
            // The names in the first column of the table: each begins a piece of code there.
            let mut listed: Vec<String> = Vec::new();
            for row in part.lines().filter(|l| l.starts_with("| `")) {
                let cell = row.split(" | ").next().unwrap();
                for code in cell.split('`').skip(1).step_by(2) {
                    listed.push(code.split('(').next().unwrap().to_string());
                }
            }
            let prog = read(src, Syntax::Kl1, 0).unwrap();
            let mut callable: Vec<String> = prog
                .items
                .iter()
                .filter_map(|i| match i {
                    SItem::Pred { name, .. } | SItem::Proc { name, .. } => {
                        Some(name[module.len() + 2..].to_string())
                    }
                    _ => None,
                })
                .filter(|n| public.names.contains(&n.as_str()))
                .collect();
            listed.sort();
            callable.sort();
            assert_eq!(listed, callable, "{module}: the table of docs/language/syntax.md and `PUBLIC`");
        }
    }
}
