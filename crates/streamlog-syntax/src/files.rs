//! Programs from several files (docs/syntax.md, *Included files*). A program is the items of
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
//! meaning and the order of files has none; the initial process stands in the root file.

use crate::Syntax;
use crate::ast::{SInclude, SItem, SParam, SProgram};
use crate::data::{Column, Encoding, Format, decode};
use crate::kl1::read_kl1;
use crate::lexer::{Diag, Pos};
use crate::parser::{finish, read_formal};
use crate::query::ask;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use streamlog_core::Spot;

/// The modules of the standard library, written in StreamLog (`lib/` in the repository):
/// their names, the namespace of everything they declare, and their sources.
pub const MODULES: &[(&str, &str)] = &[
    ("listkit", include_str!("../../../lib/listkit.kl1")),
    ("mapkit", include_str!("../../../lib/mapkit.kl1")),
    ("numkit", include_str!("../../../lib/numkit.kl1")),
    ("host", include_str!("../../../lib/host.kl1")),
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

struct File {
    /// The name diagnostics give it: the path as the include line leads to it, or
    /// `<listkit>` for a module of the library.
    name: String,
    /// Whether it is a module of the standard library.
    module: bool,
    /// The directory its own include lines are relative to; none for a text given without
    /// one, and for the library.
    dir: Option<PathBuf>,
    prog: SProgram,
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
/// result is then the variables whose values an answer gives.
pub(crate) fn assemble(
    src: &str,
    syntax: Syntax,
    path: Option<&Path>,
    query: Option<&str>,
    read_file: &mut dyn FnMut(&Path) -> std::io::Result<String>,
) -> Result<(SProgram, Vec<String>, Vec<String>), Vec<Diag>> {
    let root = read(src, syntax, 0).map_err(|d| vec![d])?;
    let comments = place_comments(src, &root);
    let dir = path.map(|p| p.parent().map(Path::to_path_buf).unwrap_or_default());
    let mut files = vec![File { name: String::new(), module: false, dir, prog: root }];
    let mut seen = BTreeMap::new();
    // An include line that leads back to the root reads nothing.
    if let Some(canonical) = path.and_then(|p| std::fs::canonicalize(p).ok()) {
        seen.insert(canonical.display().to_string(), 0);
    }
    let visited = visit(0, &mut files, &mut seen, read_file);
    let names: Vec<String> = files.iter().map(|f| f.name.clone()).collect();
    visited.map_err(|d| vec![named(d, &names)])?;
    let mut vars = Vec::new();
    if let Some(text) = query {
        let context: Vec<SItem> =
            files.iter().flat_map(|f| f.prog.items.iter().filter_map(declaration)).collect();
        let index = u32::try_from(files.len())
            .map_err(|_| vec![Diag::new("a program is read from at most 2³² files")])?;
        let asked = ask(text, syntax, index, &context).map_err(|mut d| {
            d.file = Some(QUERY_FILE.to_string());
            vec![d]
        })?;
        // The query's initial process stands in the root, where the rules want it.
        files[0].prog.items.retain(|item| !matches!(item, SItem::Main { .. }));
        files[0].prog.items.push(asked.main);
        let prog = SProgram { items: asked.items, kl1: syntax == Syntax::Kl1, ..SProgram::default() };
        files.push(File { name: QUERY_FILE.to_string(), module: false, dir: None, prog });
        vars = asked.vars;
    }
    let mut names: Vec<String> = files.iter().map(|f| f.name.clone()).collect();
    // The files tables are read from come after the program's own, in the list of names.
    let data = load_tables(&mut files).map_err(|d| vec![named(d, &names)])?;
    names.extend(data);
    let spots = spots(&files);
    if files.len() == 1 {
        let mut prog = files.pop().expect("the root").prog;
        finish(&mut prog, &[]).map_err(|d| vec![d])?;
        prog.spots = spots;
        prog.names = names.clone();
        prog.comments = comments;
        return Ok((prog, names, vars));
    }
    let rules = rules(&files);
    if !rules.is_empty() {
        return Err(rules.into_iter().map(|d| named(d, &names)).collect());
    }
    let mut merged =
        SProgram { kl1: files[0].prog.kl1, spots, names: names.clone(), comments, ..SProgram::default() };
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
        let mut prog = SProgram { items: f.prog.items.clone(), kl1: f.prog.kl1, ..SProgram::default() };
        finish(&mut prog, &context).map_err(|d| vec![named(d, &names)])?;
        finished.push(prog);
    }
    for prog in finished {
        merged.items.extend(prog.items);
        merged.warnings.extend(prog.warnings.into_iter().map(|d| named(d, &names)));
        merged.written.extend(prog.written);
    }
    Ok((merged, names, vars))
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

/// Reads the files that file `i` includes, depth first, each once.
fn visit(
    i: usize,
    files: &mut Vec<File>,
    seen: &mut BTreeMap<String, usize>,
    read_file: &mut dyn FnMut(&Path) -> std::io::Result<String>,
) -> Result<(), Diag> {
    let includes = files[i].prog.includes.clone();
    for (target, pos) in includes {
        let module = matches!(target, SInclude::Module(_));
        let (key, name, src, syntax, dir) = match &target {
            SInclude::Module(module) => {
                let Some(src) = module_source(module) else {
                    let known: Vec<&str> = MODULES.iter().map(|(m, _)| *m).collect();
                    return Err(Diag::at(
                        pos,
                        format!(
                            "the standard library has no module `{module}`; its modules are {} (docs/syntax.md, *The standard library*)",
                            known.join(", ")
                        ),
                    ));
                };
                (format!("module {module}"), format!("<{module}>"), src.to_string(), Syntax::Kl1, None)
            }
            SInclude::File(path) => {
                let Some(dir) = files[i].dir.clone() else {
                    return Err(Diag::at(
                        pos,
                        format!(
                            "`{path}` would be read relative to the file that includes it, and this text was given without a directory: read the program from its file (`streamlog_syntax::load_file`)"
                        ),
                    ));
                };
                let full = dir.join(path);
                let canonical = std::fs::canonicalize(&full).map_err(|e| {
                    Diag::at(pos, format!("cannot read the included file `{}`: {e}", full.display()))
                })?;
                let src = read_file(&full).map_err(|e| {
                    Diag::at(pos, format!("cannot read the included file `{}`: {e}", full.display()))
                })?;
                let parent = full.parent().map(Path::to_path_buf);
                let name = full.display().to_string();
                (canonical.display().to_string(), name, src, Syntax::of_path(path), parent)
            }
        };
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
        files.push(File { name, module, dir, prog });
        visit(index, files, seen, read_file)?;
    }
    Ok(())
}

/// The declaration an item is, for the other files to see: a table without the rows read
/// from its file, which no other file needs and which may be millions.
fn declaration(item: &SItem) -> Option<SItem> {
    if !is_declaration(item) {
        return None;
    }
    let mut item = item.clone();
    if let SItem::Table { file_rows, .. } = &mut item {
        file_rows.clear();
    }
    Some(item)
}

/// Reads the rows of every table declared `from "file"` (docs/syntax.md, *Tables read from
/// files*), relative to the directory of the declaring file, when the program is loaded.
/// Each data file gets an index after the program's files, so that a message about one of
/// its cells names it; the names of the data files, in that order.
fn load_tables(files: &mut [File]) -> Result<Vec<String>, Diag> {
    let mut data = Vec::new();
    for i in 0..files.len() {
        for k in 0..files[i].prog.items.len() {
            let SItem::Table { name, params, source: Some(source), .. } = &files[i].prog.items[k] else {
                continue;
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
                        format!(
                            "`{e}` is no encoding of a table file; the encodings are {}",
                            Encoding::NAMES
                        ),
                    )
                })?),
                None => None,
            };
            let full = dir.join(&source.path);
            let bytes = std::fs::read(&full).map_err(|e| {
                Diag::at(source.pos, format!("cannot read the table file `{}`: {e}", full.display()))
            })?;
            let Ok(file) = u32::try_from(files.len() + data.len()) else {
                return Err(Diag::at(source.pos, "a program is read from at most 2³² files"));
            };
            let file_name = full.display().to_string();
            let in_file = |d: Diag| Diag { file: Some(file_name.clone()), ..d };
            let (text, _) = decode(&bytes, declared)
                .map_err(|e| in_file(Diag::at(e.pos(file), format!("{} (byte {})", e.msg, e.offset))))?;
            let rows = format.rows(&text, &columns, file).map_err(in_file)?;
            data.push(file_name);
            if let SItem::Table { file_rows, .. } = &mut files[i].prog.items[k] {
                *file_rows = rows;
            }
        }
    }
    Ok(data)
}

fn is_declaration(item: &SItem) -> bool {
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
fn declared(items: &[SItem]) -> Vec<(String, Pos)> {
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
                            "`{shown}` is declared in two files: in {} at {other}, and here; a name is declared once, in one file (docs/syntax.md, *Included files*)",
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
                                "a clause of `{head}` stands apart from its declaration, which is in {}: the clauses of a predicate or procedure stand in the file that declares it, since their order is their meaning and the order of files has none (docs/syntax.md, *Included files*)",
                                spelled(files, *j)
                            ),
                        ));
                    }
                }
                SItem::Main { pos, .. } if i > 0 => diags.push(Diag::at(
                    *pos,
                    "the initial process stands in the root file, and this file is included (docs/syntax.md, *Included files*)",
                )),
                _ => {}
            }
        }
    }
    diags
}

/// A file as a message names it.
fn spelled(files: &[File], i: usize) -> String {
    if i == 0 { "the root file".to_string() } else { format!("`{}`", files[i].name) }
}
