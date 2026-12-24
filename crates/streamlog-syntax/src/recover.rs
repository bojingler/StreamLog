//! Every error of a program's text and names, not only the first (docs/syntax.md, *Diagnostics*).
//!
//! The loader (`crate::files`) stops at the first error. A program that it accepts never comes here.
//! When it has refused one, this module reads the program again and goes on after each error:
//!
//! 1. Each file is read item by item. After an error the reading goes on where the next item begins:
//!    after the full stop in the KL1-flavoured syntax, at the next line that begins one in the formal
//!    syntax.
//! 2. The items that could be read go through the loader's own steps, in rounds. An item with an error
//!    is left out of the next round.
//!
//! **No message is the mere consequence of another.** With an item that has an error, everything is left
//! out that needs it: the items that mention a name it declares, and the other clauses of a procedure
//! one of whose clauses has the error. An included file that cannot be read may declare any name, so
//! then nothing is said about names. What is left out may have errors of its own, which show once the
//! first are repaired; a message that is given is always true of the program as it stands.

use crate::ast::{SInclude, SItem, SProc, SProgram};
use crate::files::{File, declared, is_declaration, load_table, module_rules, named, put_together, resolve};
use crate::lexer::{Diag, Pos, Tok, Token, lex_all};
use crate::lower::{is_known, lower_with_warnings};
use crate::parser::Parser;
use crate::{Syntax, kl1};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// More rounds than any program needs that somebody wrote: each finds an error that the ones before
/// did not.
const ROUNDS: usize = 60;

/// A file read as far as it can be read.
struct Read {
    prog: SProgram,
    tokens: Vec<Token>,
    diags: Vec<Diag>,
    /// The tokens of each piece that could not be read, from and up to.
    unread: Vec<(usize, usize)>,
}

enum One {
    Include((SInclude, Pos)),
    Items(Vec<SItem>),
}

fn one(p: &mut Parser, syntax: Syntax) -> Result<One, Diag> {
    let include = match syntax {
        Syntax::Formal => p.include()?,
        Syntax::Kl1 => kl1::include(p)?,
    };
    if let Some(line) = include {
        return Ok(One::Include(line));
    }
    Ok(One::Items(match syntax {
        Syntax::Formal => p.item()?,
        Syntax::Kl1 => kl1::item(p)?,
    }))
}

/// Where the reading goes on after an error at token `at` in the item that begins at `from`, and
/// whether an item surely begins there. In the KL1-flavoured syntax a line that begins at the margin
/// may be a new item after a missing full stop, or go on with the one before.
fn next_item(p: &Parser, tokens: &[Token], from: usize, at: usize, syntax: Syntax) -> (usize, bool) {
    for j in from + 1..tokens.len() - 1 {
        let margin = j >= at && tokens[j].pos.col == 1;
        match syntax {
            Syntax::Kl1 if j > at && tokens[j - 1].tok == Tok::Dot => return (j, true),
            Syntax::Kl1 if margin => return (j, false),
            Syntax::Formal if margin && p.seems_item_at(j) => return (j, true),
            _ => {}
        }
    }
    (tokens.len() - 1, true)
}

fn read(src: &str, syntax: Syntax, file: u32) -> Read {
    let (tokens, mut diags) = lex_all(src, file);
    let mut p = Parser::new(tokens.clone());
    let mut prog = SProgram { kl1: syntax == Syntax::Kl1, ..SProgram::default() };
    let mut unread = Vec::new();
    // Whether the text here may still belong to an item with an error.
    let mut unsure = false;
    // Where the item read last begins.
    let mut last = None;
    while p.peek() != &Tok::Eof {
        let (mut from, start) = (p.at(), p.pos());
        match one(&mut p, syntax) {
            Ok(One::Include(line)) => {
                prog.includes.push(line);
                unsure = false;
            }
            Ok(One::Items(items)) => {
                let fact = matches!(&items[..], [SItem::Clause { body: SProc::Nil, guard: None, .. }]);
                if unsure && fact {
                    unread.push((from, p.at()));
                } else {
                    prog.extents.extend(items.iter().map(|_| (start, p.last_end())));
                    prog.items.extend(items);
                    last = Some((from, start));
                }
                unsure = false;
            }
            Err(d) => {
                let at = p.at();
                // What the lexer refused has its message already.
                if !unsure && !tokens[from..=at].iter().any(|t| t.tok == Tok::Bad) {
                    diags.push(d);
                }
                let (next, sure) = next_item(&p, &tokens, from, at, syntax);
                // An item of the formal syntax ends where it cannot go on, so what stands behind it on
                // its line may be the rest of it.
                if let Some((begin, place)) = last.take() {
                    if syntax == Syntax::Formal && start.col > 1 {
                        let keep = prog.extents.iter().take_while(|e| e.0 != place).count();
                        prog.extents.truncate(keep);
                        prog.items.truncate(keep);
                        from = begin;
                    }
                }
                unread.push((from, next));
                p.go_on_at(next);
                unsure = !sure;
            }
        }
    }
    Read { prog, tokens, diags, unread }
}

/// What cannot be relied on because an item has an error.
#[derive(Default)]
struct Lost {
    /// Names that an item with an error declares, or may declare.
    names: BTreeSet<String>,
    /// Those that it declares for sure. The others may be mentioned only, so they are not lost if
    /// another item declares them; but a type may have the name of a procedure or a constructor.
    sure: BTreeSet<String>,
    /// Procedures and predicates one of whose clauses could not be read or has an error.
    partial: BTreeSet<String>,
    /// The initial process has an error.
    main: bool,
    /// Any name may be declared in what could not be read.
    any: bool,
}

impl Lost {
    /// What the tokens of a piece that could not be read may declare.
    fn piece(&mut self, piece: &[Token]) {
        let ident = |k: usize| match piece.get(k).map(|t| &t.tok) {
            // What the lexer left of a line may begin with a digit.
            Some(Tok::Ident(w)) if !w.starts_with(|c: char| c.is_ascii_digit()) => Some(w.as_str()),
            _ => None,
        };
        for k in 0..piece.len() {
            let Some(word) = ident(k) else { continue };
            // The words are reserved, so each of them may begin a declaration, wherever it stands.
            match word {
                "pred" | "proc" | "table" => match (k + 1..piece.len()).find_map(ident) {
                    Some(name) => drop(self.sure.insert(name.to_string())),
                    None => self.any = true,
                },
                "data" | "ext" | "Ext" => {
                    let mut first = true;
                    for i in k + 1..piece.len() {
                        let Some(w) = ident(i).filter(|w| !is_known(w)) else { continue };
                        // Behind something that is no token the words alone are left of the line.
                        let bare = |t: &Token| t.tok == Tok::Bad && t.pos.line == piece[i].pos.line;
                        let sure = std::mem::take(&mut first)
                            || matches!(piece[i - 1].tok, Tok::Eq | Tok::Bar)
                            || piece.get(i + 1).is_some_and(|t| t.tok == Tok::Colon)
                            || piece[..i].iter().any(bare);
                        let names = if sure { &mut self.sure } else { &mut self.names };
                        names.insert(w.to_string());
                    }
                }
                "include" => self.any = true,
                "main" | "P₀" | "P0" => self.main = true,
                _ if k == 0 || piece[k].pos.col == 1 => drop(self.partial.insert(word.to_string())),
                _ => {}
            }
        }
    }
}

/// The errors of a program that the loader refused with `first`. A program that is `asked` a query
/// needs no initial process, and nothing is said about the one it has.
pub(crate) fn every_error(
    src: &str,
    syntax: Syntax,
    path: Option<&Path>,
    asked: bool,
    read_file: &mut dyn FnMut(&Path) -> std::io::Result<String>,
    first: Vec<Diag>,
) -> Vec<Diag> {
    let mut diags = Vec::new();
    let mut lost = Lost { main: asked, ..Lost::default() };
    let (mut files, tokens) = read_all(src, syntax, path, read_file, &mut diags, &mut lost);
    let mut names: Vec<String> = files.iter().map(|f| f.name.clone()).collect();
    if !lost.any {
        // The rows of tables, each file once.
        let mut data = Vec::new();
        for i in 0..files.len() {
            for k in 0..files[i].prog.items.len() {
                if let Err(d) = load_table(&mut files, i, k, &mut data) {
                    diags.push(d);
                    without_rows(&mut files[i].prog.items[k]);
                }
            }
        }
        names.extend(data);
        rounds(files, &tokens, &names, lost, &mut diags);
    }
    if diags.is_empty() {
        diags = first;
    }
    let mut diags: Vec<Diag> = diags.into_iter().map(|d| named(d, &names)).collect();
    // In the order of the text, what has no place last.
    diags.sort_by_key(|d| d.pos.map_or((u32::MAX, 0, 0), |p| (p.file, p.line, p.col)));
    let mut said = BTreeSet::new();
    diags.retain(|d| {
        let place = d.pos.map(|p| (p.file, p.line, p.col));
        said.insert((place, d.file.clone(), d.msg.clone()))
    });
    diags
}

/// Reads the root and every file that it includes, each once, in the loader's order.
fn read_all(
    src: &str,
    syntax: Syntax,
    path: Option<&Path>,
    read_file: &mut dyn FnMut(&Path) -> std::io::Result<String>,
    diags: &mut Vec<Diag>,
    lost: &mut Lost,
) -> (Vec<File>, Vec<Vec<Token>>) {
    let mut files: Vec<File> = Vec::new();
    let mut tokens = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    if let Some(root) = path.and_then(|p| std::fs::canonicalize(p).ok()) {
        seen.insert(root.display().to_string());
    }
    let mut pieces = Vec::new();
    let mut add = |file: File, src: &str, syntax: Syntax, files: &mut Vec<File>, diags: &mut Vec<Diag>| {
        let read = read(src, syntax, files.len() as u32);
        let name = &file.name;
        diags.extend(
            read.diags.into_iter().map(|d| Diag { file: (!files.is_empty()).then(|| name.clone()), ..d }),
        );
        pieces.extend(read.unread.iter().map(|(from, to)| read.tokens[*from..*to].to_vec()));
        tokens.push(read.tokens);
        files.push(File { prog: read.prog, ..file });
    };
    let dir = path.map(|p| p.parent().map(Path::to_path_buf).unwrap_or_default());
    let root = File {
        name: String::new(),
        module: false,
        dir,
        prog: SProgram::default(),
        src: Some(src.to_string()),
    };
    add(root, src, syntax, &mut files, diags);
    // The include lines still to be followed: those of the file read last come first.
    let mut lines: Vec<(usize, (SInclude, Pos))> =
        files[0].prog.includes.iter().rev().map(|l| (0, l.clone())).collect();
    while let Some((i, (target, pos))) = lines.pop() {
        match resolve(&target, pos, files[i].dir.as_deref(), read_file) {
            Err(d) => {
                diags.push(d);
                lost.any = true;
            }
            Ok(found) if !seen.insert(found.key.clone()) => {}
            Ok(found) => {
                let index = files.len();
                let module = matches!(target, SInclude::Module(_));
                let file = File {
                    name: found.name,
                    module,
                    dir: found.dir,
                    prog: SProgram::default(),
                    src: (!module).then(|| found.src.clone()),
                };
                add(file, &found.src, found.syntax, &mut files, diags);
                lines.extend(files[index].prog.includes.iter().rev().map(|l| (index, l.clone())));
            }
        }
    }
    pieces.iter().for_each(|piece| lost.piece(piece));
    // What an item that could be read declares is declared.
    for f in &files {
        for (name, _) in declared(&f.prog.items) {
            lost.names.remove(name.strip_prefix("constructor ").unwrap_or(&name));
        }
    }
    lost.names.append(&mut lost.sure);
    (files, tokens)
}

fn without_rows(item: &mut SItem) {
    if let SItem::Table { source, file_rows, .. } = item {
        *source = None;
        *file_rows = Default::default();
    }
}

/// The items still in the program, with what each of them mentions.
struct Items {
    files: Vec<File>,
    mentions: Vec<Vec<BTreeSet<String>>>,
    /// Whether a clause of this head is one of a procedure.
    procs: BTreeSet<String>,
}

impl Items {
    fn of(files: Vec<File>, tokens: &[Vec<Token>]) -> Items {
        let mut mentions = Vec::with_capacity(files.len());
        for (f, tokens) in files.iter().zip(tokens) {
            let place = |p: Pos| (p.line, p.col);
            mentions.push(if f.module {
                vec![BTreeSet::new(); f.prog.items.len()]
            } else {
                let words = |(from, to): &(Pos, Pos)| {
                    let first = tokens.partition_point(|t| place(t.pos) < place(*from));
                    let inside = tokens[first..].iter().take_while(|t| place(t.pos) < place(*to));
                    inside
                        .filter_map(|t| if let Tok::Ident(w) = &t.tok { Some(w.clone()) } else { None })
                        .collect()
                };
                f.prog.extents.iter().map(words).collect()
            });
        }
        let items = files.iter().flat_map(|f| &f.prog.items);
        let procs =
            items.filter_map(|i| if let SItem::Proc { name, .. } = i { Some(name.clone()) } else { None });
        Items { procs: procs.collect(), files, mentions }
    }

    /// Whether an item that is still in the program holds the place.
    fn hold(&self, at: Pos) -> bool {
        self.files.get(at.file as usize).is_some_and(|f| f.prog.extents.iter().any(|e| holds(e, at)))
    }

    /// Leaves out the items that `out` says, with everything that then needs what is lost; whether any
    /// was left out.
    fn leave_out(&mut self, lost: &mut Lost, out: impl Fn(&SItem, &(Pos, Pos)) -> bool) -> bool {
        let mut left = false;
        let mut first = true;
        loop {
            let mut more = false;
            for (n, f) in self.files.iter_mut().enumerate().filter(|(_, f)| !f.module) {
                let mut k = 0;
                while k < f.prog.items.len() {
                    let item = &f.prog.items[k];
                    let head = if let SItem::Clause { head, .. } = item { Some(head) } else { None };
                    let gone = first && out(item, &f.prog.extents[k])
                        || self.mentions[n][k].iter().any(|w| lost.names.contains(w))
                        || head.is_some_and(|h| lost.partial.contains(h) && self.procs.contains(h));
                    if !gone {
                        k += 1;
                        continue;
                    }
                    match item {
                        SItem::Main { .. } => lost.main = true,
                        SItem::Clause { head, .. } => drop(lost.partial.insert(head.clone())),
                        _ => {
                            let names = declared(std::slice::from_ref(item)).into_iter();
                            let bare = |n: String| n.strip_prefix("constructor ").unwrap_or(&n).to_string();
                            lost.names.extend(names.map(|(n, _)| bare(n)));
                        }
                    }
                    f.prog.items.remove(k);
                    f.prog.extents.remove(k);
                    self.mentions[n].remove(k);
                    more = true;
                }
            }
            first = false;
            left |= more;
            if !more {
                return left;
            }
        }
    }
}

fn holds((from, to): &(Pos, Pos), at: Pos) -> bool {
    from.file == at.file
        && (from.line, from.col) <= (at.line, at.col)
        && (at.line, at.col) <= (to.line, to.col)
}

/// Takes the items through the loader's steps, again and again without those that have an error.
fn rounds(files: Vec<File>, tokens: &[Vec<Token>], names: &[String], mut lost: Lost, diags: &mut Vec<Diag>) {
    let known = files.len() as u32;
    let mut items = Items::of(files, tokens);
    // The names of a library module that a program must not use are looked for in the whole text, once.
    let mut home: BTreeMap<String, (usize, Pos)> = BTreeMap::new();
    let mut again = Vec::new();
    for (i, f) in items.files.iter().enumerate() {
        for (name, pos) in declared(&f.prog.items) {
            let first = *home.entry(name).or_insert((i, pos));
            if first.0 != i {
                again.extend([first.1, pos]);
            }
        }
    }
    let mut found = module_rules(&items.files, &home, &[]);
    // Of a name that two files declare, that is what the loader says.
    found.retain(|d| !d.pos.is_some_and(|p| again.contains(&p)));
    // A clause of no declared name may be the one that another procedure's clauses lack.
    let heads = items.files.iter().flat_map(|f| &f.prog.items).filter_map(|i| match i {
        SItem::Clause { head, .. } => Some(head),
        _ => None,
    });
    let stray = heads.chain(&lost.partial).any(|head| !home.contains_key(head) && !lost.names.contains(head));
    items.files.iter_mut().for_each(|f| f.src = None);
    for _ in 0..ROUNDS {
        // The items that the errors stand in go, and what needs them: the declarations first, since
        // an error elsewhere may come of them.
        let nothing = found.is_empty();
        let unplaced = found.iter().any(|d| d.pos.is_none());
        let in_data = found.iter().any(|d| d.pos.is_some_and(|p| p.file >= known));
        let (inside, outside): (Vec<Diag>, Vec<Diag>) =
            std::mem::take(&mut found).into_iter().partition(|d| d.pos.is_some_and(|p| items.hold(p)));
        let at = |e: &(Pos, Pos)| inside.iter().any(|d| d.pos.is_some_and(|p| holds(e, p)));
        let declares = |i: &SItem, e: &(Pos, Pos)| is_declaration(i) && at(e);
        let wrong: Vec<(Pos, Pos)> = items
            .files
            .iter()
            .flat_map(|f| f.prog.items.iter().zip(&f.prog.extents))
            .filter_map(|(i, e)| declares(i, e).then_some(*e))
            .collect();
        let mut goes_on = items.leave_out(&mut lost, declares) || nothing;
        let told = |d: &Diag| {
            d.pos.is_some_and(|p| items.hold(p) || wrong.iter().any(|e| holds(e, p)))
                && !(stray && OF_THE_SET.iter().any(|m| d.msg.contains(m)))
        };
        diags.extend(outside.into_iter().chain(inside.iter().filter(|d| told(d)).cloned()));
        goes_on |= items.leave_out(&mut lost, |_, e| at(e));
        if unplaced && !lost.main {
            // The program has no initial process: it gets one, and the rest is looked at.
            lost.main = true;
            goes_on = true;
        }
        if in_data {
            goes_on |= items.files.iter().flat_map(|f| &f.prog.items).any(has_rows);
            items.files.iter_mut().flat_map(|f| &mut f.prog.items).for_each(without_rows);
        }
        if !goes_on {
            return;
        }
        let mut files = items.files.clone();
        if lost.main {
            let root = &mut files[0].prog;
            root.items.retain(|i| !matches!(i, SItem::Main { .. }));
            root.items.push(SItem::Main { body: SProc::Nil, pos: Pos { line: 1, col: 1, file: 0 } });
        }
        match put_together(files, names).and_then(|prog| lower_with_warnings(&prog).map(drop)) {
            Ok(()) => return,
            Err(ds) => found = ds,
        }
    }
}

/// What the messages say that find a clause missing among the clauses of a procedure.
const OF_THE_SET: [&str; 2] = ["do not cover every value", "do not stand together"];

fn has_rows(item: &SItem) -> bool {
    matches!(item, SItem::Table { source: Some(_), .. })
}
