//! `define` and `remove`: a definition is written into its file only when the whole program
//! checks with it (docs/syntax.md, *The workspace server*).
//!
//! The change is made on a copy of the file's text: the items of a name (its declaration
//! and clauses) are replaced where they stand, a new name goes before the initial process
//! or at the end, and the program is loaded from its root with the copy in place of the
//! file. Only if it loads, checks and elaborates is the file written, to a temporary file
//! renamed over it, and only if no file that the check read has changed meanwhile.

use super::workspace::Workspace;
use crate::loading::{self, Failure, Message};
use std::path::{Path, PathBuf};
use streamlog_syntax::{ItemKind, ItemSpan, Pos, Syntax, excerpt, item_spans};

/// What a change did to one name.
#[derive(Clone, Debug)]
pub struct Change {
    pub name: String,
    /// `replaced`, `added`, `kept` or `removed`; `none` if the name has no declaration in the
    /// file (clauses of a name declared elsewhere, or the initial process).
    pub declaration: &'static str,
    pub clauses_removed: usize,
    pub clauses_added: usize,
    /// The lines where the name's items now stand, if any do.
    pub lines: Option<(u32, u32)>,
}

pub enum Outcome {
    /// The file was written; the warnings of the program with the change, those about the
    /// new definitions given at their line in the text.
    Written { file: String, changes: Vec<Change>, warnings: Vec<Message> },
    /// Refused before anything was checked, or because a file changed on disk.
    Refused(String),
    /// The program does not check with the change; nothing was written.
    Rejected(Vec<Message>),
}

/// The byte offset of a position (line and column counted from 1 in characters).
fn offset(text: &str, pos: Pos) -> usize {
    let mut line = 1;
    let mut at = 0;
    for (i, c) in text.char_indices() {
        if line == pos.line {
            at = i;
            break;
        }
        if c == '\n' {
            line += 1;
            at = i + 1;
        }
    }
    if line < pos.line {
        return text.len();
    }
    text[at..].char_indices().nth(pos.col.saturating_sub(1) as usize).map_or(text.len(), |(i, _)| at + i)
}

/// The line (from 1) of a byte offset.
fn line_of(text: &str, at: usize) -> u32 {
    text[..at.min(text.len())].matches('\n').count() as u32 + 1
}

/// The span of an item, as byte offsets.
fn bytes(text: &str, item: &ItemSpan) -> (usize, usize) {
    (offset(text, item.start), offset(text, item.end))
}

/// The file to change, inside the directory, and its text and syntax.
fn target(
    ws: &Workspace,
    program: &str,
    file: Option<&str>,
) -> Result<(String, PathBuf, String, Syntax), String> {
    let name = ws.program_path(file.unwrap_or(program))?;
    let canonical = ws.inside(Path::new(&name)).map_err(|e| e.to_string())?;
    let text = streamlog_syntax::read_source(&canonical).map_err(|e| format!("{name}: {e}"))?;
    Ok((name.clone(), canonical, text, Syntax::of_path(&name)))
}

/// One replacement in the text: the byte range, and what stands there afterwards.
struct Edit {
    from: usize,
    to: usize,
    with: String,
    /// The line of `text` (the new definitions) where the inserted part begins, to place
    /// messages about it.
    text_line: Option<u32>,
}

pub fn define(ws: &Workspace, program: &str, file: Option<&str>, text: &str) -> Outcome {
    define_between(ws, program, file, text, &mut || {})
}

/// As [`define`], with `between` called after the check and before the files are compared
/// with what it read: the tests change a file there.
fn define_between(
    ws: &Workspace,
    program: &str,
    file: Option<&str>,
    text: &str,
    between: &mut dyn FnMut(),
) -> Outcome {
    let (name, canonical, original, syntax) = match target(ws, program, file) {
        Ok(t) => t,
        Err(why) => return Outcome::Refused(why),
    };
    let present = match item_spans(&original, syntax) {
        Ok(items) => items,
        Err(d) => {
            return Outcome::Refused(format!("{name} does not parse, so its items cannot be found: {d}"));
        }
    };
    let given = match item_spans(text, syntax) {
        Ok(items) if !items.is_empty() => items,
        Ok(_) => return Outcome::Refused("the text holds no declaration, clause or initial process".into()),
        Err(d) => {
            let source = d.pos.and_then(|p| excerpt(text, p.line, p.col));
            return Outcome::Rejected(vec![Message {
                file: "<text>".into(),
                line: d.pos.map(|p| p.line),
                col: d.pos.map(|p| p.col),
                text: d.msg,
                source,
            }]);
        }
    };
    // The names of the text, in the order they first occur, each with its items.
    let mut names: Vec<String> = Vec::new();
    for item in &given {
        if !names.contains(&item.name) {
            names.push(item.name.clone());
        }
    }
    let main_at = present.iter().find(|i| i.kind == ItemKind::Main).map(|i| bytes(&original, i).0);
    let mut edits: Vec<Edit> = Vec::new();
    let mut changes = Vec::new();
    for n in &names {
        let new: Vec<&ItemSpan> = given.iter().filter(|i| &i.name == n).collect();
        let old: Vec<(usize, &ItemSpan)> = present.iter().enumerate().filter(|(_, i)| &i.name == n).collect();
        // The items of a name stand together, or no single place can be replaced.
        if old.windows(2).any(|w| w[1].0 != w[0].0 + 1) {
            return Outcome::Refused(format!(
                "the items of `{n}` in {name} are interleaved with those of other names; edit the file directly"
            ));
        }
        let new_decl = new.iter().any(|i| i.kind != ItemKind::Clause);
        let old_decl = old.iter().any(|(_, i)| i.kind != ItemKind::Clause);
        let old_clauses: Vec<&ItemSpan> =
            old.iter().map(|(_, i)| *i).filter(|i| i.kind == ItemKind::Clause).collect();
        let new_clauses = new.iter().filter(|i| i.kind == ItemKind::Clause).count();
        // What replaces: the new items, as written in the text, one per line.
        let pieces: Vec<&ItemSpan> = if new_decl || !old_decl {
            new.clone()
        } else {
            new.iter().copied().filter(|i| i.kind == ItemKind::Clause).collect()
        };
        let with = pieces
            .iter()
            .map(|i| {
                let (a, b) = bytes(text, i);
                text[a..b].to_string()
            })
            .collect::<Vec<_>>()
            .join("\n");
        let text_line = pieces.first().map(|i| i.start.line);
        let (from, to, declaration, removed) = if old.is_empty() {
            // A new name: before the initial process, or at the end.
            let at = main_at.unwrap_or(original.len());
            (at, at, if new_decl { "added" } else { "none" }, 0)
        } else if new_decl || !old_decl {
            let (from, _) = bytes(&original, old.first().expect("items").1);
            let (_, to) = bytes(&original, old.last().expect("items").1);
            (
                from,
                to,
                if n == "main" {
                    "none"
                } else if new_decl {
                    "replaced"
                } else {
                    "none"
                },
                old_clauses.len(),
            )
        } else if let (Some(first), Some(last)) = (old_clauses.first(), old_clauses.last()) {
            // Clauses only: the declaration stays.
            (bytes(&original, first).0, bytes(&original, last).1, "kept", old_clauses.len())
        } else {
            // Clauses for a declaration without any: after it.
            let decl = old.last().expect("items").1;
            let at = bytes(&original, decl).1;
            (at, at, "kept", 0)
        };
        let with = if from == to {
            // An insertion stands on lines of its own.
            let before = if from == 0 || original[..from].ends_with("\n\n") {
                ""
            } else if original[..from].ends_with('\n') {
                "\n"
            } else {
                "\n\n"
            };
            let after = if from == original.len() { "\n" } else { "\n\n" };
            format!("{before}{with}{after}")
        } else {
            with
        };
        edits.push(Edit { from, to, with, text_line });
        changes.push(Change {
            name: n.clone(),
            declaration,
            clauses_removed: removed,
            clauses_added: new_clauses,
            lines: None,
        });
    }
    apply(ws, program, &name, &canonical, &original, edits, changes, Some(text), between)
}

pub fn remove(ws: &Workspace, program: &str, file: Option<&str>, names: &[String]) -> Outcome {
    let (name, canonical, original, syntax) = match target(ws, program, file) {
        Ok(t) => t,
        Err(why) => return Outcome::Refused(why),
    };
    let present = match item_spans(&original, syntax) {
        Ok(items) => items,
        Err(d) => {
            return Outcome::Refused(format!("{name} does not parse, so its items cannot be found: {d}"));
        }
    };
    let mut edits = Vec::new();
    let mut changes = Vec::new();
    for n in names {
        let at: Vec<usize> = (0..present.len()).filter(|&i| &present[i].name == n).collect();
        let old: Vec<&ItemSpan> = at.iter().map(|&i| &present[i]).collect();
        if old.is_empty() {
            return Outcome::Refused(format!("{name} has no declaration or clause of `{n}`"));
        }
        // Items that stand together go as one block, with the comments between them.
        let mut blocks: Vec<(usize, usize)> = Vec::new();
        for (k, &i) in at.iter().enumerate() {
            let (from, to) = bytes(&original, &present[i]);
            match blocks.last_mut() {
                Some(last) if k > 0 && at[k - 1] + 1 == i => last.1 = to,
                _ => blocks.push((from, to)),
            }
        }
        for (from, mut to) in blocks {
            // The line the item stood on goes with it, if nothing else stands there, and so
            // does a blank line, if one stands on either side of it.
            let rest = &original[to..];
            let line_end = rest.find('\n').map_or(rest.len(), |i| i + 1);
            if rest[..line_end].trim().is_empty() {
                to += line_end;
                if original[..from].ends_with("\n\n") && original[to..].starts_with('\n') {
                    to += 1;
                }
            }
            edits.push(Edit { from, to, with: String::new(), text_line: None });
        }
        changes.push(Change {
            name: n.clone(),
            declaration: if old.iter().any(|i| i.kind != ItemKind::Clause && i.kind != ItemKind::Main) {
                "removed"
            } else {
                "none"
            },
            clauses_removed: old.iter().filter(|i| i.kind == ItemKind::Clause).count(),
            clauses_added: 0,
            lines: None,
        });
    }
    apply(ws, program, &name, &canonical, &original, edits, changes, None, &mut || {})
}

/// Applies the edits to a copy of the file, checks the whole program with it, and writes it
/// if it checks and nothing it read has changed.
#[allow(clippy::too_many_arguments)]
fn apply(
    ws: &Workspace,
    program: &str,
    name: &str,
    canonical: &Path,
    original: &str,
    edits: Vec<Edit>,
    mut changes: Vec<Change>,
    text: Option<&str>,
    between: &mut dyn FnMut(),
) -> Outcome {
    // From the end, so that the offsets of the earlier edits stay valid; edits at one place
    // keep their order.
    let mut order: Vec<usize> = (0..edits.len()).collect();
    order.sort_by(|&a, &b| edits[b].from.cmp(&edits[a].from).then(b.cmp(&a)));
    let mut changed = original.to_string();
    for &i in &order {
        let e = &edits[i];
        changed.replace_range(e.from..e.to, &e.with);
    }
    // Where each edit stands in the changed text: shifted by the edits before it.
    let mut placed: Vec<(usize, usize)> = Vec::new();
    for (i, e) in edits.iter().enumerate() {
        let shift: isize = edits
            .iter()
            .enumerate()
            .filter(|(j, o)| o.from < e.from || (o.from == e.from && *j < i))
            .map(|(_, o)| o.with.len() as isize - (o.to - o.from) as isize)
            .sum();
        let from = (e.from as isize + shift) as usize;
        placed.push((from, from + e.with.len()));
    }
    // The whole program from its root, with the changed text for the file.
    let program_name = match ws.program_path(program) {
        Ok(p) => p,
        Err(why) => return Outcome::Refused(why),
    };
    let mut read: Vec<(PathBuf, String)> = Vec::new();
    let loaded = {
        let mut reader = ws.reader(Some((canonical.to_path_buf(), changed.clone())), &mut read);
        loading::load(&program_name, None, &mut reader)
    };
    // A message inside the new definitions is given at its line in the text.
    let relocate = |mut m: Message| {
        if let (Some(text), Some(line), true) = (text, m.line, m.file == name) {
            for (e, &(from, to)) in edits.iter().zip(&placed) {
                let (a, b) = (line_of(&changed, from), line_of(&changed, to));
                if let (Some(t0), true) = (e.text_line, (a..=b).contains(&line)) {
                    let skip = e.with.len() - e.with.trim_start_matches('\n').len();
                    let first = line_of(&changed, from + skip);
                    let at = t0 + line.saturating_sub(first);
                    m.file = "<text>".into();
                    m.line = Some(at);
                    m.source = m.col.and_then(|c| excerpt(text, at, c));
                    break;
                }
            }
        }
        m
    };
    let warnings: Vec<Message> = match loaded {
        Err(Failure::Unreadable(why)) => return Outcome::Refused(why),
        Err(Failure::Rejected(messages, _)) => {
            return Outcome::Rejected(messages.into_iter().map(relocate).collect());
        }
        Ok(loaded) => loaded.warnings.into_iter().map(relocate).collect(),
    };
    between();
    // Every file the check read must still be as it was read, and the file itself as it
    // was before the change.
    for (path, seen) in &read {
        let now = streamlog_syntax::read_source(path).unwrap_or_default();
        let expected = if path == canonical { original } else { seen.as_str() };
        if now != expected {
            return Outcome::Refused(format!(
                "{} changed on disk while the change was checked; nothing was written",
                path.strip_prefix(&ws.root).unwrap_or(path).display()
            ));
        }
    }
    if !read.iter().any(|(p, _)| p == canonical) {
        return Outcome::Refused(format!("{name} is not a file of the program {program_name}"));
    }
    // To a temporary file beside it, then renamed over it.
    let tmp = canonical.with_file_name(format!(
        ".{}.{}.streamlog-tmp",
        canonical.file_name().map(|f| f.to_string_lossy().to_string()).unwrap_or_default(),
        std::process::id()
    ));
    // In the encoding the file was read in: a source that starts with a byte order mark keeps
    // it, one without stays UTF-8 (docs/syntax.md, *Lexical rules*). The file is as it was
    // read, checked just above.
    let bytes = match std::fs::read(canonical).ok().as_deref().and_then(streamlog_syntax::source_mark) {
        Some(encoding) => streamlog_syntax::data::encode(&changed, encoding, true),
        None => changed.clone().into_bytes(),
    };
    if let Err(e) = std::fs::write(&tmp, &bytes).and_then(|_| std::fs::rename(&tmp, canonical)) {
        let _ = std::fs::remove_file(&tmp);
        return Outcome::Refused(format!("{name} could not be written: {e}"));
    }
    for (change, &(from, to)) in changes.iter_mut().zip(&placed) {
        let trimmed = changed[from..to].trim();
        if !trimmed.is_empty() {
            let start = from + changed[from..to].find(trimmed).unwrap_or(0);
            change.lines = Some((line_of(&changed, start), line_of(&changed, start + trimmed.len())));
        }
    }
    Outcome::Written { file: name.to_string(), changes, warnings }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn workspace(files: &[(&str, &str)]) -> (Workspace, PathBuf) {
        let dir = std::env::temp_dir().join(format!(
            "streamlog-define-{}-{}",
            std::process::id(),
            files.len() + files[0].1.len()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        for (name, text) in files {
            std::fs::write(dir.join(name), text).unwrap();
        }
        let root = std::fs::canonicalize(&dir).unwrap();
        std::env::set_current_dir(&root).unwrap();
        (Workspace::new(root.clone(), None), root)
    }

    const ROOT: &str = ":- include(\"lib.kl1\").\n:- ext out : ch(int).\nmain :- once two(X), out ! X.\n";
    const LIB: &str = "% two\n:- pred two(-int).\ntwo(X) :- X = 2.\n";

    /// One test, since the tests of this module change the current directory.
    #[test]
    fn a_change_is_written_only_if_nothing_it_read_has_changed() {
        let (ws, root) = workspace(&[("root.kl1", ROOT), ("lib.kl1", LIB)]);
        // An included file that changes between the check and the write: nothing is written.
        let outcome = define_between(&ws, "root.kl1", Some("lib.kl1"), "two(X) :- X = 3.", &mut || {
            std::fs::write(root.join("root.kl1"), format!("{ROOT}% touched\n")).unwrap();
        });
        match outcome {
            Outcome::Refused(why) => assert!(why.contains("root.kl1 changed on disk"), "{why}"),
            _ => panic!("written although the root changed"),
        }
        assert_eq!(std::fs::read_to_string(root.join("lib.kl1")).unwrap(), LIB);
        // The file being changed itself, changed meanwhile: nothing is written either.
        let outcome = define_between(&ws, "root.kl1", Some("lib.kl1"), "two(X) :- X = 3.", &mut || {
            std::fs::write(root.join("lib.kl1"), format!("{LIB}% edited by hand\n")).unwrap();
        });
        assert!(matches!(outcome, Outcome::Refused(why) if why.contains("lib.kl1 changed on disk")));
        assert_eq!(
            std::fs::read_to_string(root.join("lib.kl1")).unwrap(),
            format!("{LIB}% edited by hand\n")
        );
        // Unchanged: written, the comment above the predicate kept.
        match define(&ws, "root.kl1", Some("lib.kl1"), "two(X) :- X = 3.") {
            Outcome::Written { changes, .. } => {
                assert_eq!(
                    (changes[0].declaration, changes[0].clauses_removed, changes[0].clauses_added),
                    ("kept", 1, 1)
                );
            }
            Outcome::Refused(why) => panic!("{why}"),
            Outcome::Rejected(m) => panic!("{}", m[0].shown()),
        }
        let lib = std::fs::read_to_string(root.join("lib.kl1")).unwrap();
        assert!(lib.starts_with("% two\n") && lib.contains("two(X) :- X = 3."), "{lib}");
        // A file read in UTF-16 by its byte order mark is written back in UTF-16, with the
        // mark; one without a mark stays UTF-8 (the root, above).
        use streamlog_syntax::data::{Encoding, decode, encode};
        std::fs::write(root.join("lib.kl1"), encode(LIB, Encoding::Utf16Le, true)).unwrap();
        assert!(matches!(
            define(&ws, "root.kl1", Some("lib.kl1"), "two(X) :- X = 4."),
            Outcome::Written { .. }
        ));
        let (lib, encoding) = decode(&std::fs::read(root.join("lib.kl1")).unwrap(), None).unwrap();
        assert_eq!(encoding, Encoding::Utf16Le);
        assert!(lib.starts_with("% two\n") && lib.contains("two(X) :- X = 4."), "{lib}");
        assert!(std::fs::read(root.join("lib.kl1")).unwrap().starts_with(&[0xFF, 0xFE]));
        let _ = std::fs::remove_dir_all(&root);
    }
}
