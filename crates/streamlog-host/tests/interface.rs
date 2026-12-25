//! The public interface of this crate, listed in `interface.txt`: what a host may rely on. The test reads the source and
//! compares, so that no change of it goes unnoticed. A line that goes or changes may break a host; from `1.0.0` on
//! only new lines are allowed.
//!
//! `STREAMLOG_INTERFACE=write cargo test -p streamlog-host --test interface` writes the file anew.
//!
//! The source is taken as `cargo fmt` leaves it: an item begins in the first column, what belongs to it stands four
//! spaces in, and a block ends with a `}` as far left as it began.

use std::collections::BTreeSet;
use std::path::Path;

/// The declaration that begins in line `at`, on one line and without its body: up to the `{`, `;` or `,` that ends it.
fn declaration(lines: &[&str], at: usize) -> String {
    let mut text = String::new();
    for line in &lines[at..] {
        let line = line.trim();
        if !text.is_empty() && !text.ends_with(['(', '<']) && !line.starts_with([')', '>']) {
            text.push(' ');
        }
        text.push_str(line);
        if line.ends_with(['{', ';', '}']) {
            break;
        }
    }
    let end = text.find(" {").unwrap_or(text.len());
    let text = text[..end].trim_end_matches([';', ',']);
    // Whether a method changes its own copy of `self` is its own affair.
    text.replace(",)", ")").replace(",>", ">").replace("(mut self", "(self")
}

/// The names in the lists of `pub use` of the first page, by module.
fn shown(first: &str) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for line in first.lines().filter_map(|l| l.strip_prefix("pub use ")) {
        let (module, names) = line.trim_end_matches(';').split_once("::").expect("a module and its names");
        for name in names.trim_matches(['{', '}']).split(", ") {
            out.push((module.to_string(), name.to_string()));
        }
    }
    out
}

/// The lines of the block that begins in line `at`, which are its members: four spaces in, no comments.
fn members<'a>(lines: &'a [&'a str], at: usize) -> impl Iterator<Item = (usize, &'a str)> {
    let empty = lines[at].ends_with("{}");
    let end = (at..lines.len()).find(|&i| empty || lines[i] == "}").unwrap_or(lines.len());
    (at + 1..end).filter_map(|i| {
        let member = lines[i].strip_prefix("    ")?;
        let is = member.starts_with(|c: char| c.is_alphabetic());
        is.then_some((i, member))
    })
}

fn interface() -> Vec<String> {
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let read = |name: &str| std::fs::read_to_string(src.join(name)).unwrap().replace("\r\n", "\n");
    let first = read("lib.rs");
    let public: Vec<&str> = first.lines().filter(|l| l.starts_with("pub ")).collect();
    assert!(public.iter().all(|l| l.starts_with("pub use ") || *l == "pub mod inside;"), "{public:?}");
    let shown = shown(&first);
    let names: BTreeSet<&str> = shown.iter().map(|(_, name)| name.as_str()).collect();
    let mut out = BTreeSet::new();
    let modules: BTreeSet<&str> = shown.iter().map(|(module, _)| module.as_str()).collect();
    for module in modules {
        let text = read(&format!("{module}.rs"));
        let lines: Vec<&str> = text.lines().collect();
        let mut marks: Vec<&str> = Vec::new();
        for (at, line) in lines.iter().enumerate() {
            if line.starts_with("#[") {
                marks.push(line);
                continue;
            }
            // What stands further in belongs to an item above.
            if line.is_empty() || line.starts_with([' ', '}', ')', ']', '/']) {
                continue;
            }
            let item = declaration(&lines, at);
            let marks = std::mem::take(&mut marks);
            let words: Vec<&str> = item.split([' ', '<', '(']).collect();
            match words[..] {
                ["pub", "struct" | "enum" | "trait" | "type", name, ..] => {
                    assert!(names.contains(name), "`{name}` is public in `{module}` and not shown");
                    let open = if marks.contains(&"#[non_exhaustive]") { ", open" } else { "" };
                    out.insert(format!("{name}: {}{open}", words[1]));
                    for derived in marks.iter().filter_map(|m| m.strip_prefix("#[derive(")) {
                        for derived in derived.trim_end_matches(")]").split(", ") {
                            out.insert(format!("{name}: {derived}"));
                        }
                    }
                    if words[1] == "enum" || line.ends_with('{') {
                        for (i, member) in members(&lines, at) {
                            if words[1] == "enum" {
                                out.insert(format!("{name}::{}", member.trim_end_matches(',')));
                            } else if member.starts_with("pub ") {
                                out.insert(format!(
                                    "{name}.{}",
                                    declaration(&lines[..=i], i).trim_start_matches("pub ")
                                ));
                            }
                        }
                    } else if line.contains("(pub ") {
                        panic!("a public field without a name in `{name}`");
                    }
                }
                ["pub", "crate)", ..] => {}
                ["pub", ..] => panic!("`{item}` is public in `{module}`: only types are"),
                ["impl", ..] => {
                    let (of, what) = match item.split_once(" for ") {
                        // `for<'a>` in a bound is no `for` of an implementation.
                        Some((what, of)) => (of.to_string(), Some(what.to_string())),
                        None => (item.trim_start_matches("impl").trim_start().to_string(), None),
                    };
                    let name = |text: &str| -> Option<String> {
                        let words = text.split(|c: char| !c.is_alphanumeric());
                        words.into_iter().find(|w| names.contains(w)).map(str::to_string)
                    };
                    match what {
                        // Of a type of ours, or from one of them to one of Rust's.
                        Some(what) => {
                            if let Some(name) = name(&of).or_else(|| name(&what)) {
                                out.insert(format!("{name}: {what} for {of}"));
                            }
                        }
                        None => {
                            let Some(name) = name(&of) else { continue };
                            for (i, member) in members(&lines, at) {
                                if member.starts_with("pub ") && !member.starts_with("pub(crate)") {
                                    let text = declaration(&lines, i);
                                    out.insert(format!("{name}::{}", text.trim_start_matches("pub ")));
                                }
                            }
                        }
                    }
                }
                // The conversions of the integers, and those of owned values: as they are called.
                [call, ..]
                    if call.ends_with('!')
                        && *line != "macro_rules! integers {"
                        && *line != "macro_rules! owned {" =>
                {
                    let end =
                        (at..lines.len()).find(|&i| lines[i].ends_with(");") || lines[i] == "}").unwrap();
                    let whole: Vec<&str> = lines[at..=end].iter().map(|l| l.trim()).collect();
                    out.insert(format!("Value: {}", whole.join(" ")));
                }
                _ => {}
            }
        }
    }
    out.into_iter().collect()
}

#[test]
fn the_interface_is_as_listed() {
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("interface.txt");
    let now = interface().join("\n") + "\n";
    if std::env::var("STREAMLOG_INTERFACE").as_deref() == Ok("write") {
        std::fs::write(&file, &now).unwrap();
    }
    let listed = std::fs::read_to_string(&file).unwrap().replace("\r\n", "\n");
    let (a, b): (BTreeSet<&str>, BTreeSet<&str>) = (listed.lines().collect(), now.lines().collect());
    let gone: Vec<_> = a.difference(&b).collect();
    let new: Vec<_> = b.difference(&a).collect();
    assert!(
        gone.is_empty() && new.is_empty(),
        "the public interface has changed (interface.txt; this file says how it is written).\ngone or changed: {gone:#?}\nnew: {new:#?}"
    );
}
