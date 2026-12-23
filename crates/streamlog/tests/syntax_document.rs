//! `docs/syntax.md`, the document that defines the concrete syntax and the host interface,
//! held against the implementation.
//!
//! - Every fenced block marked `sl` or `kl1` is a complete program, and `streamlog test`
//!   holds it to its lines: a block with `% expect-error: <text>` must be refused with that
//!   message, every other must be accepted and show one of its `% events:` traces.
//! - A block whose mark names a file as well (`sl shapes.sl`, `text edges.tsv`) is that file,
//!   for the programs that include or read it.
//! - Every word and sign that a grammar quotes occurs in an accepted program of that syntax.
//!   So a form added to a grammar needs a program, and the parser has to accept it.
//! - Every link to a section leads to one.
//!
//! The reserved words, the reserved namespaces and the limits are compared with the
//! document in `streamlog-syntax` (`lower.rs`).

use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

const BIN: &str = env!("CARGO_BIN_EXE_streamlog");

/// The document; a checkout on Windows may end its lines with CR LF.
fn document() -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/syntax.md");
    fs::read_to_string(path).unwrap().replace("\r\n", "\n")
}

/// A fenced block: the line it starts at, the words after its fence, and its text.
struct Block {
    line: usize,
    mark: Vec<String>,
    text: String,
}

impl Block {
    fn is(&self, syntax: &str) -> bool {
        self.mark.first().is_some_and(|m| m == syntax)
    }
}

fn blocks(document: &str) -> Vec<Block> {
    let mut found = Vec::new();
    let mut open: Option<Block> = None;
    for (index, line) in document.lines().enumerate() {
        match (line.strip_prefix("```"), &mut open) {
            (Some(mark), None) => {
                let mark = mark.split_whitespace().map(str::to_string).collect();
                open = Some(Block { line: index + 1, mark, text: String::new() });
            }
            (Some(_), Some(_)) => found.extend(open.take()),
            (None, Some(block)) => {
                block.text.push_str(line);
                block.text.push('\n');
            }
            (None, None) => {}
        }
    }
    assert!(open.is_none(), "docs/syntax.md: a fenced block is not closed");
    found
}

#[test]
fn every_program_in_the_document_is_read_as_it_says() {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("syntax-document");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    let mut programs = 0;
    for block in blocks(&document()) {
        if let [_, name] = block.mark.as_slice() {
            fs::write(dir.join(name), &block.text).unwrap();
        } else if block.is("sl") || block.is("kl1") {
            programs += 1;
            // The file name says where the program stands, for the messages of the test.
            fs::write(dir.join(format!("line_{}.{}", block.line, block.mark[0])), &block.text).unwrap();
        }
    }
    // The document holds more programs than this; fewer means the blocks were not found.
    assert!(programs >= 15, "only {programs} programs found in docs/syntax.md");
    let out = Command::new(BIN).arg("test").arg(&dir).args(["--runs", "2"]).output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "streamlog test failed (status {:?}):\n{stdout}", out.status.code());
    assert!(stdout.contains(&format!("{programs} of {programs} files passed")), "{stdout}");
}

/// The words and signs that a grammar quotes: `'data'`, `'×'`, `':-'`.
fn quoted(grammar: &str) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    // The line of the type parameters shows the marks `'` and `''` themselves.
    for line in grammar.lines().filter(|l| !l.starts_with("tparam")) {
        for (index, part) in line.split('\'').enumerate() {
            if index % 2 == 1 {
                found.insert(part.to_string());
            }
        }
    }
    found
}

/// The words of a program, and its signs, each the longest of `signs` that begins there;
/// comments and strings are left out.
fn words_and_signs(program: &str, signs: &[String]) -> BTreeSet<String> {
    // `ν` is a binder and part of no word: `(νc:int, 1)`.
    let in_word = |c: char| c != 'ν' && (c.is_alphanumeric() || matches!(c, '_' | '@'));
    let mut found = BTreeSet::new();
    for line in program.lines() {
        let mut rest = line.split('%').next().unwrap_or_default();
        while let Some(first) = rest.chars().next() {
            let taken = if first == '"' {
                rest[1..].find('"').map_or(rest.len(), |end| end + 2)
            } else if in_word(first) {
                let end = rest.find(|c| !in_word(c)).unwrap_or(rest.len());
                found.insert(rest[..end].to_string());
                end
            } else if let Some(sign) =
                signs.iter().filter(|s| rest.starts_with(s.as_str())).max_by_key(|s| s.len())
            {
                found.insert(sign.clone());
                sign.len()
            } else {
                first.len_utf8()
            };
            rest = &rest[taken..];
        }
    }
    found
}

#[test]
fn the_programs_use_every_word_and_sign_of_the_grammars() {
    let document = document();
    let blocks = blocks(&document);
    let grammars: Vec<&Block> = blocks.iter().filter(|b| b.text.starts_with("program ::=")).collect();
    assert_eq!(grammars.len(), 2, "docs/syntax.md has two grammars");
    for (grammar, syntax) in grammars.into_iter().zip(["sl", "kl1"]) {
        let quoted = quoted(&grammar.text);
        assert!(
            quoted.len() >= 40,
            "only {} words and signs found in the grammar of .{syntax}",
            quoted.len()
        );
        let signs: Vec<String> =
            quoted.iter().filter(|q| *q == "ν" || !q.starts_with(char::is_alphanumeric)).cloned().collect();
        let used: BTreeSet<String> = blocks
            .iter()
            .filter(|b| b.is(syntax) && !b.text.contains("% expect-error:"))
            .flat_map(|b| words_and_signs(&b.text, &signs))
            .collect();
        let missing: Vec<&String> = quoted.difference(&used).collect();
        assert!(missing.is_empty(), "in the grammar of .{syntax} and in none of its programs: {missing:?}");
    }
}

#[test]
fn every_link_to_a_section_leads_to_one() {
    let document = document();
    // The anchor of a heading as GitHub makes it: lower case, `-` for a space, and no other
    // sign but `-` and `_`.
    let anchor = |heading: &str| -> String {
        let kept = heading.trim().to_lowercase();
        let kept = kept.chars().filter(|c| c.is_alphanumeric() || matches!(c, ' ' | '-' | '_'));
        kept.map(|c| if c == ' ' { '-' } else { c }).collect()
    };
    let headings: BTreeSet<String> = document
        .lines()
        .filter(|l| l.starts_with("## ") || l.starts_with("### "))
        .map(|l| anchor(l.trim_start_matches('#')))
        .collect();
    let mut links = 0;
    for part in document.split("](#").skip(1) {
        let target = part.split(')').next().unwrap_or_default();
        links += 1;
        assert!(headings.contains(target), "docs/syntax.md links to `#{target}`, which is no section");
    }
    assert!(links >= 15, "only {links} links found");
}
