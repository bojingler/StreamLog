//! The programs that this repository holds, found and put together: the cases of the conformance
//! suite as its suites assemble them, and the fenced blocks of the documents. The fuzz test edits
//! them, and the compatibility corpus records them.

use std::path::{Path, PathBuf};

/// The query operators that `OP` stands for in a case of the conformance suite.
pub const OPERATORS: [&str; 3] = ["all", "tabled all", "@gpu all"];

/// A program of the repository.
#[derive(Clone, Debug, Default)]
pub struct Source {
    /// Where it stands: `bulk/cases.txt, case G1 with tabled all`, `page.md, block at line 12`.
    pub name: String,
    /// Written in the KL1-flavoured syntax, and else in the formal one.
    pub kl1: bool,
    /// Its text, with line ends LF whatever the checkout has.
    pub text: String,
    /// Its file, if the program is one file as it stands: what it includes is relative to it.
    pub file: Option<PathBuf>,
    /// The script of its case, if it has one (`streamlog_harness::parse_script`).
    pub script: Option<String>,
    /// The files that the page of a fenced block gives and the block names, with their texts.
    pub beside: Vec<(String, String)>,
    /// The name of the file that a fenced block is, if its mark gives one.
    pub named: Option<String>,
}

impl Source {
    /// Whether it includes files other than modules of the library, so that it can be read only
    /// from its place.
    pub fn includes_files(&self) -> bool {
        self.text.contains("include \"") || self.text.contains("include(\"")
    }

    /// Whether its text says that it must be refused.
    pub fn is_rejection(&self) -> bool {
        self.text.contains("% expect: reject") || self.text.contains("% expect-error:")
    }

    /// Whether its relations are so large that the reference machine, which computes them as the
    /// definition says, takes minutes.
    pub fn is_large(&self) -> bool {
        ["contract/C14.sl", "references/choosing-a-form.md"].iter().any(|l| self.name.contains(l))
    }
}

/// The local variables that the bulk cases of a case table use (as in `batching.rs`).
const BULK_PREFIX: &str = "(∃s:set(node)) (∃sb:set(boxed)) (∃bset:set(node)) (∃sp:set(pair(node, node))) (∃ss:set(string)) (∃w:string) (∃x:node) (∃y:node) (∃z:node)";

/// The further local variables of the bulk cases of v0.12 (`bulk/cases-v012.txt`).
const BULK_PREFIX_V012: &str = "(∃sn:set(pair(node, int))) (∃si:set(int)) (∃n:int) (∃m:node) (∃k:int)";

/// The text of a file, with line ends LF: Git may have turned them into CR LF on Windows.
fn read(path: &Path) -> String {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    text.replace("\r\n", "\n")
}

/// The entries of a directory, sorted by name.
fn entries(dir: &Path) -> Vec<PathBuf> {
    let mut entries: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .map(|e| e.unwrap_or_else(|e| panic!("{}: {e}", dir.display())).path())
        .collect();
    entries.sort();
    entries
}

fn file_name(path: &Path) -> String {
    path.file_name().unwrap_or_default().to_string_lossy().to_string()
}

/// A program, once for each operator if it has `OP`.
fn push(out: &mut Vec<Source>, source: Source) {
    if source.text.contains("OP") {
        for op in OPERATORS {
            let (name, text) = (format!("{} with {op}", source.name), source.text.replace("OP", op));
            out.push(Source { name, text, ..source.clone() });
        }
    } else {
        out.push(source);
    }
}

/// The programs of the conformance suite in `root`, those it rejects included, assembled as its
/// suites assemble them: a case is the fixture of its suite followed by its initial process.
pub fn conformance(root: &Path) -> Vec<Source> {
    let mut out = Vec::new();
    let fixture = |name: &str| {
        let path = root.join("fixtures").join(format!("{name}.sl"));
        path.is_file().then(|| read(&path))
    };
    for dir in entries(root) {
        if !dir.is_dir() || dir.ends_with("fixtures") {
            continue;
        }
        let suite = file_name(&dir);
        // Files that cases include (`notation/include/`) are parts of programs, not programs.
        for path in entries(&dir).into_iter().filter(|p| p.is_file()) {
            let name = format!("{suite}/{}", file_name(&path));
            let kl1 = path.extension().is_some_and(|e| e == "kl1");
            match path.extension().and_then(|e| e.to_str()) {
                Some("sl" | "kl1") => {
                    let text = read(&path);
                    // The fixtures its first line names (`over fixtures/bulk.sl and
                    // fixtures/bulk-v012.sl`), in order.
                    let head = text.lines().next().unwrap_or_default();
                    let over: Vec<String> = head
                        .split("fixtures/")
                        .skip(1)
                        .filter_map(|rest| rest.split(".sl").next())
                        .filter_map(fixture)
                        .collect();
                    let script = ["% script:", "% events:"]
                        .iter()
                        .find_map(|key| text.lines().find_map(|l| l.strip_prefix(key)))
                        .map(|s| s.trim().to_string());
                    let (text, file) = if over.is_empty() {
                        (text, Some(path))
                    } else {
                        (format!("{}\n{text}", over.join("\n")), None)
                    };
                    push(&mut out, Source { name, kl1, text, file, script, ..Source::default() });
                }
                Some("txt") => {
                    let Some(mut before) = fixture(&suite) else { continue };
                    // The cases of v0.12 and v0.13 have a fixture of their own besides the
                    // suite's.
                    let version = ["v012", "v013"].into_iter().find(|v| name.ends_with(&format!("-{v}.txt")));
                    if let Some(version) = version {
                        before.push('\n');
                        before.push_str(&read(&root.join("fixtures").join(format!("{suite}-{version}.sl"))));
                    }
                    let prefix = match (suite.as_str(), version) {
                        ("bulk", None) => BULK_PREFIX.to_string(),
                        ("bulk", Some(_)) => format!("{BULK_PREFIX} {BULK_PREFIX_V012}"),
                        _ => String::new(),
                    };
                    for line in read(&path).lines().filter(|l| !l.starts_with('%') && !l.trim().is_empty()) {
                        // Name, what it tests, the process (which may hold ` | `), the script.
                        let mut head = line.splitn(3, " | ");
                        let (Some(case), Some(_), Some(rest)) = (head.next(), head.next(), head.next())
                        else {
                            continue;
                        };
                        let Some((process, script)) = rest.rsplit_once(" | ") else { continue };
                        push(
                            &mut out,
                            Source {
                                name: format!("{name}, case {case}"),
                                text: format!("{before}\nmain = {prefix} {process}\n"),
                                script: Some(script.trim().to_string()),
                                ..Source::default()
                            },
                        );
                    }
                }
                _ => {}
            }
        }
    }
    out
}

/// The programs in the pages under `dir`, or in the page `dir`: the fenced blocks marked `sl` or
/// `kl1`. A block whose mark names a file as well (`kl1 desk.kl1`, `text edges.tsv`) is that file,
/// for the programs that include or read it ([`Source::beside`]); a program with a name
/// ([`Source::named`]) may be one for others to include, without an initial process.
pub fn fenced(dir: &Path) -> Vec<Source> {
    let mut out = Vec::new();
    let mut files = Vec::new();
    pages(dir, &file_name(dir), &mut out, &mut files);
    for program in &mut out {
        let page = program.name.split(", block").next().unwrap_or_default().to_string();
        let line = program.name.rsplit(' ').next().and_then(|n| n.parse().ok()).unwrap_or(usize::MAX);
        program.beside = needed(&program.text, &page, line, &files);
    }
    out
}

/// A block that is a file: its page, the line of its fence, its name and its text.
struct File {
    page: String,
    line: usize,
    name: String,
    text: String,
}

/// The files that a text at `line` of `page` names, and those that they name. Where several have
/// one name, a reader has the last that stands before it on the page; else the page's first; else
/// that of another page.
fn needed(text: &str, page: &str, line: usize, files: &[File]) -> Vec<(String, String)> {
    let mut found: Vec<(String, String)> = Vec::new();
    let mut texts = vec![text.to_string()];
    while let Some(text) = texts.pop() {
        for file in files.iter().filter(|f| text.contains(&format!("\"{}\"", f.name))) {
            if found.iter().any(|(name, _)| *name == file.name) {
                continue;
            }
            let same = || files.iter().filter(|f| f.name == file.name);
            let here = || same().filter(|f| f.page == page);
            let best = here().rfind(|f| f.line < line).or_else(|| here().next()).unwrap_or(file);
            found.push((best.name.clone(), best.text.clone()));
            texts.push(best.text.clone());
        }
    }
    found.sort();
    found
}

fn pages(path: &Path, name: &str, out: &mut Vec<Source>, files: &mut Vec<File>) {
    if path.is_dir() {
        for entry in entries(path) {
            pages(&entry, &format!("{name}/{}", file_name(&entry)), out, files);
        }
        return;
    }
    if path.extension().is_none_or(|e| e != "md") {
        return;
    }
    // The mark of the block that is open, the line of its fence, and its text.
    let mut block: Option<(String, usize, String)> = None;
    for (n, line) in read(path).lines().enumerate() {
        match (line.strip_prefix("```"), &mut block) {
            (Some(mark), None) => block = Some((mark.trim().to_string(), n + 1, String::new())),
            (None, Some((_, _, text))) => {
                text.push_str(line);
                text.push('\n');
            }
            (None, None) => {}
            (Some(_), Some(_)) => {
                let Some((mark, line, text)) = block.take() else { continue };
                let (syntax, named) = match mark.split_once(' ') {
                    Some((syntax, file)) => (syntax, Some(file.trim().to_string())),
                    None => (mark.as_str(), None),
                };
                if let Some(file) = &named {
                    files.push(File { page: name.into(), line, name: file.clone(), text: text.clone() });
                }
                if syntax == "sl" || syntax == "kl1" {
                    out.push(Source {
                        name: format!("{name}, block at line {line}"),
                        kl1: syntax == "kl1",
                        text,
                        named,
                        ..Source::default()
                    });
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_program_of_a_page_gets_the_files_that_its_reader_has() {
        let file = |page: &str, line, name: &str, text: &str| File {
            page: page.into(),
            line,
            name: name.into(),
            text: text.into(),
        };
        let files = [
            file("a", 1, "t.tsv", "1"),
            file("a", 9, "t.tsv", "2"),
            file("a", 20, "t.tsv", "3"),
            file("a", 30, "net.kl1", ":- table t(-int) from \"t.tsv\"."),
            file("b", 5, "x.tsv", "unused"),
        ];
        let of = |text: &str, page: &str, line| {
            needed(text, page, line, &files).into_iter().map(|(n, t)| format!("{n}={t}")).collect::<Vec<_>>()
        };
        assert_eq!(of("from \"t.tsv\"", "a", 12), ["t.tsv=2"]);
        assert_eq!(of("from \"t.tsv\"", "b", 12), ["t.tsv=1"]);
        assert_eq!(
            of("include(\"net.kl1\")", "b", 1),
            ["net.kl1=:- table t(-int) from \"t.tsv\".", "t.tsv=1"]
        );
        assert!(of("t.tsv", "a", 12).is_empty());
    }
}
