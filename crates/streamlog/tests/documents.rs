//! The documentation, held against the implementation, so that a page that no longer says what the
//! program does turns the tests red.
//!
//! - Every fenced block marked `sl` or `kl1` on a page of `docs/` (the guides are in `skills.rs`) is a
//!   complete program, and `streamlog test` holds it to its lines: a block with
//!   `% expect-error: <text>` must be refused with that message, every other must be accepted and
//!   show one of its `% events:` traces. A block whose mark names a file as well (`sl shapes.sl`,
//!   `text edges.tsv`) is that file, for the programs of the page that include or read it.
//! - Every word and sign that a grammar of `docs/language/syntax.md` quotes occurs in an accepted
//!   program of that syntax. So a form added to a grammar needs a program, and the parser has to
//!   accept it.
//! - Every link in every Markdown file leads to a file that is there, and to a heading if it names one;
//!   every page of `docs/` can be reached from `docs/README.md`.
//! - The commands and options of `--help`, the exit statuses, the devices, the built-ins and the ways
//!   of evaluation are on the pages that explain them, and the pages name no others.
//! - Every rule (`R-SEND`, `S-CALL`, …) and every section (`§3.6`) of the specification that a page or
//!   a diagram names is there.
//! - Every page and section that a message or a comment of the sources names is there.
//! - `docs/performance/choosing-a-form.md` is the page of the plugin's skill, whose examples
//!   `skills.rs` holds against the engine.
//! - The paths in the table of CONTRIBUTING.md that says which page belongs to which source are there.
//!
//! The reserved words, the reserved namespaces, the limits and the names of the library are compared
//! with the pages in `streamlog-syntax` (`lower.rs`, `files.rs`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use streamlog_core::BUILTINS;

// The names that the command gives the ways of evaluation.
#[path = "../src/ways.rs"]
mod ways;

const BIN: &str = env!("CARGO_BIN_EXE_streamlog");
const SYNTAX: &str = "docs/language/syntax.md";

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// A file of the repository; a checkout on Windows may end its lines with CR LF.
fn read(path: &str) -> String {
    let text = fs::read_to_string(root().join(path)).unwrap_or_else(|e| panic!("{path}: {e}"));
    text.replace("\r\n", "\n")
}

/// The Markdown files below a directory of the repository, by their paths from its root.
fn markdown(dir: &str) -> Vec<String> {
    let mut found = Vec::new();
    for entry in fs::read_dir(root().join(dir)).unwrap() {
        let entry = entry.unwrap();
        let name = entry.file_name().to_string_lossy().to_string();
        let path = if dir.is_empty() { name.clone() } else { format!("{dir}/{name}") };
        // What Git ignores, and other people's work below it.
        if matches!(name.as_str(), "target" | ".git" | ".lake" | "node_modules" | ".streamlog") {
            continue;
        }
        if entry.file_type().unwrap().is_dir() {
            found.extend(markdown(&path));
        } else if name.ends_with(".md") {
            found.push(path);
        }
    }
    found.sort();
    found
}

/// The pages of `docs/`.
fn pages() -> Vec<String> {
    let found = markdown("docs");
    assert!(found.len() >= 20, "only {} pages found", found.len());
    found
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

fn blocks(page: &str, document: &str) -> Vec<Block> {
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
    assert!(open.is_none(), "{page}: a fenced block is not closed");
    found
}

#[test]
fn every_program_on_the_pages_is_read_as_it_says() {
    let all = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("documents");
    let _ = fs::remove_dir_all(&all);
    let (mut programs, mut dirs) = (0, Vec::new());
    for page in pages().iter().filter(|p| !p.starts_with("docs/guides/")) {
        // The files of a page are for its programs alone.
        let dir = all.join(page.replace(['/', '.'], "_"));
        let before = programs;
        for block in blocks(page, &read(page)) {
            let name = match block.mark.as_slice() {
                [_, name] => {
                    // A file with no initial process is there to be included.
                    let program = name.ends_with(".sl") || name.ends_with(".kl1");
                    programs += usize::from(program && block.text.contains("main"));
                    name.clone()
                }
                // The file name says where the program stands, for the messages of the test.
                [mark] if mark == "sl" || mark == "kl1" => {
                    programs += 1;
                    format!("line_{}.{mark}", block.line)
                }
                _ => continue,
            };
            fs::create_dir_all(&dir).unwrap();
            fs::write(dir.join(name), &block.text).unwrap();
        }
        if programs > before {
            dirs.push(dir);
        }
    }
    // The pages hold more programs than this; fewer means the blocks were not found.
    assert!(programs >= 24, "only {programs} programs found");
    let out = Command::new(BIN).arg("test").args(&dirs).args(["--runs", "2"]).output().unwrap();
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
    let blocks = blocks(SYNTAX, &read(SYNTAX));
    let grammars: Vec<&Block> = blocks.iter().filter(|b| b.text.starts_with("program ::=")).collect();
    assert_eq!(grammars.len(), 2, "{SYNTAX} has two grammars");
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

/// The anchors of a page as GitHub makes them from its headings: lower case, `-` for a space, no other
/// sign but `-` and `_`, and a number for a heading that was there before.
fn anchors(text: &str) -> BTreeSet<String> {
    let (mut found, mut fenced) = (BTreeSet::new(), false);
    for line in text.lines() {
        if line.trim_start().starts_with("```") {
            fenced = !fenced;
        }
        let heading = line.trim_start_matches('#');
        if fenced || heading.len() == line.len() || !heading.starts_with(' ') {
            continue;
        }
        let kept = heading.trim().to_lowercase();
        let kept = kept.chars().filter(|c| c.is_alphanumeric() || matches!(c, ' ' | '-' | '_'));
        let anchor: String = kept.map(|c| if c == ' ' { '-' } else { c }).collect();
        let mut name = anchor.clone();
        let mut again = 0;
        while !found.insert(name) {
            again += 1;
            name = format!("{anchor}-{again}");
        }
    }
    found
}

/// The targets of the links of a page, outside its fenced blocks and code.
fn links(text: &str) -> Vec<String> {
    let (mut found, mut fenced) = (Vec::new(), false);
    for line in text.lines() {
        if line.trim_start().starts_with("```") {
            fenced = !fenced;
        }
        if fenced {
            continue;
        }
        // A piece of code may hold the signs of a link.
        let text: String = line.split('`').step_by(2).collect();
        for part in text.split("](").skip(1) {
            let target = part.split([')', ' ']).next().unwrap_or_default();
            found.push(target.to_string());
        }
    }
    found
}

/// A path from the root of the repository, without `.` and `..`; none if it leaves the repository.
fn plain(path: &str) -> Option<String> {
    let mut parts: Vec<&str> = Vec::new();
    for part in path.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                parts.pop()?;
            }
            part => parts.push(part),
        }
    }
    Some(parts.join("/"))
}

/// Where a link of a page leads: a path of the repository, and a heading. None for the rest of the web.
fn leads(page: &str, link: &str) -> Option<(String, Option<String>)> {
    let (path, heading) = match link.split_once('#') {
        Some((path, heading)) => (path, Some(heading.to_string())),
        None => (link, None),
    };
    // The pages of the crates on crates.io give the whole address.
    for here in ["blob", "tree"] {
        let address = format!("https://github.com/bojingler/StreamLog/{here}/main/");
        if let Some(path) = path.strip_prefix(&address) {
            return Some((path.to_string(), heading));
        }
    }
    if path.contains(':') {
        return None;
    }
    if path.is_empty() {
        return Some((page.to_string(), heading));
    }
    let folder = page.rsplit_once('/').map_or("", |(folder, _)| folder);
    let path =
        plain(&format!("{folder}/{path}")).unwrap_or_else(|| panic!("{page}: {link} leaves the repository"));
    Some((path, heading))
}

#[test]
fn every_link_leads_somewhere() {
    let (mut wrong, mut count) = (Vec::new(), 0);
    let mut known: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for page in markdown("") {
        // The specification is not ours to edit, and its text has signs that look like links.
        if page == "spec/foundation_specification.md" {
            continue;
        }
        for link in links(&read(&page)) {
            let Some((path, heading)) = leads(&page, &link) else { continue };
            count += 1;
            if !root().join(&path).exists() {
                wrong.push(format!("{page}: {link}: no {path}"));
                continue;
            }
            if let Some(heading) = heading {
                // A line of a source, `#L10`, is no heading.
                if !path.ends_with(".md") {
                    continue;
                }
                let there = known.entry(path.clone()).or_insert_with(|| anchors(&read(&path)));
                if !there.contains(&heading) {
                    wrong.push(format!("{page}: {link}: no such heading in {path}"));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{} of {count} links lead nowhere:\n{}", wrong.len(), wrong.join("\n"));
    assert!(count >= 300, "only {count} links found");
}

#[test]
fn every_page_can_be_reached_from_the_first() {
    let mut reached = BTreeSet::from(["docs/README.md".to_string()]);
    let mut open = vec!["docs/README.md".to_string()];
    while let Some(page) = open.pop() {
        for link in links(&read(&page)) {
            let Some((mut path, _)) = leads(&page, &link) else { continue };
            if root().join(&path).is_dir() {
                path.push_str("/README.md");
            }
            let page = path.starts_with("docs/") && path.ends_with(".md") && root().join(&path).is_file();
            if page && reached.insert(path.clone()) {
                open.push(path);
            }
        }
    }
    // The signpost for the messages of older versions, to which nothing leads any more.
    let alone: Vec<String> =
        pages().into_iter().filter(|p| p != "docs/syntax.md" && !reached.contains(p)).collect();
    assert!(alone.is_empty(), "no way from docs/README.md to {alone:?}");
}

/// The options `--…` in a text.
fn options(text: &str) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    for (at, _) in text.match_indices("--") {
        let before = text[..at].chars().next_back();
        if before.is_some_and(|c| c.is_alphanumeric() || matches!(c, '-' | '<' | '|' | '_')) {
            continue;
        }
        let name: String = text[at + 2..]
            .chars()
            .take_while(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || *c == '-')
            .collect();
        if name.starts_with(|c: char| c.is_ascii_lowercase()) {
            found.insert(format!("--{}", name.trim_end_matches('-')));
        }
    }
    found
}

fn help() -> String {
    let out = Command::new(BIN).arg("--help").output().unwrap();
    String::from_utf8(out.stdout).unwrap()
}

#[test]
fn the_reference_has_the_commands_and_options_of_the_program() {
    let help = help();
    let mut reference = String::new();
    for page in markdown("docs/reference").into_iter().chain(markdown("docs/integrations")) {
        reference.push_str(&read(&page));
    }
    let offered = options(&help);
    assert!(offered.len() >= 40, "only {} options found in --help", offered.len());
    let missing: Vec<&String> = offered.iter().filter(|o| !options(&reference).contains(*o)).collect();
    assert!(
        missing.is_empty(),
        "options that no page of docs/reference or docs/integrations explains: {missing:?}"
    );
    // The other way round, wherever a line speaks of the command.
    let mut wrong = Vec::new();
    let mut texts: Vec<String> = pages();
    texts.push("README.md".to_string());
    texts.extend(markdown(".claude/skills"));
    for page in texts {
        for line in read(&page).lines().filter(|l| l.contains("streamlog ") && !l.contains("cargo ")) {
            for name in options(line).difference(&offered) {
                if !matches!(name.as_str(), "--help") {
                    wrong.push(format!("{page}: {name}: {}", line.trim()));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "options that the program does not have:\n{}", wrong.join("\n"));
    for line in help.lines().filter_map(|l| l.strip_prefix("  streamlog ")) {
        let command: Vec<&str> =
            line.split(' ').take_while(|w| w.starts_with(|c: char| c.is_ascii_lowercase())).collect();
        let command = command.join(" ");
        if !command.is_empty() {
            let named = reference.contains(&format!("streamlog {command}"))
                || reference.contains(&format!("`{command}`"));
            assert!(named, "no page of docs/reference or docs/integrations names `streamlog {command}`");
        }
    }
}

/// The first column of every table of a text, without its backquotes, cell by cell.
fn first_cells(text: &str) -> Vec<String> {
    let cells = text.lines().filter(|l| l.starts_with("| ")).filter_map(|l| l.split('|').nth(1));
    cells.map(|c| c.replace('`', "").trim().to_string()).collect()
}

#[test]
fn the_exit_statuses_are_those_of_the_program() {
    let mut own = BTreeSet::new();
    for entry in fs::read_dir(root().join("crates/streamlog/src")).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_some_and(|e| e == "rs") {
            let source = fs::read_to_string(&path).unwrap();
            for part in source.split("const EX_").skip(1) {
                let value = part.split_once(" = ").unwrap().1.split(';').next().unwrap();
                own.insert(value.parse::<u8>().unwrap_or_else(|_| panic!("{}: {value}", path.display())));
            }
        }
    }
    assert!(own.len() >= 5, "only {own:?} found in the sources");
    let page = read("docs/reference/cli.md");
    let section = page.split_once("## Exit statuses").unwrap().1.split_once("\n## ").unwrap().0;
    let told: BTreeSet<u8> = first_cells(section).iter().filter_map(|c| c.parse().ok()).collect();
    let missing: Vec<&u8> = own.difference(&told).collect();
    assert!(missing.is_empty(), "exit statuses that docs/reference/cli.md does not explain: {missing:?}");
    // 0 to 5 are those of a run (§5), and 141 is how a shell shows the end by a closed pipe.
    let extra: Vec<&u8> = told.iter().filter(|s| !own.contains(s) && **s > 5 && **s != 141).collect();
    assert!(
        extra.is_empty(),
        "exit statuses in docs/reference/cli.md that the program does not have: {extra:?}"
    );
}

#[test]
fn the_devices_are_those_of_the_program() {
    let out = Command::new(BIN).arg("devices").output().unwrap();
    let list = String::from_utf8(out.stdout).unwrap();
    let own: BTreeSet<&str> = list
        .lines()
        .filter(|l| l.contains(" available "))
        .filter_map(|l| l.split([' ', ':']).next())
        .collect();
    assert!(own.contains("cores") && own.contains("xpu"), "{list}");
    for page in ["docs/guides/running.md", ".claude/skills/streamlog-bulk-queries/SKILL.md"] {
        let cells = first_cells(&read(page));
        let told: BTreeSet<&str> = cells.iter().map(|c| c.split([',', ':']).next().unwrap()).collect();
        let missing: Vec<&&str> = own.iter().filter(|d| !told.contains(**d)).collect();
        assert!(missing.is_empty(), "{page} has no row for the devices {missing:?}");
    }
}

#[test]
fn the_built_ins_are_those_of_the_program() {
    let own: BTreeSet<String> = BUILTINS.iter().map(|b| b.name.to_string()).collect();
    assert!(own.len() >= 20, "{own:?}");
    for page in
        ["docs/reference/standard-library.md", ".claude/skills/streamlog-programming/references/syntax.md"]
    {
        let text = read(page);
        let missing: Vec<&String> = own.iter().filter(|n| !text.contains(&format!("`{n}"))).collect();
        assert!(missing.is_empty(), "{page} does not name the built-ins {missing:?}");
    }
}

#[test]
fn the_ways_of_evaluation_are_explained() {
    let (plans, counters) = (read("docs/reference/queries.md"), read("docs/reference/cli.md"));
    for way in [ways::DENSE, ways::EACH_VALUE, ways::BY_ROWS, ways::BY_INDEX] {
        assert!(plans.contains(&format!("`{way}")), "docs/reference/queries.md, *Plans*: no `{way}`");
    }
    let counters = counters.split_whitespace().collect::<Vec<_>>().join(" ");
    for way in [ways::IN_PART, ways::THROUGH, ways::FOLLOWED] {
        assert!(counters.contains(way), "docs/reference/cli.md: no `{way}`");
    }
}

/// The names of rules in a text (`R-SEND`, `S-CALL`), and its references to sections (`§3.6`).
fn rules_and_sections(text: &str) -> (BTreeSet<String>, BTreeSet<String>) {
    let (mut rules, mut sections) = (BTreeSet::new(), BTreeSet::new());
    for start in ["R-", "S-"] {
        for (at, _) in text.match_indices(start) {
            if text[..at]
                .chars()
                .next_back()
                .is_some_and(|c| c.is_alphanumeric() || matches!(c, '-' | '_' | '/'))
            {
                continue;
            }
            let name: String =
                text[at + 2..].chars().take_while(|c| c.is_ascii_uppercase() || *c == '-').collect();
            let name = name.trim_end_matches('-');
            if name.len() >= 3 {
                rules.insert(format!("{start}{name}"));
            }
        }
    }
    for part in text.split('§').skip(1) {
        let number: String = part.chars().take_while(|c| c.is_ascii_digit() || *c == '.').collect();
        let number = number.trim_end_matches('.');
        if !number.is_empty() {
            sections.insert(number.to_string());
        }
    }
    (rules, sections)
}

#[test]
fn the_pages_name_rules_and_sections_that_the_specification_has() {
    let specification = read("spec/foundation_specification.md");
    let (rules, _) = rules_and_sections(&specification);
    let sections: BTreeSet<String> = specification
        .lines()
        .filter(|l| l.starts_with('#'))
        .filter_map(|l| l.trim_start_matches('#').split_whitespace().next())
        .map(|n| n.trim_end_matches('.').to_string())
        .collect();
    assert!(rules.len() >= 30 && sections.len() >= 30, "{} rules, {} sections", rules.len(), sections.len());
    let mut wrong = Vec::new();
    let mut texts = pages();
    texts.push("README.md".to_string());
    texts.extend(markdown(".claude/skills"));
    for page in texts {
        let (named, referred) = rules_and_sections(&read(&page));
        wrong.extend(named.difference(&rules).map(|r| format!("{page}: {r}")));
        wrong.extend(referred.difference(&sections).map(|s| format!("{page}: §{s}")));
    }
    assert!(wrong.is_empty(), "not in the specification:\n{}", wrong.join("\n"));
}

#[test]
fn the_page_on_forms_is_that_of_the_plugin() {
    let skill = ".claude/skills/streamlog-bulk-queries/references/choosing-a-form.md";
    let page = "docs/performance/choosing-a-form.md";
    assert!(read(skill) == read(page), "{page} and {skill} differ; the second is held against the engine");
}

#[test]
fn the_table_of_what_moves_with_what_names_what_is_there() {
    let text = read("CONTRIBUTING.md");
    let table =
        text.split_once("## What moves with what").expect("CONTRIBUTING.md, *What moves with what*").1;
    let rows: Vec<&str> =
        table.lines().skip_while(|l| !l.starts_with("| ")).take_while(|l| l.starts_with("| ")).collect();
    assert!(rows.len() >= 10, "only {} rows", rows.len());
    for path in rows.iter().flat_map(|r| r.split('`').skip(1).step_by(2)) {
        assert!(Path::new(&root().join(path)).exists(), "CONTRIBUTING.md, *What moves with what*: no {path}");
    }
}

#[test]
fn the_rounds_on_the_page_about_relations_are_those_of_the_plan() {
    let page = read("docs/language/relations.md");
    let program =
        blocks("docs/language/relations.md", &page).into_iter().find(|b| b.mark == ["kl1", "round.kl1"]);
    let file = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("round.kl1");
    fs::write(&file, program.expect("round.kl1 on the page").text).unwrap();
    let out = Command::new(BIN).arg("plan").arg(&file).arg("way(a, Y)").output().unwrap();
    let plan = String::from_utf8(out.stdout).unwrap();
    // Without the time at the end, and without the component of the query.
    let rounds: Vec<&str> =
        plan.lines().filter(|l| l.contains(": way +")).map(|l| l.rsplit_once(';').unwrap().0).collect();
    assert_eq!(rounds.len(), 4, "{plan}");
    let shown = format!("$ streamlog plan round.kl1 'way(a, Y)'\n{}\n", rounds.join("\n"));
    assert!(page.contains(&shown), "the page does not show\n{shown}");
}

/// The Rust sources below a directory of the repository.
fn sources(dir: &Path, found: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            sources(&path, found);
        } else if path.extension().is_some_and(|e| e == "rs") {
            found.push(path);
        }
    }
}

#[test]
fn the_messages_and_the_sources_name_pages_and_sections_that_are_there() {
    let (mut files, mut wrong, mut count) = (Vec::new(), Vec::new(), 0);
    sources(&root().join("crates"), &mut files);
    for file in files.iter().filter(|f| !f.ends_with("documents.rs")) {
        // One line, without the marks of comments, so that a name may go over the end of a line.
        let text = fs::read_to_string(file).unwrap();
        let words = text.split_whitespace().filter(|w| !matches!(*w, "//" | "///" | "//!"));
        let text = words.collect::<Vec<_>>().join(" ");
        for part in text.split("docs/").skip(1) {
            let Some(end) = part.find(".md") else { continue };
            // A path, and not a sentence that ends in another file.
            if !part[..end].chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '/' | '-' | '.')) {
                continue;
            }
            let page = format!("docs/{}.md", &part[..end]);
            count += 1;
            let shown = file.strip_prefix(root()).unwrap_or(file).display();
            if !root().join(&page).is_file() {
                wrong.push(format!("{shown}: no {page}"));
                continue;
            }
            let after = part[end + 3..].trim_start_matches(['`', ',', ' ', '(']);
            let Some(name) = after.strip_prefix('*').and_then(|a| a.split_once('*')).map(|(n, _)| n) else {
                continue;
            };
            let plain = |t: &str| t.replace('`', "").to_lowercase();
            let page_text = read(&page).split_whitespace().collect::<Vec<_>>().join(" ");
            // A heading, or a paragraph or point that begins with its name.
            let there = plain(&page_text).contains(&format!("# {}", plain(name)))
                || plain(&page_text).contains(&format!("**{}", plain(name)));
            if !there {
                wrong.push(format!("{shown}: {page} has no *{name}*"));
            }
        }
    }
    assert!(wrong.is_empty(), "{} of {count}:\n{}", wrong.len(), wrong.join("\n"));
    assert!(count >= 150, "only {count} pages named");
}
