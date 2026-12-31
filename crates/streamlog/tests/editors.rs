//! The editor support in `editors/`: the TextMate grammars of both syntaxes and the
//! Visual Studio Code extension that carries them, held to the language they describe.

#[path = "../src/json.rs"]
#[allow(dead_code)]
mod json;

use json::Json;
use std::path::PathBuf;

fn editors() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../editors/vscode")
}

fn read(path: &str) -> Json {
    let text = std::fs::read_to_string(editors().join(path)).unwrap_or_else(|e| panic!("{path}: {e}"));
    Json::parse(&text).unwrap_or_else(|e| panic!("{path}: {e}"))
}

/// Every pattern of a grammar, as the text of its regular expressions.
fn patterns(grammar: &Json) -> String {
    let mut all = String::new();
    fn walk(v: &Json, all: &mut String) {
        match v {
            Json::Obj(members) => {
                for (k, v) in members {
                    if matches!(k.as_str(), "match" | "begin" | "end") {
                        all.push_str(v.as_str().unwrap_or(""));
                        all.push('\n');
                    }
                    walk(v, all);
                }
            }
            Json::Arr(items) => items.iter().for_each(|i| walk(i, all)),
            _ => {}
        }
    }
    walk(grammar, &mut all);
    all
}

/// The words of the concrete syntax that a reader must tell apart (docs/language/syntax.md).
const KEYWORDS: &[&str] = &[
    "data", "ext", "Ext", "pred", "table", "proc", "include", "rows", "row", "if", "then", "else", "once",
    "all", "tabled", "spawn", "wait", "new", "exists", "true", "main", "P0", "P₀", "@gpu", "ν", "∃", "div",
    "mod", "not", "¬", "count", "sum", "min", "max",
];

/// The words of an aggregate are keywords only before the braces of its set
/// (`count{y | path(a, y)}`), so that `set::min` and a predicate named `max` keep their colour.
#[test]
fn the_aggregate_words_are_marked_only_before_a_brace() {
    for path in ["syntaxes/streamlog.tmLanguage.json", "syntaxes/streamlog-kl1.tmLanguage.json"] {
        let all = patterns(&read(path));
        let aggregate = all
            .lines()
            .find(|l| l.contains("count|sum|min|max"))
            .unwrap_or_else(|| panic!("{path}: no aggregates"));
        assert!(aggregate.contains(r"(?=\s*\{)"), "{path}: {aggregate}");
    }
}

/// The namespaces of the built-ins (§1.1, §1.8).
const RESERVED: &[&str] =
    &["int", "rat", "string", "ord", "set", "list", "option", "pair", "ch", "fut", "prom", "std"];

#[test]
fn the_extension_names_both_grammars_and_follows_the_workspace_version() {
    let package = read("package.json");
    assert_eq!(package.get("version").and_then(Json::as_str), Some(env!("CARGO_PKG_VERSION")));
    let contributes = package.get("contributes").unwrap();
    let Some(Json::Arr(grammars)) = contributes.get("grammars") else { panic!("no grammars") };
    let Some(Json::Arr(languages)) = contributes.get("languages") else { panic!("no languages") };
    let extensions: Vec<String> = languages.iter().map(|l| l.get("extensions").unwrap().to_line()).collect();
    assert_eq!(extensions, [r#"[".sl"]"#, r#"[".kl1"]"#]);
    for g in grammars {
        let path = g.get("path").and_then(Json::as_str).unwrap();
        let grammar = read(path.trim_start_matches("./"));
        assert_eq!(grammar.get("scopeName"), g.get("scopeName"), "{path}");
    }
    read("language-configuration.json");
}

#[test]
fn every_keyword_and_reserved_namespace_has_a_pattern() {
    for path in ["syntaxes/streamlog.tmLanguage.json", "syntaxes/streamlog-kl1.tmLanguage.json"] {
        let all = patterns(&read(path));
        for word in KEYWORDS {
            assert!(all.contains(word), "{path}: no pattern for `{word}`");
        }
        let builtin =
            all.lines().find(|l| l.contains("ord|")).unwrap_or_else(|| panic!("{path}: no built-ins"));
        for ns in RESERVED {
            assert!(builtin.contains(ns), "{path}: the namespace `{ns}` is missing");
        }
        // The variables of the KL1-flavoured syntax are capitalised; those of the formal
        // syntax are not marked.
        assert_eq!(all.contains(r"\p{Lu}"), path.contains("kl1"), "{path}");
    }
}
