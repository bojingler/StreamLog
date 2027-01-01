//! The command line: what the README shows is what it prints, and the status tells yes, no and no answer apart. And whatever a file holds, it is read or refused, and nothing else happens.

use std::path::PathBuf;
use std::process::Command;
use streamlog_fga::model::Model;
use streamlog_fga::yaml;

fn folder() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

/// A file of this folder. Git may have given it the line breaks of Windows.
fn text_of(path: &str) -> String {
    std::fs::read_to_string(folder().join(path)).unwrap().replace("\r\n", "\n")
}

/// What is printed, and the status.
fn run(arguments: &[&str]) -> (String, i32) {
    let program = env!("CARGO_BIN_EXE_streamlog-fga");
    let out = Command::new(program).args(arguments).current_dir(folder().join("example")).output().unwrap();
    let text = String::from_utf8(out.stdout).unwrap() + &String::from_utf8(out.stderr).unwrap();
    (text, out.status.code().unwrap())
}

#[test]
fn the_readme_shows_what_is_printed() {
    let readme = text_of("README.md");
    let mut shown = 0;
    for block in readme.split("```text\n").skip(1).map(|rest| rest.split("```").next().unwrap()) {
        let Some((command, expected)) = block.strip_prefix("$ fga ").and_then(|rest| rest.split_once('\n'))
        else {
            continue;
        };
        let (printed, _) = run(&command.split(' ').collect::<Vec<_>>());
        assert_eq!(printed, expected, "{command}");
        shown += 1;
    }
    assert_eq!(shown, 2);
    // The rules that it shows are those of the example.
    let (rules, _) = run(&["rules", "files.fga.yaml"]);
    for line in readme.lines().filter(|line| line.starts_with("can_")) {
        assert!(rules.contains(line), "{line}");
    }
}

#[test]
fn the_status_tells_yes_from_no() {
    let store = "files.fga.yaml";
    for (status, printed, arguments) in [
        (0, "yes\n", &["check", store, "user:anne", "viewer", "document:budget"][..]),
        (1, "no\n", &["check", store, "user:bob", "viewer", "document:budget"]),
        (0, "user:*\n", &["who", store, "viewer", "document:menu"]),
        (0, "agent:main\n", &["who", store, "writes", "place:/work/a"]),
        (
            0,
            "group:board#member\ngroup:staff#member\n",
            &["who", store, "viewer", "document:budget", "group#member"],
        ),
        (1, "", &["who", store, "editor", "document:menu"]),
        (0, "document:budget\ndocument:menu\n", &["what", store, "user:anne", "viewer", "document"]),
        (1, "", &["what", store, "user:carl", "owner", "folder"]),
        (
            0,
            "Tests 2/2 passing\nChecks 10/10 passing\nListObjects 2/2 passing\nListUsers 1/1 passing\n",
            &["test", store],
        ),
    ] {
        assert_eq!(run(arguments), (printed.to_string(), status), "{arguments:?}");
    }
    for (message, arguments) in [
        ("no relation `document#reader`", &["check", store, "user:anne", "reader", "document:budget"][..]),
        ("none.fga.yaml: ", &["check", "none.fga.yaml", "user:anne", "reader", "document:budget"]),
        ("usage:", &["check", store]),
        ("usage:", &[]),
        ("usage:", &["test"]),
        ("unknown option --x", &["test", store, "--x"]),
        ("1 of 2 files could not be read", &["test", "none.fga.yaml", store]),
    ] {
        let (printed, status) = run(arguments);
        assert!(status == 2 && printed.contains(message), "{arguments:?}: {status} {printed}");
    }
}

/// Files with characters changed, lines taken out and others doubled: they are read or refused.
#[test]
fn broken_files_are_refused_and_nothing_else() {
    let text = text_of("example/files.fga.yaml");
    let model = text.split("model: |\n").nth(1).unwrap().split("\ntuples:").next().unwrap();
    let mut seed = 7_u64;
    let mut below = move |n: usize| {
        seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        (seed >> 33) as usize % n
    };
    let signs: Vec<char> = "\"'[]{}()|>&*!#:,-?%@\\\t\n é😀\u{feff}".chars().collect();
    let (mut read, mut refused) = (0, 0);
    for i in 0..6_000 {
        let of_model = i % 2 == 0;
        let mut chars: Vec<char> = if of_model { model } else { &text }.chars().collect();
        for _ in 0..1 + below(3) {
            let at = below(chars.len());
            match below(4) {
                0 => chars[at] = signs[below(signs.len())],
                1 => chars.insert(at, signs[below(signs.len())]),
                2 => {
                    let end = (at + below(40)).min(chars.len());
                    chars.drain(at..end);
                }
                _ => {
                    let end = (at + below(40)).min(chars.len());
                    let some: Vec<char> = chars[at..end].to_vec();
                    chars.splice(at..at, some);
                }
            }
        }
        let text: String = chars.into_iter().collect();
        let fine = if of_model { Model::parse(&text, 1).is_ok() } else { yaml::parse(&text).is_ok() };
        *(if fine { &mut read } else { &mut refused }) += 1;
    }
    assert!(read > 500 && refused > 500, "{read} {refused}");
}
