//! Stores as files: each construct of the modeling language by itself with answers worked out by hand, the files that a store may name, and what is refused.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU32, Ordering};
use streamlog_fga::ask::Rules;
use streamlog_fga::store::{Store, Who};
use streamlog_fga::trial::{self, Count, Report};

/// A folder that goes with the test.
struct Folder(PathBuf);

impl Folder {
    fn new(files: &[(&str, &str)]) -> Folder {
        static NEXT: AtomicU32 = AtomicU32::new(0);
        let name = format!("streamlog-fga-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed));
        let folder = Folder(std::env::temp_dir().join(name));
        for (name, text) in files {
            let path = folder.0.join(name);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        folder
    }

    fn load(&self, name: &str) -> Result<Store, String> {
        Store::load(&self.0.join(name), false)
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn run(store: &Store) -> Report {
    trial::run(&Rules::new(store.model.clone(), &store.model_file).unwrap(), store)
}

const TYPES: &str = "
  type user
  type bot
  type group
    relations
      define member: [user, bot, group#member]
      define owner: [user]
  type team
  type folder
    relations
      define parent: [folder, team]
      define viewer: [user, user:*] or viewer from parent
";

/// The relations of a `doc`, the tuples, and then questions: `user relation object`, with `no` before those whose answer is no; `who` and `what` with the answers after them.
fn answers(relations: &str, tuples: &str, questions: &str) {
    let mut text = format!("model: |\n  model\n    schema 1.1\n{TYPES}\n  type doc\n    relations\n");
    relations.trim().lines().for_each(|line| text += &format!("      define {}\n", line.trim()));
    text += "tuples:\n";
    for tuple in tuples.trim().lines() {
        let [user, relation, object] = tuple.split_whitespace().collect::<Vec<_>>()[..] else {
            panic!("{tuple}")
        };
        text += &format!("  - user: '{user}'\n    relation: {relation}\n    object: '{object}'\n");
    }
    let folder = Folder::new(&[("x.fga.yaml", &text)]);
    let store = folder.load("x.fga.yaml").unwrap();
    let rules = Rules::new(store.model.clone(), "").unwrap();
    let set = |names: &[&str]| names.iter().map(|name| name.to_string()).collect::<BTreeSet<_>>();
    for question in questions.trim().lines().map(str::trim) {
        let words: Vec<&str> = question.split_whitespace().collect();
        match &words[..] {
            ["who", relation, object, kind, "=", expected @ ..] => {
                let (kind, by) = kind.split_once('#').map_or((*kind, None), |(kind, by)| (kind, Some(by)));
                let got = rules.who(&store.tuples, object, relation, kind, by);
                assert_eq!(got, Ok(set(expected)), "{question}\n{text}");
            }
            ["what", user, relation, kind, "=", expected @ ..] => {
                let got = rules.what(&store.tuples, &Who::parse(user).unwrap(), relation, kind);
                assert_eq!(got, Ok(set(expected)), "{question}\n{text}");
            }
            [no @ .., user, relation, object] if matches!(no, [] | ["no"]) => {
                let user = Who::parse(user).unwrap();
                let got = rules.check(&store.tuples, &user, relation, object);
                assert_eq!(got, Ok(no.is_empty()), "{question}\n{text}");
                let why = rules.why(&store.tuples, &user, relation, object).unwrap();
                assert_eq!((why.yes, why.steps.is_empty()), (no.is_empty(), false));
            }
            _ => panic!("{question}"),
        }
    }
}

#[test]
fn whom_a_tuple_names() {
    answers(
        "viewer: [user]",
        "user:anne viewer doc:1
         user:bob viewer doc:2",
        "user:anne viewer doc:1
         no user:anne viewer doc:2
         no bot:anne viewer doc:1
         no user:* viewer doc:1
         no user:anne viewer doc:9
         who viewer doc:1 user = user:anne
         who viewer doc:1 bot =
         what user:anne viewer doc = doc:1",
    );
}

/// A tuple for everybody is for everybody of that type, and is listed as such.
#[test]
fn everybody() {
    answers(
        "viewer: [user, user:*]",
        "user:* viewer doc:1
         user:anne viewer doc:1
         user:anne viewer doc:2",
        "user:bob viewer doc:1
         user:* viewer doc:1
         no user:* viewer doc:2
         no bot:x viewer doc:1
         no group:a#member viewer doc:1
         who viewer doc:1 user = user:* user:anne
         what user:bob viewer doc = doc:1
         what user:anne viewer doc = doc:1 doc:2",
    );
}

/// Groups in groups, and two that are in each other.
#[test]
fn groups_in_groups() {
    answers(
        "viewer: [group#member, group#owner]",
        "group:a#member viewer doc:1
         group:b#member member group:a
         group:a#member member group:b
         user:anne member group:b
         bot:x member group:a
         user:carl owner group:a
         group:c#owner viewer doc:1
         user:dora owner group:c",
        "user:anne viewer doc:1
         user:anne member group:a
         user:dora viewer doc:1
         no user:carl viewer doc:1
         group:b#member viewer doc:1
         group:b#member member group:b
         no group:c#member viewer doc:1
         who viewer doc:1 user = user:anne user:dora
         who viewer doc:1 bot = bot:x
         who viewer doc:1 group#member = group:a#member group:b#member
         who viewer doc:1 group#owner = group:c#owner
         what user:anne member group = group:a group:b
         what group:a#member viewer doc = doc:1",
    );
}

#[test]
fn or_and_but_not() {
    answers(
        "a: [user]
         b: [user]
         either: [user] or a or b
         both: a and b
         only: a but not b
         mixed: ([user] or a) but not (b and either)
         deep: (a or b) and (either but not both)",
        "user:a a doc:1
         user:b b doc:1
         user:ab a doc:1
         user:ab b doc:1
         user:c either doc:1
         user:d mixed doc:1
         user:b mixed doc:1",
        "who either doc:1 user = user:a user:ab user:b user:c
         who both doc:1 user = user:ab
         who only doc:1 user = user:a
         who mixed doc:1 user = user:a user:d
         who deep doc:1 user = user:a user:b
         user:c either doc:1
         user:ab both doc:1
         no user:a both doc:1
         user:a only doc:1
         no user:ab only doc:1
         user:d mixed doc:1
         no user:b mixed doc:1
         no user:ab mixed doc:1
         no user:ab deep doc:1
         what user:ab both doc = doc:1
         what user:b only doc =",
    );
}

/// Folders in folders, a folder in itself, and a parent of a type that has no such relation.
#[test]
fn from_the_parents() {
    answers(
        "parent: [folder, team, doc]
         viewer: viewer from parent
         member: member from parent or [user]"
            .replace("member from parent or [user]", "[user] or member from parent")
            .as_str(),
        "folder:a parent doc:1
         team:x parent doc:1
         doc:1 parent doc:2
         folder:b parent folder:a
         folder:a parent folder:b
         user:anne viewer folder:b
         user:* viewer folder:c
         folder:c parent doc:3
         user:bob member doc:1",
        "user:anne viewer doc:1
         user:anne viewer doc:2
         user:bob viewer doc:3
         no user:bob viewer doc:1
         user:bob member doc:2
         no user:bob member doc:3
         folder:b#viewer viewer doc:2
         who viewer doc:2 user = user:anne
         who viewer doc:3 user = user:*
         who viewer doc:2 folder#viewer = folder:a#viewer folder:b#viewer
         folder:a parent doc:1
         who parent doc:1 team = team:x
         what user:anne viewer doc = doc:1 doc:2 doc:3
         what user:bob viewer folder = folder:c",
    );
}

/// "Everybody but": the exceptions are not counted out, and who is an exception from an exception is named.
#[test]
fn everybody_with_exceptions() {
    answers(
        "trusted: [user]
         blocked: [user, user:*] but not trusted
         viewer: [user, user:*] but not blocked
         known: [user]
         both: viewer and known",
        "user:* viewer doc:1
         user:bob blocked doc:1
         user:carl blocked doc:1
         user:carl trusted doc:1
         user:anne known doc:1
         user:bob known doc:1
         user:* viewer doc:2
         user:* blocked doc:2
         user:dora trusted doc:2",
        "user:anne viewer doc:1
         no user:bob viewer doc:1
         user:carl viewer doc:1
         user:* viewer doc:1
         who viewer doc:1 user = user:* user:carl
         who both doc:1 user = user:anne
         who viewer doc:2 user = user:dora
         no user:anne viewer doc:2
         no user:* viewer doc:2
         what user:dora viewer doc = doc:1 doc:2",
    );
}

/// What has nothing to do with the question is not looked up. So nothing may be said about it: here `new` would seem to hold, since the parents are not known.
#[test]
fn what_was_not_asked_for() {
    answers(
        "parent: [doc]
         viewer: [user]
         new: viewer but not viewer from parent",
        "user:anne viewer doc:1
         user:anne viewer doc:2
         doc:1 parent doc:2
         doc:2 parent doc:2",
        "user:anne viewer doc:2
         no user:anne new doc:2
         user:anne new doc:1
         what user:anne new doc = doc:1
         who new doc:2 user =",
    );
}

/// Names with signs that StreamLog does not have, and two that would be one without them; and objects of whatever one may write.
#[test]
fn names_of_all_kinds() {
    answers(
        "can-view: [user]
         can_view: [user]
         can.view: [user]
         rows: [user]
         x: can-view but not can_view",
        "user:a\"b\\c can-view doc:ü|,(x)
         user:e@example.org can_view doc:ü|,(x)
         user:e@example.org can-view doc:ü|,(x)
         user:a can.view doc:https://example.org/a?b=c
         user:a rows doc:{}",
        "user:a\"b\\c can-view doc:ü|,(x)
         no user:a\"b\\c can_view doc:ü|,(x)
         user:a\"b\\c x doc:ü|,(x)
         no user:e@example.org x doc:ü|,(x)
         user:a can.view doc:https://example.org/a?b=c
         user:a rows doc:{}
         what user:a can.view doc = doc:https://example.org/a?b=c",
    );
}

/// OpenFGA gives up after 25 steps; this goes on.
#[test]
fn a_long_way() {
    let mut tuples = String::from("user:anne viewer folder:0\nfolder:150 parent doc:1\n");
    (0..150).for_each(|i| tuples += &format!("folder:{i} parent folder:{}\n", i + 1));
    answers(
        "parent: [folder]
         viewer: viewer from parent",
        &tuples,
        "user:anne viewer doc:1
         no user:bob viewer doc:1
         who viewer doc:1 user = user:anne
         what user:anne viewer doc = doc:1",
    );
}

// ------------------------------------------------------------------------------------------------ Files

const MODEL: &str = "model\n  schema 1.1\ntype user\ntype group\n  relations\n    define member: [user]\ntype doc\n  relations\n    define viewer: [user, group#member]\n";

#[test]
fn the_example_passes() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("example/files.fga.yaml");
    let report = run(&Store::load(&path, false).unwrap());
    let all = |n| Count { passed: n, all: n };
    assert_eq!(
        (report.tests, report.checks, report.objects, report.users),
        (all(2), all(10), all(2), all(1))
    );
    assert_eq!(report.text, "");
    assert_eq!(
        report.summary(),
        "Tests 2/2 passing\nChecks 10/10 passing\nListObjects 2/2 passing\nListUsers 1/1 passing"
    );
}

/// The tuples come from everywhere at the same time, and those of a test belong to it alone.
#[test]
fn a_store_in_several_files() {
    let store = "name: Several
model_file: ./model.fga
tuples:
  - {user: 'user:inline', relation: viewer, object: 'doc:1'}
tuple_file: tuples/a.yaml
tuple_files: [tuples/b.json, tuples/c.csv]
tests:
  - name: first
    tuple_file: tuples/d.yaml
    check:
      - users: [user:inline, user:yaml, user:json, user:csv, \"user:a,\\\"b\", user:test]
        object: doc:1
        context: {now: 1}
        assertions: {viewer: true}
  - description: without a name
    check:
      - {user: user:test, object: doc:1, assertions: {viewer: false}}
";
    let files = [
        ("s.fga.yaml", store),
        ("model.fga", MODEL),
        (
            "tuples/a.yaml",
            "- user: user:yaml\n  relation: viewer\n  object: doc:1\n- user: user:inline\n  relation: viewer\n  object: doc:1\n",
        ),
        ("tuples/b.json", r#"[{"user":"user:json","relation":"viewer","object":"doc:1","condition":null}]"#),
        (
            "tuples/c.csv",
            "user_type,user_id,user_relation,relation,object_type,object_id,condition_name,condition_context\nuser,csv,,viewer,doc,1,,\ngroup,g,member,viewer,doc,1,,\n\nuser,\"a,\"\"b\",,member,group,g,,\n",
        ),
        ("tuples/d.yaml", "- user: user:test\n  relation: viewer\n  object: doc:1\n"),
    ];
    let folder = Folder::new(&files);
    let store = folder.load("s.fga.yaml").unwrap();
    assert_eq!((&store.name[..], &store.model_file[..], store.tuples.len()), ("Several", "model.fga", 6));
    let report = run(&store);
    assert_eq!((report.text.as_str(), report.tests.all, report.checks.all), ("", 2, 7));

    let rules = Rules::new(store.model.clone(), &store.model_file).unwrap();
    let why = |user| rules.why(&store.tuples, &Who::parse(user).unwrap(), "viewer", "doc:1").unwrap();
    assert_eq!(why("user:json").steps[0], "user:json has `viewer` on doc:1 (b.json, tuple 1)");
    assert_eq!(why("user:a,\"b").steps[0], "user:a,\"b has `member` on group:g (c.csv:5)");
}

/// What comes out otherwise than expected is told with its line, and an error is no answer.
#[test]
fn tests_that_fail() {
    let text = format!(
        "model: |\n  {}\ntuples:\n  - user: user:a\n    relation: viewer\n    object: doc:1\ntests:\n  - name: good\n    check:\n      - user: user:a\n        object: doc:1\n        assertions:\n          viewer: true\n  - name: bad\n    check:\n      - user: user:a\n        object: doc:1\n        assertions:\n          viewer: false\n          editor: false\n    list_objects:\n      - user: user:a\n        type: doc\n        assertions:\n          viewer: [doc:2]\n    list_users:\n      - object: doc:1\n        user_filter: [{{type: user}}]\n        assertions:\n          viewer: {{users: []}}\n",
        MODEL.replace('\n', "\n  ")
    );
    let report = run(&Folder::new(&[("s.fga.yaml", &text)]).load("s.fga.yaml").unwrap());
    let lines: Vec<&str> = report.text.lines().collect();
    assert_eq!(lines[0], "(FAILING) bad");
    for (line, what) in lines[1..].iter().zip([
        "ⅹ Check(user=user:a,relation=viewer,object=doc:1): expected=false, got=true",
        "ⅹ Check(user=user:a,relation=editor,object=doc:1): expected=false, error=the model has no relation `doc#editor`",
        "ⅹ ListObjects(user=user:a,relation=viewer,type=doc): expected=[doc:2], got=[doc:1]",
        "ⅹ ListUsers(object=doc:1,relation=viewer,user_filter=user): expected=[], got=[user:a]",
    ]) {
        assert!(line.contains(what), "{line}");
    }
    assert!(lines.len() == 5 && lines[1].contains("s.fga.yaml:28"), "{lines:#?}");
    assert_eq!(
        report.summary(),
        "Tests 1/2 passing\nChecks 1/3 passing\nListObjects 0/1 passing\nListUsers 0/1 passing"
    );
}

/// Each with a part of its message, which begins with the file and the line.
#[test]
fn what_is_refused() {
    let base = format!("model: |\n  {}", MODEL.trim_end().replace('\n', "\n  "));
    for (message, more) in [
        ("s.fga.yaml:12: `test` is not known in the store", "test: []"),
        (
            "s.fga.yaml:13: a tuple with a condition",
            "tuples:\n  - {user: 'user:a', relation: viewer, object: 'doc:1', condition: {name: x}}",
        ),
        (
            "s.fga.yaml:13: the model does not let `doc:1` be `doc#viewer`: it allows user, group#member",
            "tuples:\n  - {user: 'doc:1', relation: viewer, object: 'doc:1'}",
        ),
        ("does not let `user:*` be", "tuples:\n  - {user: 'user:*', relation: viewer, object: 'doc:1'}"),
        (
            "does not let `group:a:*` be",
            "tuples:\n  - {user: 'group:a:*', relation: viewer, object: 'doc:1'}",
        ),
        ("does not let `group:a` be", "tuples:\n  - {user: 'group:a', relation: viewer, object: 'doc:1'}"),
        (
            "the model has no relation `doc#editor`",
            "tuples:\n  - {user: 'user:a', relation: editor, object: 'doc:1'}",
        ),
        ("`doc:*` is no object", "tuples:\n  - {user: 'user:a', relation: viewer, object: 'doc:*'}"),
        ("`anne` names nobody", "tuples:\n  - {user: anne, relation: viewer, object: 'doc:1'}"),
        ("names nobody", "tuples:\n  - {user: 'group:*#member', relation: viewer, object: 'doc:1'}"),
        ("s.fga.yaml:13: `relation` is missing", "tuples:\n  - {user: 'user:a', object: 'doc:1'}"),
        ("s.fga.yaml:12: `../t.yaml` lies outside", "tuple_file: ../t.yaml"),
        ("lies outside", "tuple_file: /t.yaml"),
        ("s.fga.yaml:12: ", "tuple_file: none.yaml"),
        ("tuples are read from .yaml, .json and .csv", "tuple_file: s.txt"),
        ("t.json, tuple 1: `who` is not known", "tuple_file: t.json"),
        ("t.csv:2: a tuple with a condition", "tuple_file: t.csv"),
        ("s.fga.yaml:12: `model` and `model_file` exclude each other", "model_file: m.fga"),
        (
            "s.fga.yaml:14: `user` and `users` exclude",
            "tests:\n  - check:\n    - {user: 'user:a', users: ['user:b'], object: 'doc:1', assertions: {viewer: true}}",
        ),
        ("`object` is missing", "tests:\n  - check:\n    - {user: 'user:a', assertions: {viewer: true}}"),
        (
            "has to be true or false",
            "tests:\n  - check:\n    - {user: 'user:a', object: 'doc:1', assertions: {viewer: yes}}",
        ),
        ("`assertions` is missing", "tests:\n  - check:\n    - {user: 'user:a', object: 'doc:1'}"),
        (
            "has to have one element",
            "tests:\n  - list_users:\n    - {object: 'doc:1', user_filter: [], assertions: {}}",
        ),
        (
            "`assertion` is not known in a check",
            "tests:\n  - check:\n    - {user: 'user:a', object: 'doc:1', assertion: {}}",
        ),
    ] {
        let text = format!("{base}\n\n{more}\n");
        let folder = Folder::new(&[
            ("s.fga.yaml", &text),
            ("m.fga", MODEL),
            ("s.txt", ""),
            ("t.json", r#"[{"who":"user:a"}]"#),
            (
                "t.csv",
                "user_type,user_id,relation,object_type,object_id,condition_name\nuser,a,viewer,doc,1,x\n",
            ),
        ]);
        let Err(found) = folder.load("s.fga.yaml") else { panic!("{more}") };
        assert!(found.contains(message), "{more}\n{found}");
    }
    let folder = Folder::new(&[
        ("m.fga.yaml", "model_file: fga.mod"),
        ("j.fga.yaml", "model_file: m.json"),
        ("n.fga.yaml", "name: x"),
        (
            "o.fga.yaml",
            "model: |\n  model\n    schema 1.1\n  type user\n  type doc\n    relations\n      define a: [user with c]\n",
        ),
        ("m.fga", MODEL),
    ]);
    for (file, message) in [
        ("m.fga.yaml", "m.fga.yaml:1: only models in the modeling language"),
        ("j.fga.yaml", "only models in the modeling language"),
        ("n.fga.yaml", "`model` or `model_file` is missing"),
        ("o.fga.yaml", "o.fga.yaml:7: `user with …`: conditions are not supported"),
        ("none.fga.yaml", "none.fga.yaml: "),
    ] {
        let Err(found) = folder.load(file) else { panic!("{file}") };
        assert!(found.contains(message), "{found}");
    }
    assert!(folder.load("m.fga").unwrap().tuples.is_empty(), "a model alone is a store without tuples");
}

/// A question about something that the model does not have is no question, and not a no.
#[test]
fn questions_that_make_no_sense() {
    let store = Folder::new(&[("m.fga", MODEL)]).load("m.fga").unwrap();
    let rules = Rules::new(store.model.clone(), "").unwrap();
    for (user, relation, object) in [
        ("user:a", "editor", "doc:1"),
        ("user:a", "viewer", "user:b"),
        ("user:a", "viewer", "file:1"),
        ("person:a", "viewer", "doc:1"),
        ("group:a#owner", "viewer", "doc:1"),
        ("user:a", "viewer", "doc"),
        ("user:a", "viewer", "doc:*"),
    ] {
        let who = Who::parse(user).unwrap();
        assert!(rules.check(&store.tuples, &who, relation, object).is_err(), "{user} {relation} {object}");
        assert!(rules.why(&store.tuples, &who, relation, object).is_err());
    }
    assert!(rules.who(&store.tuples, "doc:1", "viewer", "person", None).is_err());
    assert!(rules.who(&store.tuples, "doc:1", "viewer", "group", Some("owner")).is_err());
    assert!(rules.what(&store.tuples, &Who::parse("user:a").unwrap(), "viewer", "file").is_err());
    assert_eq!(rules.check(&store.tuples, &Who::parse("user:a").unwrap(), "viewer", "doc:1"), Ok(false));
}
