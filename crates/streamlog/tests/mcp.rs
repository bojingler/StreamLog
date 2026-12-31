//! `streamlog mcp`, the workspace server, in conversation over its standard input and
//! output: both eras of the protocol, the checked writes, open queries and runs with their
//! five states, handles, cancellation, the confinement to the directory, and the transcript.

#[path = "../src/json.rs"]
#[allow(dead_code)]
mod json;

use json::Json;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

const META: &str = r#""_meta":{"io.modelcontextprotocol/protocolVersion":"2026-07-28","io.modelcontextprotocol/clientCapabilities":{}}"#;

struct Server {
    child: Child,
    stdin: ChildStdin,
    out: BufReader<ChildStdout>,
    id: i64,
}

impl Server {
    fn start(root: &Path, extra: &[&str]) -> Server {
        let mut child = Command::new(env!("CARGO_BIN_EXE_streamlog"))
            .arg("mcp")
            .arg("--root")
            .arg(root)
            .args(extra)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .expect("the server starts");
        let stdin = child.stdin.take().unwrap();
        let out = BufReader::new(child.stdout.take().unwrap());
        Server { child, stdin, out, id: 0 }
    }

    fn send(&mut self, line: &str) {
        writeln!(self.stdin, "{line}").unwrap();
        self.stdin.flush().unwrap();
    }

    fn recv(&mut self) -> Json {
        let mut line = String::new();
        self.out.read_line(&mut line).unwrap();
        assert!(line.ends_with('\n') && !line.trim().is_empty(), "the server sent `{line}`");
        Json::parse(&line).unwrap_or_else(|e| panic!("{e}: {line}"))
    }

    /// A request of the stateless era; its response.
    fn request(&mut self, method: &str, params: &str) -> Json {
        self.id += 1;
        let sep = if params.is_empty() { "" } else { "," };
        self.send(&format!(
            r#"{{"jsonrpc":"2.0","id":{},"method":"{method}","params":{{{META}{sep}{params}}}}}"#,
            self.id
        ));
        let reply = self.recv();
        assert_eq!(reply.get("id").and_then(Json::as_u64), Some(self.id as u64), "{}", reply.to_line());
        reply
    }

    /// Calls a tool; its structured result and its text.
    fn call(&mut self, tool: &str, args: &str) -> (Json, String) {
        let reply = self.request("tools/call", &format!(r#""name":"{tool}","arguments":{args}"#));
        let result = reply.get("result").unwrap_or_else(|| panic!("{}", reply.to_line())).clone();
        assert_eq!(result.get("resultType").and_then(Json::as_str), Some("complete"));
        let text = result.get("content").and_then(|c| match c {
            Json::Arr(items) => items.first()?.get("text")?.as_str().map(str::to_string),
            _ => None,
        });
        (result.get("structuredContent").cloned().unwrap(), text.unwrap_or_default())
    }
}

impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// A fresh directory with these files.
fn workspace(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("streamlog-mcp-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    for (file, text) in files {
        std::fs::write(dir.join(file), text).unwrap();
    }
    std::fs::canonicalize(&dir).unwrap()
}

const FAMILY: &str = "% A family.
:- data person = ann | bob | cid | dot.
:- ext out : ch(person).

:- table parent(-person, -person) = {(ann, bob), (bob, cid), (cid, dot)}.

:- pred ancestor(+person, -person).
ancestor(X, Y) :- parent(X, Y).
ancestor(X, Z) :- parent(X, Y), ancestor(Y, Z).

main :- once ancestor(ann, D), out ! D.
";

const COUNT: &str = ":- ext out : ch(int).
:- proc count(+int).
count(N) :- out ! N, count(N + 1).
main :- count(0).
";

/// Counts, with a thousand turns of a loop between two events: slow enough that a call is
/// still running when it is cancelled.
const SLOW: &str = ":- ext out : ch(int).
:- proc tick(+int).
tick(N) :- burn(1000), out ! N, tick(N + 1).
:- proc burn(+int).
burn(K) :- if K > 0 then burn(K - 1) else true.
main :- tick(0).
";

fn str_of<'a>(v: &'a Json, key: &str) -> &'a str {
    v.get(key).and_then(Json::as_str).unwrap_or_else(|| panic!("no `{key}` in {}", v.to_line()))
}

fn num_of(v: &Json, key: &str) -> u64 {
    v.get(key).and_then(Json::as_u64).unwrap_or_else(|| panic!("no `{key}` in {}", v.to_line()))
}

fn events(v: &Json) -> Vec<String> {
    match v.get("events") {
        Some(Json::Arr(items)) => items.iter().map(|e| e.as_str().unwrap().to_string()).collect(),
        _ => panic!("no events in {}", v.to_line()),
    }
}

#[test]
fn both_eras_of_the_protocol_are_served() {
    let root = workspace("eras", &[("family.kl1", FAMILY)]);
    let mut s = Server::start(&root, &[]);
    // 2026-07-28: discovery, a version and client capabilities on every request, and on
    // every result its type and the server; list results may be cached.
    let discover = s.request("server/discover", "");
    let result = discover.get("result").unwrap();
    assert!(result.get("supportedVersions").unwrap().to_line().contains("2026-07-28"));
    for key in ["ttlMs", "cacheScope", "resultType", "_meta", "capabilities"] {
        assert!(result.get(key).is_some(), "{key} missing: {}", result.to_line());
    }
    let list = s.request("tools/list", "");
    let result = list.get("result").unwrap();
    assert!(result.get("ttlMs").is_some() && result.get("cacheScope").is_some());
    let Some(Json::Arr(tools)) = result.get("tools") else { panic!() };
    let names: Vec<&str> = tools.iter().map(|t| str_of(t, "name")).collect();
    assert_eq!(
        names,
        [
            "check",
            "definitions",
            "define",
            "remove",
            "query",
            "explain",
            "run",
            "explore",
            "test",
            "next",
            "start",
            "offer",
            "events",
            "inspect",
            "stop",
            "ref_start",
            "ref_step",
            "ref_state"
        ]
    );
    for t in tools {
        let notes = t.get("annotations").unwrap();
        let writes = matches!(str_of(t, "name"), "define" | "remove");
        assert_eq!(notes.get("readOnlyHint").and_then(Json::as_bool), Some(!writes), "{}", t.to_line());
        assert_eq!(notes.get("destructiveHint").and_then(Json::as_bool).unwrap_or(false), writes);
    }
    let (data, _) = s.call("check", r#"{"program":"family.kl1"}"#);
    assert_eq!(data.get("ok").and_then(Json::as_bool), Some(true));
    // An unsupported version, missing capabilities, a request of neither era.
    s.send(r#"{"jsonrpc":"2.0","id":"a","method":"tools/list","params":{"_meta":{"io.modelcontextprotocol/protocolVersion":"2024-01-01","io.modelcontextprotocol/clientCapabilities":{}}}}"#);
    let e = s.recv();
    assert_eq!(e.get("error").and_then(|e| e.get("code")).map(Json::to_line).as_deref(), Some("-32022"));
    assert!(e.to_line().contains(r#""requested":"2024-01-01""#));
    s.send(r#"{"jsonrpc":"2.0","id":"b","method":"tools/list","params":{"_meta":{"io.modelcontextprotocol/protocolVersion":"2026-07-28"}}}"#);
    assert!(s.recv().to_line().contains("-32602"));
    s.send(r#"{"jsonrpc":"2.0","id":"c","method":"tools/list","params":{}}"#);
    assert!(s.recv().to_line().contains("-32602"));
    s.send(r#"{"jsonrpc":"2.0","id":"d","method":"resources/list","params":{}}"#);
    let e = s.recv();
    assert!(e.to_line().contains("-32602") || e.to_line().contains("-32601"), "{}", e.to_line());
    s.send("not json");
    assert!(s.recv().to_line().contains("-32700"));
    let unknown = s.request("tools/call", r#""name":"nope","arguments":{}"#);
    assert!(unknown.to_line().contains("-32602") && unknown.to_line().contains("Unknown tool"));
    drop(s);
    // 2025-11-25 and 2025-06-18: the handshake, then plain requests, and `ping`.
    let mut s = Server::start(&root, &[]);
    s.send(r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-06-18","capabilities":{},"clientInfo":{"name":"t","version":"0"}}}"#);
    let init = s.recv();
    assert_eq!(str_of(init.get("result").unwrap(), "protocolVersion"), "2025-06-18");
    assert!(init.get("result").unwrap().get("serverInfo").is_some());
    s.send(r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#);
    s.send(r#"{"jsonrpc":"2.0","id":2,"method":"ping"}"#);
    assert_eq!(s.recv().to_line(), r#"{"jsonrpc":"2.0","id":2,"result":{}}"#);
    s.send(r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"query","arguments":{"program":"family.kl1","query":"ancestor(ann, Y)"}}}"#);
    let reply = s.recv();
    assert!(reply.to_line().contains("Y = bob\\nY = cid\\nY = dot"), "{}", reply.to_line());
    assert!(reply.get("result").unwrap().get("resultType").is_none(), "a legacy result has no resultType");
    // A version it does not know is answered with the latest of the handshake.
    let mut s = Server::start(&root, &[]);
    s.send(r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2030-01-01","capabilities":{}}}"#);
    assert_eq!(str_of(s.recv().get("result").unwrap(), "protocolVersion"), "2025-11-25");
}

#[test]
fn define_and_remove_write_only_a_program_that_checks() {
    let root = workspace("define", &[("family.kl1", FAMILY)]);
    let file = root.join("family.kl1");
    let mut s = Server::start(&root, &[]);
    // A new predicate goes before the initial process.
    let (data, text) = s.call(
        "define",
        r#"{"program":"family.kl1","text":":- pred kin(+person).\nkin(P) :- ancestor(ann, P)."}"#,
    );
    assert_eq!(data.get("written").and_then(Json::as_bool), Some(true), "{text}");
    let now = std::fs::read_to_string(&file).unwrap();
    assert!(now.find("kin(P)").unwrap() < now.find("main :-").unwrap(), "{now}");
    // Clauses alone replace the clauses and keep the declaration; a warning about the new
    // text names its line there.
    let (data, text) = s.call(
        "define",
        r#"{"program":"family.kl1","text":"ancestor(X, Y) :- parent(X, Y).\nancestor(X, Z) :- parent(X, Y), ancestor(Y, Z), Q = 1."}"#,
    );
    let Some(Json::Arr(changes)) = data.get("changes") else { panic!("{text}") };
    assert_eq!(str_of(&changes[0], "declaration"), "kept");
    assert_eq!((num_of(&changes[0], "clauses_removed"), num_of(&changes[0], "clauses_added")), (2, 2));
    assert!(text.contains("<text>:2:") && text.contains("`Q` occurs only once"), "{text}");
    // A change that breaks the program writes nothing: the file stays byte for byte.
    let before = std::fs::read(&file).unwrap();
    let (data, text) =
        s.call("define", r#"{"program":"family.kl1","text":"ancestor(X, Y) :- parent(X, Y), Y = 3."}"#);
    assert_eq!(data.get("written").and_then(Json::as_bool), Some(false));
    // At the equation it is about (docs/reference/diagnostics.md, *Diagnostics*).
    assert!(text.contains("<text>:1:33: clause 1 of ancestor"), "{text}");
    assert_eq!(std::fs::read(&file).unwrap(), before);
    // So does removing a predicate that something still calls.
    let (data, text) = s.call("remove", r#"{"program":"family.kl1","names":["ancestor"]}"#);
    assert_eq!(data.get("written").and_then(Json::as_bool), Some(false));
    assert!(text.contains("`ancestor` is not a declared pure predicate"), "{text}");
    assert_eq!(std::fs::read(&file).unwrap(), before);
    // Removing what nothing calls: the declaration and its clause go, and the file reads as
    // before the predicate was added, up to the clause changed above.
    let (data, _) = s.call("remove", r#"{"program":"family.kl1","names":["kin"]}"#);
    let Some(Json::Arr(changes)) = data.get("changes") else { panic!() };
    assert_eq!((str_of(&changes[0], "declaration"), num_of(&changes[0], "clauses_removed")), ("removed", 1));
    let now = std::fs::read_to_string(&file).unwrap();
    assert_eq!(now, FAMILY.replace("ancestor(Y, Z).", "ancestor(Y, Z), Q = 1."));
    // A name whose items are interleaved with another's cannot be replaced in one place.
    std::fs::write(
        &file,
        FAMILY
            .replace(
                "ancestor(X, Y) :- parent(X, Y).\n",
                "ancestor(X, Y) :- parent(X, Y).\n:- pred other(+person).\nother(_).\n",
            )
            .replace("main :-", "ancestor(X, X) :- parent(X, X).\nmain :-"),
    )
    .unwrap();
    let (data, text) =
        s.call("define", r#"{"program":"family.kl1","text":"ancestor(X, Y) :- parent(X, Y)."}"#);
    assert_eq!(data.get("written").and_then(Json::as_bool), Some(false));
    assert!(text.contains("interleaved"), "{text}");
}

const KIN: &str = ":- data person = ann | bob | cid | dot.
:- ext out : ch(person).
:- table parent(-person, -person) = {(ann, bob), (bob, cid), (cid, dot)}.
:- pred anc(-person, -person).
anc(X, Y) :- parent(X, Y).
anc(X, Z) :- parent(X, Y), anc(Y, Z).
main :- out ! ann.
";

#[test]
fn explain_gives_one_derivation_per_answer_within_a_budget() {
    let root = workspace("explain", &[("kin.kl1", KIN), ("family.kl1", FAMILY)]);
    let mut s = Server::start(&root, &[]);
    let (data, text) = s.call("explain", r#"{"program":"kin.kl1","query":"anc(ann, Y)","answers":2}"#);
    assert_eq!((str_of(&data, "state"), num_of(&data, "total")), ("explained", 3));
    let Some(Json::Arr(answers)) = data.get("answers") else { panic!("{}", data.to_line()) };
    assert_eq!(answers.len(), 2);
    let first = &answers[0];
    assert_eq!(first.get("answer").and_then(|a| a.get("Y")).and_then(Json::as_str), Some("bob"));
    let Some(Json::Arr(roots)) = first.get("derivation") else { panic!() };
    assert_eq!(
        (str_of(&roots[0], "atom"), str_of(&roots[0], "by"), str_of(&roots[0], "at")),
        ("anc(ann, bob)", "clause 1 of anc", "kin.kl1:5")
    );
    assert!(text.starts_with("Y = bob\nanc(ann, bob)"), "{text}");
    assert!(
        text.contains("Y = cid\n") && text.ends_with("… 1 more answers; ask for more with `answers`"),
        "{text}"
    );
    // No answer, and why.
    let (data, text) = s.call("explain", r#"{"program":"kin.kl1","query":"anc(dot, Y)"}"#);
    assert_eq!(str_of(&data, "state"), "no");
    assert_eq!(text, "no\nanc(dot, Y) matches no row of anc");
    // A budget too small to reach the fixpoint, the same every time.
    for _ in 0..2 {
        let (data, _) = s.call("explain", r#"{"program":"kin.kl1","query":"anc(ann, Y)","budget":5}"#);
        assert_eq!(str_of(&data, "state"), "budget");
    }
    // Not over GPU-eligible predicates: refused with the reason.
    let reply = s.request(
        "tools/call",
        r#""name":"explain","arguments":{"program":"family.kl1","query":"ancestor(ann, Y)"}"#,
    );
    let result = reply.get("result").unwrap();
    assert_eq!(result.get("isError").and_then(Json::as_bool), Some(true), "{}", reply.to_line());
}

/// Specification v0.12 through the server: a query, an explanation, and a run whose
/// `tabled all` reads a negated call and an aggregate.
const STRATA: &str = ":- data node = a | b | c.
:- ext out : ch(set(node)).
:- table edge(-node, -node) = {(a, b), (b, c)}.
:- pred src(-node).
src(X) :- edge(X, _).
:- pred dst(-node).
dst(Y) :- edge(_, Y).
:- pred root(-node).
root(X) :- src(X), not dst(X).
:- pred wide(-node).
wide(X) :- src(X), N = count{Y | edge(X, Y)}, N > 0.
main :- S = tabled all(X : root(X)), out ! S.
";

#[test]
fn queries_explanations_and_runs_of_negated_calls_and_aggregates() {
    let root = workspace("strata", &[("strata.kl1", STRATA)]);
    let mut s = Server::start(&root, &[]);
    let (data, text) = s.call("check", r#"{"program":"strata.kl1"}"#);
    assert_eq!(data.get("ok").and_then(Json::as_bool), Some(true), "{text}");
    let (data, text) = s.call("query", r#"{"program":"strata.kl1","query":"wide(X)"}"#);
    assert_eq!(str_of(&data, "state"), "exhausted", "{text}");
    assert_eq!(text, "X = a\nX = b\n(no further answer)");
    let (data, text) = s.call("explain", r#"{"program":"strata.kl1","query":"root(X)"}"#);
    assert_eq!((str_of(&data, "state"), num_of(&data, "total")), ("explained", 1), "{text}");
    assert!(text.contains("¬dst(a)") && text.contains("no row of dst"), "{text}");
    let (data, text) = s.call("explain", r#"{"program":"strata.kl1","query":"wide(b)"}"#);
    assert!(
        text.contains("count{Y | edge(b, Y)} = 1") && text.contains("aggregate over 1 row of edge"),
        "{text}"
    );
    assert_eq!(str_of(&data, "state"), "explained");
    for machine in ["pim", "psi"] {
        let (data, text) = s.call("run", &format!(r#"{{"program":"strata.kl1","machine":"{machine}"}}"#));
        assert_eq!((str_of(&data, "state"), num_of(&data, "status")), ("halted", 0), "{text}");
        assert_eq!(events(&data), ["out!{a}", "✓"], "{machine}: {text}");
    }
}

/// `whole` has a value of every sort in a list; `bare` is over tables, whose rows may hold the
/// empty list and no other.
const VALUES: &str = "data node = a | b
data item = item(rat, string, set(list(int)))
Ext: out : ch(list(item)), empty : ch(list(int))
table t : −node × −list(int) rows (a,nil)
pred bare : −node × −list(int)
bare(x, l) :- t(x, l) . 0
pred whole : −list(item)
whole(l) :- l = [item(1/2, \"p, q\", {[2, 1], []}), item(3, \"\", {})] . 0
P₀ = (∃l:list(item)) once whole(l) . out⟨l⟩ . (∃e:list(int)) once t(a, e) . empty⟨e⟩ . 0
";

/// §1.2 of the specification (v0.13.12): a value of a data type is written as its constructor
/// term, lists included, in traces and wherever else a value is shown.
#[test]
fn a_value_is_written_the_same_wherever_it_is_shown() {
    let root = workspace("values", &[("values.sl", VALUES)]);
    let cli = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_streamlog"))
            .current_dir(&root)
            .args(args)
            .stdin(Stdio::null())
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(0), "{args:?}: {}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap()
    };
    let whole = "cons(item(1/2,\"p, q\",{nil,cons(2,cons(1,nil))}),cons(item(3,\"\",{}),nil))";
    let trace = format!("out!{whole}\nempty!nil\n✓\n");
    assert_eq!(cli(&["run", "values.sl", "--trace"]), trace);
    assert_eq!(cli(&["ref", "run", "values.sl", "--trace"]), trace);
    assert_eq!(cli(&["query", "values.sl", "whole(l)"]), format!("l = {whole}\n"));
    assert_eq!(
        cli(&["explain", "values.sl", "bare(x, l)"]),
        "x = a, l = nil\nbare(a, nil)   clause 1 of bare, values.sl:6\n└─ t(a, nil)   table t, values.sl:4\n"
    );
    assert!(cli(&["explain", "values.sl", "bare(x, l)", "--json"]).contains(r#""l": "nil""#));
    let plan = cli(&["plan", "values.sl", "bare(x, nil)"]);
    assert!(plan.contains("select column 2 = nil") && !plan.contains('['), "{plan}");

    let mut s = Server::start(&root, &[]);
    let (data, text) = s.call("query", r#"{"program":"values.sl","query":"whole(l)"}"#);
    assert_eq!(text.lines().next(), Some(format!("l = {whole}").as_str()), "{text}");
    let Some(Json::Arr(answers)) = data.get("answers") else { panic!("{}", data.to_line()) };
    assert_eq!(str_of(answers[0].get("l").unwrap(), "value"), whole);
    let (_, text) = s.call("explain", r#"{"program":"values.sl","query":"bare(x, l)"}"#);
    assert!(text.starts_with("x = a, l = nil\nbare(a, nil) "), "{text}");
    // An atom of the query that has no row is shown with its anonymous variables.
    let (_, text) = s.call("explain", r#"{"program":"values.sl","query":"bare(b, _)"}"#);
    assert_eq!(text, "no\nbare(b, _) matches no row of bare");
}

#[test]
fn an_open_query_keeps_the_program_it_was_asked_of() {
    let root = workspace("snapshot", &[("family.kl1", FAMILY)]);
    let mut s = Server::start(&root, &[]);
    let (data, _) = s.call("query", r#"{"program":"family.kl1","query":"ancestor(ann, Y)","answers":1}"#);
    assert_eq!(str_of(&data, "state"), "open");
    let handle = str_of(&data, "handle").to_string();
    // The file changes: the open search does not see it, a new query does.
    std::fs::write(root.join("family.kl1"), FAMILY.replace("(bob, cid), (cid, dot)", "(bob, cid)")).unwrap();
    let (_, text) = s.call("next", &format!(r#"{{"handle":"{handle}"}}"#));
    assert!(text.starts_with("Y = cid\nY = dot\n"), "{text}");
    let (_, text) = s.call("query", r#"{"program":"family.kl1","query":"ancestor(ann, Y)"}"#);
    assert!(text.starts_with("Y = bob\nY = cid\n(no further answer)"), "{text}");
    // Repeats are answers too (the traversal of §3.4), and `no` says there is none.
    let (_, text) = s.call("query", r#"{"program":"family.kl1","query":"ancestor(dot, _)"}"#);
    assert_eq!(text, "no");
}

#[test]
fn a_run_ends_each_call_in_one_of_its_states() {
    let deadlock = ":- ext out : ch(int).\nmain :- new C : ch(int, 1), out ! 1, C ? X, out ! X.\n";
    let waits = ":- ext inp : ch(int).\n:- ext out : ch(int).\nmain :- inp ? X, out ! X, inp ? Y, out ! Y.\n";
    let root = workspace(
        "states",
        &[("family.kl1", FAMILY), ("count.kl1", COUNT), ("deadlock.kl1", deadlock), ("waits.kl1", waits)],
    );
    let mut s = Server::start(&root, &[]);
    for machine in ["pim", "psi"] {
        let (data, _) = s.call("run", &format!(r#"{{"program":"family.kl1","machine":"{machine}"}}"#));
        assert_eq!((str_of(&data, "state"), num_of(&data, "status")), ("halted", 0));
        assert_eq!(events(&data), ["out!bob", "✓"]);
        let (data, _) = s.call("run", &format!(r#"{{"program":"deadlock.kl1","machine":"{machine}"}}"#));
        assert_eq!((str_of(&data, "state"), num_of(&data, "status")), ("halted", 2));
        assert!(str_of(&data, "deadlock_report").contains("C"));
        // The inputs given are used up while the run waits: stopped from outside.
        let (data, _) =
            s.call("run", &format!(r#"{{"program":"waits.kl1","machine":"{machine}","inputs":["inp?5"]}}"#));
        assert_eq!((str_of(&data, "state"), num_of(&data, "status")), ("stopped from outside", 4));
        assert_eq!(events(&data), ["inp?5", "out!5"]);
        // The budget is spent: paused, without a status, and `next` goes on where it
        // stopped. On one worker the point is the same every time.
        let first =
            s.call("run", &format!(r#"{{"program":"count.kl1","machine":"{machine}","budget":40}}"#)).0;
        let again =
            s.call("run", &format!(r#"{{"program":"count.kl1","machine":"{machine}","budget":40}}"#)).0;
        assert_eq!(str_of(&first, "state"), "paused");
        assert_eq!(first.get("status"), Some(&Json::Null));
        assert_eq!(first.get("reproducible").and_then(Json::as_bool), Some(true));
        assert_eq!(events(&first), events(&again), "{machine}");
        assert_eq!(num_of(&first, "steps"), 40);
        let handle = str_of(&first, "handle").to_string();
        let (more, _) = s.call("next", &format!(r#"{{"handle":"{handle}","budget":40}}"#));
        assert_eq!(num_of(&more, "steps"), 80);
        let n = events(&first).len();
        assert_eq!(events(&more).first().map(String::as_str), Some(format!("out!{n}").as_str()), "{machine}");
        let (closed, _) = s.call("next", &format!(r#"{{"handle":"{handle}","close":true}}"#));
        assert!(str_of(&closed, "what").contains("stopped from outside"));
    }
}

#[test]
fn a_handle_closed_to_make_room_is_reported_as_stopped_from_outside() {
    let root = workspace("evict", &[("count.kl1", COUNT)]);
    let mut s = Server::start(&root, &[]);
    for i in 1..=16 {
        let (data, _) = s.call("run", r#"{"program":"count.kl1","budget":5}"#);
        assert_eq!(str_of(&data, "handle"), format!("r{i}"));
        assert_eq!(data.get("closed"), None);
    }
    let (data, text) = s.call("run", r#"{"program":"count.kl1","budget":5}"#);
    let closed = data.get("closed").unwrap_or_else(|| panic!("{text}"));
    assert_eq!(str_of(closed, "handle"), "r1");
    assert!(str_of(closed, "what").contains("stopped from outside (status 4)"), "{}", closed.to_line());
    assert!(text.contains("handle r1 was closed"));
    let gone = s.request("tools/call", r#""name":"next","arguments":{"handle":"r1"}"#);
    assert!(gone.to_line().contains("no open query or run"), "{}", gone.to_line());
    let transcript = std::fs::read_to_string(root.join(".streamlog/transcript.log")).unwrap();
    assert!(transcript.contains("stopped from outside"), "{transcript}");
}

#[test]
fn a_cancelled_call_gets_no_response_and_its_events_stay_with_the_handle() {
    let root = workspace("cancel", &[("slow.kl1", SLOW)]);
    let mut s = Server::start(&root, &[]);
    let (first, _) = s.call("run", r#"{"program":"slow.kl1","budget":20000}"#);
    let handle = str_of(&first, "handle").to_string();
    let seen = events(&first).len();
    // A `next` with a budget it will not spend in time, cancelled while it runs.
    s.send(&format!(
        r#"{{"jsonrpc":"2.0","id":"long","method":"tools/call","params":{{{META},"name":"next","arguments":{{"handle":"{handle}","budget":1000000000000}}}}}}"#
    ));
    std::thread::sleep(std::time::Duration::from_millis(300));
    s.send(r#"{"jsonrpc":"2.0","method":"notifications/cancelled","params":{"requestId":"long","reason":"test"}}"#);
    // The next response is that of the ping: none comes for the cancelled call.
    s.send(r#"{"jsonrpc":"2.0","id":"after","method":"ping","params":{"_meta":{"io.modelcontextprotocol/protocolVersion":"2026-07-28","io.modelcontextprotocol/clientCapabilities":{}}}}"#);
    let reply = s.recv();
    assert_eq!(reply.get("id").and_then(Json::as_str), Some("after"), "{}", reply.to_line());
    // The events of the cancelled call come with the next one, in order.
    let (more, _) = s.call("next", &format!(r#"{{"handle":"{handle}","budget":1}}"#));
    let got = events(&more);
    assert_eq!(got.first().map(String::as_str), Some(format!("out!{seen}").as_str()), "{}", more.to_line());
    // A budget of one transition gives at most one event: the others are the cancelled
    // call's.
    assert!(got.len() + num_of(&more, "more_events") as usize > 1, "{}", more.to_line());
    for (i, e) in got.iter().enumerate() {
        assert_eq!(e, &format!("out!{}", seen + i));
    }
    // The clock stopped the run once: from then on its pauses are not reproducible.
    assert_eq!(more.get("reproducible").and_then(Json::as_bool), Some(false));
}

#[test]
fn the_server_reads_and_writes_only_inside_its_directory() {
    let outside = workspace("outside", &[("secret.kl1", COUNT)]);
    let root = workspace(
        "inside",
        &[
            ("family.kl1", FAMILY),
            ("includes.kl1", ":- include(\"../streamlog-mcp-outside-PID/secret.kl1\").\nmain :- count(0).\n"),
        ],
    );
    let includes = std::fs::read_to_string(root.join("includes.kl1"))
        .unwrap()
        .replace("PID", &std::process::id().to_string());
    std::fs::write(root.join("includes.kl1"), includes).unwrap();
    #[cfg(unix)]
    std::os::unix::fs::symlink(outside.join("secret.kl1"), root.join("link.kl1")).unwrap();
    let mut s = Server::start(&root, &[]);
    // As a JSON string: a path on Windows holds backslashes.
    let absolute = Json::str(outside.join("secret.kl1").display().to_string()).to_line();
    let (data, text) = s.call("check", &format!(r#"{{"program":{absolute}}}"#));
    assert!(data.get("error").is_some() && text.contains("outside the directory"), "{text}");
    let (_, text) = s.call("check", r#"{"program":"includes.kl1"}"#);
    assert!(text.contains("outside the directory"), "{text}");
    #[cfg(unix)]
    {
        let (_, text) = s.call("check", r#"{"program":"link.kl1"}"#);
        assert!(text.contains("outside the directory"), "{text}");
        let (_, text) = s.call("define", r#"{"program":"link.kl1","text":"main :- count(1)."}"#);
        assert!(text.contains("outside the directory"), "{text}");
    }
    let test = s.request("tools/call", &format!(r#""name":"test","arguments":{{"files":[{absolute}]}}"#));
    assert!(test.to_line().contains("outside the directory"), "{}", test.to_line());
    assert_eq!(std::fs::read_to_string(outside.join("secret.kl1")).unwrap(), COUNT);
}

/// A table read from a file is a read like any other, whichever tool loads the program. Until `1.0.0-beta.11` it was not
/// asked for, nor was what the programs of the tool `test` include.
#[test]
fn no_table_and_no_include_leads_out_of_the_directory() {
    let outside = workspace(
        "tables-outside",
        &[("secret.tsv", "the-word\n"), ("lib.kl1", ":- pred t(-string).\nt(\"the-word\").\n")],
    );
    let root = workspace("tables-inside", &[("own.tsv", "my-word\n")]);
    let up = format!("../{}", outside.file_name().unwrap().to_str().unwrap());
    // A path on Windows holds backslashes, which a string of StreamLog escapes.
    let full = outside.join("secret.tsv").display().to_string().replace('\\', "\\\\");
    let body = ":- ext out : ch(string).\nmain :- once t(X), out ! X.\n% events: out!\"my-word\" ✓\n";
    let table = |path: &str| format!(":- table t(-string) from \"{path}\".\n{body}");
    let mut programs = vec![
        ("up.kl1", table(&format!("{up}/secret.tsv"))),
        ("full.kl1", table(&full)),
        ("include.kl1", format!(":- include(\"{up}/lib.kl1\").\n{body}")),
    ];
    if cfg!(unix) {
        programs.push(("link.kl1", table("link.tsv")));
    }
    #[cfg(unix)]
    std::os::unix::fs::symlink(outside.join("secret.tsv"), root.join("link.tsv")).unwrap();
    std::fs::write(root.join("own.kl1"), table("own.tsv")).unwrap();
    for (name, text) in &programs {
        std::fs::write(root.join(name), text).unwrap();
    }
    let mut s = Server::start(&root, &[]);
    let calls = |file: &str| {
        [
            ("check", format!(r#"{{"program":"{file}"}}"#)),
            ("definitions", format!(r#"{{"program":"{file}"}}"#)),
            ("query", format!(r#"{{"program":"{file}","query":"t(X)"}}"#)),
            ("run", format!(r#"{{"program":"{file}"}}"#)),
            ("explore", format!(r#"{{"program":"{file}"}}"#)),
            ("ref_start", format!(r#"{{"program":"{file}"}}"#)),
            ("test", format!(r#"{{"files":["{file}"]}}"#)),
            ("define", format!(r#"{{"program":"{file}","text":"main :- true."}}"#)),
        ]
    };
    for (tool, arguments) in &calls("own.kl1")[..7] {
        let (_, text) = s.call(tool, arguments);
        assert!(!text.contains("outside the directory"), "{tool}: {text}");
        if ["query", "run", "explore"].contains(tool) {
            assert!(text.contains("my-word"), "{tool}: {text}");
        }
        assert!(*tool != "test" || text.ends_with("1 of 1 files passed"), "{text}");
    }
    for (name, written) in &programs {
        for (tool, arguments) in &calls(name) {
            let (data, text) = s.call(tool, arguments);
            assert!(text.contains("outside the directory"), "{name}, {tool}: {text}");
            assert!(!format!("{text}{}", data.to_line()).contains("the-word"), "{name}, {tool}: {text}");
        }
        assert_eq!(&std::fs::read_to_string(root.join(name)).unwrap(), written, "`define` wrote nothing");
    }
}

#[test]
fn explore_and_test_say_when_they_are_not_complete() {
    let spin = ":- proc spin(+int).\nspin(X) :- spin(X).\nmain :- spin(0).\n";
    let tested = format!("{FAMILY}% events: out!bob ✓\n");
    let root = workspace("explore", &[("family.kl1", &tested), ("spin.kl1", spin), ("count.kl1", COUNT)]);
    let mut s = Server::start(&root, &[]);
    let (data, _) = s.call("explore", r#"{"program":"family.kl1"}"#);
    assert_eq!(data.get("complete").and_then(Json::as_bool), Some(true));
    assert_eq!(data.get("traces").unwrap().to_line(), r#"["out!bob ✓"]"#);
    let (data, _) = s.call("explore", r#"{"program":"spin.kl1"}"#);
    assert!(data.get("endless").is_some_and(|e| *e != Json::Null));
    let (data, text) = s.call("explore", r#"{"program":"count.kl1","max_states":50}"#);
    assert_eq!(data.get("complete").and_then(Json::as_bool), Some(false), "{text}");
    assert!(text.contains("`none` is not concluded"));
    let (data, text) = s.call("test", r#"{"files":["family.kl1"]}"#);
    assert!(text.ends_with("1 of 1 files passed"), "{text}");
    assert!(data.get("files").unwrap().to_line().contains(r#""verdict":"passed""#));
    let (data, text) = s.call("test", r#"{"files":["family.kl1"],"budget":3}"#);
    assert!(data.to_line().contains(r#""verdict":"not concluded""#), "{text}");
}

#[test]
fn every_call_is_written_to_the_transcript() {
    let root = workspace("transcript", &[("family.kl1", FAMILY)]);
    {
        let mut s = Server::start(&root, &[]);
        s.call("check", r#"{"program":"family.kl1"}"#);
        s.call("query", r#"{"program":"family.kl1","query":"ancestor(ann, Y)"}"#);
        s.call("definitions", r#"{"program":"family.kl1"}"#);
    }
    let transcript = std::fs::read_to_string(root.join(".streamlog/transcript.log")).unwrap();
    let entries: Vec<&str> = transcript.lines().filter(|l| !l.starts_with(' ')).collect();
    assert_eq!(entries.len(), 3, "{transcript}");
    assert!(entries[1].contains("query") && transcript.contains("          Y = dot"), "{transcript}");
    assert_eq!(std::fs::read_to_string(root.join(".streamlog/.gitignore")).unwrap(), "*\n");
    // Without a transcript, nothing is written.
    let quiet = workspace("quiet", &[("family.kl1", FAMILY)]);
    let mut s = Server::start(&quiet, &["--transcript", "none"]);
    s.call("check", r#"{"program":"family.kl1"}"#);
    drop(s);
    assert!(!quiet.join(".streamlog").exists());
}

#[test]
fn definitions_show_every_name_and_one_name_as_written() {
    let root = workspace("definitions", &[("family.kl1", FAMILY)]);
    let mut s = Server::start(&root, &[]);
    let (data, text) = s.call("definitions", r#"{"program":"family.kl1"}"#);
    assert!(text.contains("pred ancestor : +person × −person    (family.kl1:7)"), "{text}");
    assert!(text.contains("ext out : ch(person)"), "{text}");
    assert!(!data.to_line().contains("pair"), "the prelude is not listed: {text}");
    let (data, _) = s.call("definitions", r#"{"program":"family.kl1","name":"ancestor","expand":true}"#);
    assert_eq!(
        str_of(&data, "written"),
        ":- pred ancestor(+person, -person).\nancestor(X, Y) :- parent(X, Y).\nancestor(X, Z) :- parent(X, Y), ancestor(Y, Z)."
    );
    assert!(str_of(&data, "expanded").contains("(∃Y:person) parent(X, Y)"));
}

const ECHO: &str = ":- ext inp : ch(int).
:- ext out : ch(int).
:- proc echo(+int).
echo(N) :- inp ? X, if X > 0 then out ! X * 2, echo(N + 1) else out ! N.
main :- echo(0).
";

#[test]
fn a_live_run_waits_for_the_inputs_it_is_offered() {
    let root = workspace("live", &[("echo.kl1", ECHO)]);
    let mut s = Server::start(&root, &[]);
    for machine in ["pim", "psi"] {
        let (data, text) = s.call("start", &format!(r#"{{"program":"echo.kl1","machine":"{machine}"}}"#));
        assert_eq!(str_of(&data, "state"), "waiting", "{text}");
        assert_eq!(data.get("waiting_on").unwrap().to_line(), r#"["inp"]"#);
        assert_eq!(data.get("status"), Some(&Json::Null));
        let handle = str_of(&data, "handle").to_string();
        // An input for a channel nothing receives on is refused, and the run stays as it was.
        let refused = s.request(
            "tools/call",
            &format!(r#""name":"offer","arguments":{{"handle":"{handle}","input":"out?5"}}"#),
        );
        assert!(refused.to_line().contains("no task receives on `out`"), "{}", refused.to_line());
        let (data, _) = s.call("offer", &format!(r#"{{"handle":"{handle}","input":"inp?5"}}"#));
        assert_eq!(events(&data), ["inp?5", "out!10"], "{machine}");
        assert_eq!(str_of(&data, "state"), "waiting");
        // A waiting run does not move: `events` has nothing new.
        let (data, _) = s.call("events", &format!(r#"{{"handle":"{handle}"}}"#));
        assert!(events(&data).is_empty() && str_of(&data, "state") == "waiting");
        let (data, _) = s.call("offer", &format!(r#"{{"handle":"{handle}","input":"inp 0"}}"#));
        assert_eq!(events(&data), ["inp?0", "out!1", "✓"], "{machine}");
        assert_eq!((str_of(&data, "state"), num_of(&data, "status")), ("halted", 0));
        assert_eq!(data.get("handle"), Some(&Json::Null));
        // Stopped from outside while it waits.
        let (data, _) =
            s.call("start", &format!(r#"{{"program":"echo.kl1","machine":"{machine}","inputs":["inp?1"]}}"#));
        assert_eq!(events(&data), ["inp?1", "out!2"]);
        let handle = str_of(&data, "handle").to_string();
        // The inspector: the task waiting at its receive, and the run goes on afterwards.
        let (data, _) = s.call("inspect", &format!(r#"{{"handle":"{handle}"}}"#));
        // Each machine in its own words; both name the task as the reports do, at `inp`.
        let shown = data.to_line();
        assert!(shown.contains("task 0") && shown.contains("inp"), "{machine}: {shown}");
        let (data, _) = s.call("stop", &format!(r#"{{"handle":"{handle}"}}"#));
        assert_eq!((str_of(&data, "state"), num_of(&data, "status")), ("stopped from outside", 4));
        assert!(str_of(&data, "what").contains("waiting"), "{}", data.to_line());
        // The parallel runtime counts what a live run did (`run --counters`).
        let counted = data.get("counters").map(Json::to_line).unwrap_or_default();
        if machine == "pim" {
            assert!(
                counted.contains("transitions in") && counted.contains("outputs: out 1"),
                "{}",
                data.to_line()
            );
        } else {
            assert_eq!(data.get("counters"), Some(&Json::Null), "{}", data.to_line());
        }
    }
    // `run`, unlike `start`, ends a run whose inputs are used up.
    let (data, _) = s.call("run", r#"{"program":"echo.kl1","inputs":["inp?1"]}"#);
    assert_eq!((str_of(&data, "state"), num_of(&data, "status")), ("stopped from outside", 4));
}

#[test]
fn the_reference_machine_takes_one_named_transition_at_a_time() {
    let pass = ":- data msg = ball.\n:- ext out : ch(msg).\nmain :- new C : ch(msg, 1), (C ! ball | C ? M, out ! M).\n";
    let search = ":- ext out : ch(int).\n:- pred p(-int).\np(X) :- X = 1.\np(X) :- X = 2.\nmain :- once p(Y), out ! Y.\n";
    let root = workspace("step", &[("pass.kl1", pass), ("search.kl1", search), ("echo.kl1", ECHO)]);
    let mut s = Server::start(&root, &[]);
    let (data, _) = s.call("ref_start", r#"{"program":"pass.kl1"}"#);
    assert_eq!(data.get("well_typed").and_then(Json::as_bool), Some(true));
    let h = str_of(&data, "handle").to_string();
    let rules = |d: &Json| match d.get("taken") {
        Some(Json::Arr(t)) => {
            t.iter().map(|m| format!("{} {}", str_of(m, "task"), str_of(m, "rule"))).collect::<Vec<_>>()
        }
        _ => panic!("{}", d.to_line()),
    };
    let (data, _) = s.call("ref_step", &format!(r#"{{"handle":"{h}","count":3}}"#));
    assert_eq!(rules(&data), ["0 R-NEWC", "0 R-PAR", "0.L R-SEND"]);
    // By rule, and by task.
    let (data, _) = s.call("ref_step", &format!(r#"{{"handle":"{h}","rule":"recv"}}"#));
    assert_eq!(rules(&data), ["0.R R-RECV"]);
    let (data, _) = s.call("ref_step", &format!(r#"{{"handle":"{h}","task":"0.L"}}"#));
    assert_eq!(rules(&data), ["0.L R-END"]);
    let (data, text) = s.call("ref_step", &format!(r#"{{"handle":"{h}","task":"0.L"}}"#));
    assert!(str_of(&data, "ended").contains("there is no task 0.L"), "{text}");
    let (data, text) = s.call("ref_step", &format!(r#"{{"handle":"{h}","count":100}}"#));
    assert_eq!(rules(&data), ["0.R R-OUT", "0.R R-END", "- R-HALT"], "{text}");
    assert!(text.contains("R-OUT out!ball") && text.contains("R-HALT ✓"), "{text}");
    assert_eq!(str_of(&data, "halted"), "✓");
    // R-IN needs the value: the stepper waits for it, then takes it.
    let (data, _) = s.call("ref_start", r#"{"program":"echo.kl1"}"#);
    let h = str_of(&data, "handle").to_string();
    let (data, _) = s.call("ref_step", &format!(r#"{{"handle":"{h}","count":10}}"#));
    assert!(str_of(&data, "ended").starts_with("waiting: only inputs"), "{}", data.to_line());
    let (data, text) = s.call("ref_step", &format!(r#"{{"handle":"{h}","input":"inp?3"}}"#));
    assert!(text.starts_with("task 0 R-IN inp?3"), "{text}");
    assert_eq!(rules(&data), ["0 R-IN"]);
    // A searching task's state is validated by its traversal witness.
    let (data, _) = s.call("ref_start", r#"{"program":"search.kl1"}"#);
    let h = str_of(&data, "handle").to_string();
    let (data, text) = s.call("ref_step", &format!(r#"{{"handle":"{h}","count":3}}"#));
    assert!(text.contains("srch ("), "{text}");
    assert_eq!(data.get("well_typed").and_then(Json::as_bool), Some(true));
    let (data, _) = s.call("ref_state", &format!(r#"{{"handle":"{h}"}}"#));
    assert_eq!(data.get("well_typed").and_then(Json::as_bool), Some(true));
    // A handle of another kind is refused.
    let wrong = s.request("tools/call", &format!(r#""name":"next","arguments":{{"handle":"{h}"}}"#));
    assert!(wrong.to_line().contains("ref_step"), "{}", wrong.to_line());
}

#[test]
fn a_cancelled_exploration_gets_no_response() {
    let root = workspace("cancel-explore", &[("count.kl1", COUNT)]);
    let mut s = Server::start(&root, &[]);
    // Every state of a counter is new: the exploration would run to its bound.
    s.send(&format!(
        r#"{{"jsonrpc":"2.0","id":"long","method":"tools/call","params":{{{META},"name":"explore","arguments":{{"program":"count.kl1","max_states":1000000000,"seconds":600}}}}}}"#
    ));
    std::thread::sleep(std::time::Duration::from_millis(300));
    s.send(r#"{"jsonrpc":"2.0","method":"notifications/cancelled","params":{"requestId":"long"}}"#);
    s.send(&format!(r#"{{"jsonrpc":"2.0","id":"after","method":"ping","params":{{{META}}}}}"#));
    let reply = s.recv();
    assert_eq!(reply.get("id").and_then(Json::as_str), Some("after"), "{}", reply.to_line());
}
