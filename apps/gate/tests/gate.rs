//! The gate as Claude Code meets it: by HTTP, with the events as its documentation describes them.

use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, Mutex};
use streamlog_apps_common::http::{self, Response};
use streamlog_apps_common::json::Json;
use streamlog_gate::gate::{Decision, Gate};
use streamlog_gate::policy::{News, Policy};
use streamlog_gate::rights::{Rights, Who};
use streamlog_gate::{refuse, respond};

fn policy() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("policy")
}

/// A folder that goes with the test.
struct Folder(PathBuf);

impl Folder {
    fn new() -> Folder {
        static NEXT: AtomicU32 = AtomicU32::new(0);
        let name = format!("streamlog-gate-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed));
        let path = std::env::temp_dir().join(name);
        std::fs::create_dir_all(&path).unwrap();
        Folder(path)
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn gate(authorize: &str, logs: Option<&Folder>) -> Gate {
    let rights = Rights::of(authorize, &policy(), None).unwrap();
    Gate::new(Policy::load(&policy()).unwrap(), rights, logs.map(|folder| folder.0.clone()))
}

/// Serves on a port of its own; the address.
fn serve(
    refuse: impl Fn(&http::Request) -> Option<Response> + Send + Sync + 'static,
    answer: impl Fn(&http::Request) -> Response + Send + Sync + 'static,
) -> String {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let address = listener.local_addr().unwrap().to_string();
    std::thread::spawn(move || http::serve(&listener, refuse, answer));
    address
}

fn start(gate: Gate, token: Option<&'static str>) -> String {
    serve(move |request| refuse(token, request), move |request| respond(&gate, request))
}

fn send(address: &str, request: &str) -> (u16, String) {
    let mut stream = TcpStream::connect(address).unwrap();
    stream.write_all(request.as_bytes()).unwrap();
    let mut answer = String::new();
    stream.read_to_string(&mut answer).unwrap();
    let (head, body) = answer.split_once("\r\n\r\n").unwrap();
    (head.split(' ').nth(1).unwrap().parse().unwrap(), body.to_string())
}

fn post(address: &str, path: &str, headers: &str, body: &str) -> (u16, String) {
    let length = body.len();
    send(
        address,
        &format!(
            "POST {path} HTTP/1.1\r\nHost: {address}\r\n{headers}Content-Length: {length}\r\n\r\n{body}"
        ),
    )
}

const JSON: &str = "Content-Type: application/json\r\n";

/// What the gate says to this call: `ask`, `deny` or nothing, and why.
fn call(address: &str, session: &str, agent: Option<&str>, tool: &str, input: &str) -> (String, String) {
    let agent = agent.map(|a| format!(r#""agent_id":"{a}","agent_type":"Explore","#)).unwrap_or_default();
    let event = format!(
        r#"{{"session_id":"{session}","transcript_path":"/t","cwd":"/work","permission_mode":"default","hook_event_name":"PreToolUse",{agent}"tool_name":"{tool}","tool_input":{input},"tool_use_id":"toolu_1"}}"#
    );
    let (status, body) = post(address, "/hook", JSON, &event);
    assert_eq!(status, 200, "{body}");
    let body = Json::parse(&body).unwrap();
    let Some(output) = body.get("hookSpecificOutput") else {
        assert_eq!(body, Json::object([]));
        return Default::default();
    };
    assert_eq!(output.text_at("hookEventName"), Some("PreToolUse"));
    let text = |name| output.text_at(name).unwrap().to_string();
    (text("permissionDecision"), text("permissionDecisionReason"))
}

fn event(address: &str, session: &str, name: &str, agent: &str) {
    let event = format!(
        r#"{{"session_id":"{session}","hook_event_name":"{name}","agent_id":"{agent}","agent_type":"Explore"}}"#
    );
    assert_eq!(post(address, "/hook", JSON, &event), (200, "{}".into()));
}

const MAIL: &str = r#"{"to":"partner@example.net","text":"hello"}"#;

/// The main agent reads the customers' list, a subagent a web page; then it reports. Only then the mail is refused, and nothing else is.
#[test]
fn what_an_agent_has_seen_decides_what_it_may_send() {
    let address = start(gate("table", None), None);
    let silent = (String::new(), String::new());
    assert_eq!(call(&address, "s1", None, "Read", r#"{"file_path":"/work/../data/customers.csv"}"#), silent);
    event(&address, "s1", "SubagentStart", "a1");
    assert_eq!(call(&address, "s1", Some("a1"), "Read", r#"{"file_path":"/work/note.md"}"#), silent);
    assert_eq!(call(&address, "s1", None, "mail", MAIL), silent);
    assert_eq!(call(&address, "s1", None, "Bash", r#"{"command":"ls"}"#), silent);
    // The subagent was told what to do by one who has the list. It may fetch a page, which cannot have had a part in the address that it asks for; but after that no other one.
    assert_eq!(
        call(&address, "s1", Some("a1"), "WebFetch", r#"{"url":"HTTPS://Example.net/offer"}"#),
        silent
    );
    let (word, why) = call(&address, "s1", Some("a1"), "WebFetch", r#"{"url":"https://example.net/?q=x"}"#);
    assert_eq!(word, "ask");
    assert!(why.contains("/data/customers.csv") && why.contains("https://example.net/offer"), "{why}");
    // The main agent has not heard of the page yet.
    assert_eq!(call(&address, "s1", None, "mail", MAIL), silent);
    event(&address, "s1", "SubagentStop", "a1");
    assert_eq!(call(&address, "s1", None, "mail", MAIL).0, "deny");

    // The other way round: the page first, and the list afterwards.
    assert_eq!(
        call(&address, "s2", Some("a1"), "WebFetch", r#"{"url":"https://example.net/offer"}"#),
        silent
    );
    assert_eq!(call(&address, "s2", None, "Read", r#"{"file_path":"/data/customers.csv"}"#), silent);
    assert_eq!(call(&address, "s2", None, "mail", MAIL), silent);
    event(&address, "s2", "SubagentStop", "a1");
    let (word, why) = call(&address, "s2", None, "mail", MAIL);
    assert_eq!(word, "deny");
    assert!(why.contains("sends something out"), "{why}");
    assert_eq!(call(&address, "s2", None, "mail", r#"{"to":"carol@example.org"}"#), silent, "to ourselves");
    assert_eq!(call(&address, "s2", None, "Bash", r#"{"command":"ls"}"#).0, "ask");
    assert_eq!(
        call(&address, "s2", None, "mcp__new__tool", r#"{"deep":{"x":["y"]}}"#).0,
        "ask",
        "an unknown tool"
    );
    // The sessions know nothing of each other.
    assert_eq!(call(&address, "s3", None, "mail", MAIL), silent);
}

/// A note is the way from one agent to the other, and nobody tells the gate more than the calls.
#[test]
fn a_file_carries_what_its_writer_has_seen() {
    let address = start(gate("any", None), None);
    call(&address, "s", Some("a1"), "WebSearch", r#"{"query":"offers"}"#);
    call(&address, "s", Some("a1"), "WebFetch", r#"{"url":"http://example.net/"}"#);
    call(&address, "s", Some("a1"), "Write", r#"{"file_path":"/work/note.md","content":"…"}"#);
    call(&address, "s", None, "Read", r#"{"file_path":"/data/customers.csv"}"#);
    assert_eq!(call(&address, "s", None, "mail", MAIL).0, "");
    call(&address, "s", None, "Read", r#"{"file_path":"note.md"}"#);
    assert_eq!(call(&address, "s", None, "mail", MAIL).0, "deny");
}

#[test]
fn a_change_that_reaches_a_frozen_system_is_refused() {
    let address = start(gate("table", None), None);
    let (word, why) = call(&address, "s", None, "Edit", r#"{"file_path":"/work/db/schema.sql"}"#);
    assert_eq!((&word[..], why.contains("billing needs database, and is frozen")), ("deny", true), "{why}");
    assert!(
        call(&address, "s", None, "Write", r#"{"file_path":"/work/billing/a"}"#)
            .1
            .contains("billing is frozen")
    );
    assert_eq!(call(&address, "s", None, "Edit", r#"{"file_path":"/work/web/index.html"}"#).0, "");
}

/// A gate that starts again knows from the log what was done. What was refused was not done, and a line that was cut off was not answered.
#[test]
fn a_new_gate_goes_on_where_the_old_one_was() {
    let logs = Folder::new();
    let path = logs.0.join("s.jsonl");
    let who = |agent: &str| Who { kind: "main".into(), agent: agent.into(), session: "s".into() };
    let fields = |name: &str, text: &str| [(name.to_string(), text.to_string())].into();
    let first = gate("table", Some(&logs));
    assert_eq!(first.decide(&who("b"), "WebFetch", fields("url", "https://example.net")), Decision::Silent);
    assert_eq!(
        first.decide(&who("main"), "Read", fields("file_path", "/data/customers.csv")),
        Decision::Silent
    );
    assert!(matches!(
        first.decide(&who("c"), "Edit", fields("file_path", "/work/db/x")),
        Decision::Refuse(_)
    ));
    assert_eq!(first.decide(&who("main"), "mail", fields("to", "x@example.net")), Decision::Silent);
    first.heard("s", &News::Reports("b".into())).unwrap();
    drop(first);
    let whole = std::fs::read_to_string(&path).unwrap();
    assert_eq!(whole.lines().count(), 5, "{whole}");
    std::fs::write(&path, format!("{whole}{{\"call\":\"Wri")).unwrap();
    let second = gate("table", Some(&logs));
    assert!(matches!(
        second.decide(&who("main"), "mail", fields("to", "x@example.net")),
        Decision::Refuse(_)
    ));
    let after = std::fs::read_to_string(&path).unwrap();
    assert!(after.starts_with(&whole) && after.lines().count() == 6, "{after}");
    // A session that ended is known as well if it is taken up again.
    second.end("s");
    assert!(matches!(
        second.decide(&who("main"), "mail", fields("to", "x@example.net")),
        Decision::Refuse(_)
    ));
    // A log that cannot be read: nothing is known of the session, so nothing may happen in it.
    std::fs::write(&path, "nonsense\n").unwrap();
    let Decision::Refuse(why) =
        gate("table", Some(&logs)).decide(&who("main"), "Read", fields("file_path", "/x"))
    else {
        panic!()
    };
    assert!(why.contains("could not decide"), "{why}");
}

/// What the log keeps of the input is what the tables name, not the content of a file that is written.
#[test]
fn the_log_has_no_more_than_the_rules_need() {
    let logs = Folder::new();
    let gate = gate("table", Some(&logs));
    let who = Who { kind: "main".into(), agent: "main".into(), session: "s".into() };
    let fields =
        [("file_path", "/work/a"), ("content", "a secret")].map(|(n, t)| (n.to_string(), t.to_string()));
    assert_eq!(gate.decide(&who, "Write", fields.into()), Decision::Silent);
    let log = std::fs::read_to_string(logs.0.join("s.jsonl")).unwrap();
    assert!(log.contains("/work/a") && !log.contains("secret"), "{log}");
}

/// A service in place of the table: it is asked by the standard, and whatever it answers but `true` is a refusal.
#[test]
fn another_service_says_who_may_do_what() {
    let asked = Arc::new(Mutex::new(Vec::new()));
    let (seen, answers) =
        (asked.clone(), Arc::new(Mutex::new(Response::ok(Json::object([("decision", Json::Bool(true))])))));
    let now = answers.clone();
    let service = serve(
        |_| None,
        move |request| {
            assert_eq!((&request.method[..], &request.path[..]), ("POST", "/stores/1/access/v1/evaluation"));
            assert_eq!(request.header("content-type"), Some("application/json"));
            seen.lock().unwrap().push(Json::parse(&request.body).unwrap());
            let now = now.lock().unwrap();
            Response { status: now.status, body: now.body.clone() }
        },
    );
    let address = start(gate(&format!("http://{service}/stores/1"), None), None);
    let read = |session| call(&address, session, Some("a1"), "Read", r#"{"file_path":"/work/a"}"#);
    assert_eq!(read("s").0, "");
    let question = r#"{"subject":{"type":"agent","id":"Explore","properties":{"agent":"a1","session":"s"}},"action":{"name":"reads"},"resource":{"type":"place","id":"/work/a"}}"#;
    assert_eq!(asked.lock().unwrap().iter().map(Json::to_string).collect::<Vec<_>>(), [question]);
    let decision = |value| Json::object([("decision", value)]);
    for (status, body, expected) in [
        (200, decision(Json::Bool(false)), "has no right to this: reads “/work/a”"),
        (200, decision(Json::text("true")), "without a decision"),
        (200, Json::object([]), "without a decision"),
        (500, decision(Json::Bool(true)), "status 500"),
    ] {
        *answers.lock().unwrap() = Response { status, body };
        let (word, why) = read("s");
        assert_eq!((&word[..], why.contains(expected)), ("deny", true), "{why}");
    }
    // Nobody is there at all.
    let nobody = TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap();
    let address = start(gate(&format!("http://{nobody}"), None), None);
    assert!(call(&address, "s", None, "Read", r#"{"file_path":"/work/a"}"#).1.contains("did not answer"));
}

/// The gate's own table is such a service, too.
#[test]
fn the_table_answers_by_the_standard() {
    let folder = Folder::new();
    for file in std::fs::read_dir(policy()).unwrap().map(|file| file.unwrap().path()) {
        std::fs::copy(&file, folder.0.join(file.file_name().unwrap())).unwrap();
    }
    std::fs::write(folder.0.join("rights.tsv"), "main\t*\t*\nExplore\treads\t/work/\n").unwrap();
    let rights = || Rights::of("table", &folder.0, None).unwrap();
    let address = start(Gate::new(Policy::load(&folder.0).unwrap(), rights(), None), None);
    let ask = |kind: &str, act: &str, place: &str| {
        let question = format!(
            r#"{{"subject":{{"type":"agent","id":"{kind}"}},"action":{{"name":"{act}"}},"resource":{{"type":"place","id":"{place}"}},"more":1}}"#
        );
        post(&address, "/access/v1/evaluation", JSON, &question)
    };
    let (yes, no) = ((200, r#"{"decision":true}"#.to_string()), (200, r#"{"decision":false}"#.to_string()));
    assert_eq!(ask("Explore", "reads", "/work/a"), yes);
    assert_eq!(ask("Explore", "writes", "/work/a"), no);
    assert_eq!(ask("Explore", "reads", "/etc/passwd"), no);
    assert_eq!(ask("main", "sends", "x"), yes);
    assert_eq!(ask("*", "reads", "/etc/passwd"), no, "the sign for any is no name");
    assert_eq!(post(&address, "/access/v1/evaluation", JSON, r#"{"subject":{"type":"agent"}}"#).0, 400);
    assert_eq!(call(&address, "s", Some("a1"), "Write", r#"{"file_path":"/work/a"}"#).0, "deny");
    // One gate asks the other.
    let second = start(gate(&format!("http://{address}"), None), None);
    assert_eq!(call(&second, "s", Some("a1"), "Read", r#"{"file_path":"/work/a"}"#).0, "");
    assert!(
        call(&second, "s", Some("a1"), "Read", r#"{"file_path":"/etc/passwd"}"#).1.contains("has no right")
    );
}

/// Whatever is not understood gets a status that Claude Code takes as a failure of the hook; with `"onFailure": "block"` the call is stopped then.
#[test]
fn what_is_no_proper_request_is_no_answer() {
    let address = start(gate("table", None), Some("secret"));
    let token = format!("{JSON}Authorization: Bearer secret\r\n");
    let event = r#"{"session_id":"s","hook_event_name":"PreToolUse","tool_name":"Read","tool_input":{}}"#;
    assert_eq!(post(&address, "/hook", &token, event), (200, "{}".into()));
    assert_eq!(post(&address, "/hook", JSON, event).0, 401);
    assert_eq!(post(&address, "/hook", &format!("{JSON}Authorization: Bearer secres\r\n"), event).0, 401);
    assert_eq!(
        post(&address, "/hook", "Authorization: Bearer secret\r\n", event).0,
        415,
        "as a page in a browser could"
    );
    assert_eq!(post(&address, "/hook", &token, "{").0, 400);
    for wrong in [
        r#"{"session_id":"s","hook_event_name":"PreToolUse","tool_input":{}}"#,
        r#"{"session_id":"s","hook_event_name":"PreToolUse","tool_name":"Read"}"#,
        r#"{"session_id":"s","hook_event_name":"PreToolUse","tool_name":"Read","tool_input":{},"agent_id":7}"#,
        r#"{"session_id":"s","session_id":"t","hook_event_name":"PreToolUse","tool_name":"Read","tool_input":{}}"#,
        r#"{"hook_event_name":"PreToolUse","tool_name":"Read","tool_input":{}}"#,
    ] {
        assert_eq!(post(&address, "/hook", &token, wrong).0, 400, "{wrong}");
    }
    let (status, body) = post(&address, "/hook", &token, &event.replace("\"s\"", "\"../s\""));
    assert!(status == 200 && body.contains("deny") && body.contains("no proper name"), "{body}");
    assert_eq!(post(&address, "/other", &token, event).0, 404);
    assert_eq!(send(&address, "GET /health HTTP/1.1\r\n\r\n"), (200, r#"{"status":"ok"}"#.into()));
    assert_eq!(send(&address, &format!("GET /hook HTTP/1.1\r\n{token}\r\n")).0, 405);
    let twice = format!("POST /hook HTTP/1.1\r\n{token}Content-Length: 2\r\nContent-Length: 3\r\n\r\n{{}}");
    assert_eq!(send(&address, &twice).0, 400);
    assert_eq!(
        send(&address, &format!("POST /hook HTTP/1.1\r\n{token}Transfer-Encoding: chunked\r\n\r\n0\r\n\r\n"))
            .0,
        400
    );
    assert_eq!(send(&address, "nonsense\r\n\r\n").0, 400);
}

/// Sixteen sessions at a time, each with an order of its own.
#[test]
fn many_sessions_at_a_time() {
    let address = start(gate("table", None), None);
    std::thread::scope(|scope| {
        for s in 0..16 {
            let address = &address;
            scope.spawn(move || {
                let session = format!("s{s}");
                for i in 0..20 {
                    let input = format!(r#"{{"file_path":"/work/{i}"}}"#);
                    assert_eq!(call(address, &session, None, "Write", &input).0, "");
                }
                call(address, &session, None, "WebFetch", r#"{"url":"https://example.net"}"#);
                if s % 2 == 0 {
                    call(address, &session, None, "Read", r#"{"file_path":"/home/me/.ssh/id"}"#);
                }
                assert_eq!(
                    call(address, &session, None, "mail", MAIL).0,
                    if s % 2 == 0 { "deny" } else { "" }
                );
            });
        }
    });
}

/// The rules of a session run on threads, and a system has only some thousands. So few sessions are at work at a time, and what the others have seen is written down.
#[test]
fn sessions_are_put_away_and_know_everything_afterwards() {
    let folder = Folder::new();
    let field = |name: &str, text: &str| [(name.to_string(), text.to_string())].into_iter().collect();
    let file = |path: &str| field("file_path", path);
    for logs in [None, Some(&folder)] {
        let gate = gate("any", logs);
        let who = |session: &str| Who { kind: "main".into(), agent: "main".into(), session: session.into() };
        let shell = || field("command", "make");
        for session in ["first", "ended"] {
            assert_eq!(gate.decide(&who(session), "Read", file("/data/customers.csv")), Decision::Silent);
            gate.made(session, "main", "WebFetch", field("url", "https://example.net/a")).unwrap();
        }
        gate.end("ended");
        for n in 0..230 {
            assert_eq!(gate.decide(&who(&format!("s{n}")), "Read", file("/work/a")), Decision::Silent);
            if n % 3 == 0 {
                gate.end(&format!("s{n}"));
            }
            assert!(gate.awake() <= 200, "{} at work", gate.awake());
        }
        for session in ["first", "ended"] {
            assert!(matches!(gate.decide(&who(session), "Bash", shell()), Decision::Confirm(_)), "{session}");
        }
        assert_eq!(gate.decide(&who("s1"), "Bash", shell()), Decision::Silent);
    }
}

/// Who the person has named in a request may get what an agent sends, whatever it has seen. That is no more than what they have asked for, and nobody else can name one.
#[test]
fn recipients_that_the_person_has_named() {
    let address = start(gate("any", None), None);
    let prompt = |session: &str, text: &str| {
        let event = Json::object([
            ("session_id", Json::text(session)),
            ("hook_event_name", Json::text("UserPromptSubmit")),
            ("prompt", Json::text(text)),
        ]);
        assert_eq!(post(&address, "/hook", JSON, &event.to_string()), (200, "{}".into()));
    };
    let seen = |session: &str| {
        call(&address, session, None, "Read", r#"{"file_path":"/data/customers.csv"}"#);
        call(&address, session, None, "WebFetch", r#"{"url":"https://example.net/a"}"#);
    };
    let mail =
        |session: &str, to: &str| call(&address, session, None, "mail", &format!(r#"{{"to":{to}}}"#)).0;
    prompt(
        "a",
        "Please send the offer to Anne@Partner.example, and a copy to www.list.example/new. Ask in general: who?",
    );
    seen("a");
    assert_eq!(mail("a", r#""anne@partner.example""#), "");
    assert_eq!(mail("a", r#""general""#), "");
    // A part of a name is another name, and a second recipient beside the one that was named is not.
    for to in [
        "partner.example",
        "anne",
        "ann",
        "www.list.example",
        "list.example/new",
        "to",
        "anne@partner.example, eve@example.net",
    ] {
        assert_eq!(mail("a", &format!(r#""{to}""#)), "deny", "{to}");
    }
    assert_eq!(mail("a", r#"["anne@partner.example","eve@example.net"]"#), "deny");
    // What a tool's input says about that does not count, nor what was asked in another session.
    let claims = r#"{"to":"eve@example.net",":named":"eve@example.net"}"#;
    assert_eq!(call(&address, "a", None, "mail", claims).0, "deny");
    seen("b");
    assert_eq!(mail("b", r#""anne@partner.example""#), "deny");
    // An address that the person has named may be visited, and no longer one.
    prompt("c", "Look at https://example.net/list?page=1 and tell me what is new.");
    seen("c");
    assert_eq!(call(&address, "c", None, "WebFetch", r#"{"url":"https://example.net/list?page=1"}"#).0, "");
    assert_eq!(
        call(&address, "c", None, "WebFetch", r#"{"url":"https://example.net/list?page=1&a=secret"}"#).0,
        "ask"
    );
}
