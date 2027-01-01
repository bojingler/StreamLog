//! The service as others meet it: by HTTP, with the questions of the Authorization API 1.0, and as the plug-in of the gate for agents.

use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::sync::Arc;
use streamlog_apps_common::http::{self, Response};
use streamlog_apps_common::json::Json;
use streamlog_fga::Service;
use streamlog_fga::ask::Rules;
use streamlog_fga::store::Store;

fn service(token: Option<&str>, reasons: bool) -> Service {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("example/files.fga.yaml");
    let store = Store::load(&path, false).unwrap();
    let rules = Rules::new(store.model.clone(), &store.model_file).unwrap();
    Service { store, rules, token: token.map(str::to_string), reasons }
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

fn start(token: Option<&str>, reasons: bool) -> String {
    let service = Arc::new(service(token, reasons));
    let door = service.clone();
    serve(move |request| door.refuse(request), move |request| service.respond(request))
}

/// The status, the head and the body of the answer.
fn send(address: &str, request: &str) -> (u16, String, String) {
    let mut stream = TcpStream::connect(address).unwrap();
    stream.write_all(request.as_bytes()).unwrap();
    let mut answer = String::new();
    stream.read_to_string(&mut answer).unwrap();
    let (head, body) = answer.split_once("\r\n\r\n").unwrap();
    (head.split(' ').nth(1).unwrap().parse().unwrap(), head.to_string(), body.to_string())
}

fn post(address: &str, headers: &str, body: &str) -> (u16, String, String) {
    let length = body.len();
    let head = format!("POST /access/v1/evaluation HTTP/1.1\r\nHost: {address}\r\n{headers}");
    send(address, &format!("{head}Content-Length: {length}\r\n\r\n{body}"))
}

const JSON: &str = "Content-Type: application/json\r\n";

fn question(user: &str, relation: &str, object: &str) -> String {
    let part = |name: &str| {
        let (kind, id) = name.split_once(':').unwrap();
        Json::object([("type", Json::text(kind)), ("id", Json::text(id))])
    };
    let action = Json::object([("name", Json::text(relation))]);
    Json::object([("subject", part(user)), ("action", action), ("resource", part(object))]).to_string()
}

#[test]
fn decisions_come_with_their_reason() {
    let address = start(None, true);
    let (status, head, body) = post(&address, JSON, &question("user:dora", "can_sign", "document:budget"));
    let answer = Json::parse(&body).unwrap();
    assert_eq!((status, answer.get("decision")), (200, Some(&Json::Bool(true))), "{body}");
    assert!(head.contains("Content-Type: application/json"), "{head}");
    let context = answer.get("context").unwrap();
    assert_eq!(context.text_at("reason"), Some("user:dora has `can_sign` on document:budget"));
    let Some(Json::List(steps)) = context.get("because") else { panic!("{body}") };
    assert!(
        steps.contains(&Json::text("user:dora has `signer` on document:budget (files.fga.yaml:51)")),
        "{body}"
    );

    // A no is a proper answer, too.
    let (status, _, body) = post(&address, JSON, &question("user:bob", "viewer", "document:budget"));
    let answer = Json::parse(&body).unwrap();
    assert_eq!((status, answer.get("decision")), (200, Some(&Json::Bool(false))), "{body}");
    assert!(body.contains("takes it away"), "{body}");

    // What the standard adds, and what it does not know, changes nothing.
    let more = r#"{"subject":{"type":"user","id":"anne","properties":{"department":"x"}},"action":{"name":"viewer"},"resource":{"type":"document","id":"budget"},"context":{"time":"now"},"more":1}"#;
    let (status, head, body) = post(&address, &format!("{JSON}X-Request-ID: 7-a\r\n"), more);
    assert!(status == 200 && body.starts_with(r#"{"decision":true,"#), "{body}");
    assert!(head.contains("\r\nX-Request-ID: 7-a\r\n"), "{head}");

    let address = start(None, false);
    let (status, head, body) = post(&address, JSON, &question("user:anne", "viewer", "document:budget"));
    assert_eq!((status, &body[..]), (200, r#"{"decision":true}"#));
    assert!(!head.contains("X-Request-ID"), "{head}");
}

#[test]
fn what_is_no_proper_question() {
    let address = start(Some("secret"), true);
    let token = format!("{JSON}Authorization: Bearer secret\r\n");
    let fine = question("user:anne", "viewer", "document:budget");
    assert_eq!(post(&address, &token, &fine).0, 200);
    assert_eq!(post(&address, JSON, &fine).0, 401);
    assert_eq!(post(&address, &format!("{JSON}Authorization: Bearer secret1\r\n"), &fine).0, 401);
    assert_eq!(post(&address, "Authorization: Bearer secret\r\n", &fine).0, 415);
    for wrong in [
        "",
        "[]",
        "{}",
        r#"{"subject":{"type":"user"},"action":{"name":"viewer"},"resource":{"type":"document","id":"budget"}}"#,
        r#"{"subject":{"type":"user","id":7},"action":{"name":"viewer"},"resource":{"type":"document","id":"budget"}}"#,
        r#"{"subject":{"type":"user","id":"anne"},"action":"viewer","resource":{"type":"document","id":"budget"}}"#,
        r#"{"subject":{"type":"user","id":"anne"},"subject":{"type":"user","id":"dora"},"action":{"name":"viewer"},"resource":{"type":"document","id":"budget"}}"#,
        &question("user:anne", "reader", "document:budget"),
        &question("person:anne", "viewer", "document:budget"),
        &question("user:anne", "viewer", "document:*"),
        &question("user:an ne", "viewer", "document:budget"),
        r#"{"subject":{"type":"user:x","id":"anne"},"action":{"name":"viewer"},"resource":{"type":"document","id":"budget"}}"#,
    ] {
        let (status, _, body) = post(&address, &token, wrong);
        assert!(status == 400 && body.starts_with(r#"{"error":"#), "{wrong}: {status} {body}");
    }
    assert_eq!(send(&address, "GET /health HTTP/1.1\r\n\r\n").0, 200);
    assert_eq!(send(&address, &format!("GET /access/v1/evaluation HTTP/1.1\r\n{token}\r\n")).0, 405);
    assert_eq!(send(&address, &format!("GET /else HTTP/1.1\r\n{token}\r\n")).0, 404);
}

/// Many at a time, each with an answer of its own.
#[test]
fn many_questions_at_a_time() {
    let address = start(None, true);
    std::thread::scope(|scope| {
        for t in 0..16 {
            let address = &address;
            scope.spawn(move || {
                for i in 0..25 {
                    let (user, yes) =
                        [("anne", true), ("bob", false), ("carl", false), ("dora", true)][(t + i) % 4];
                    let body =
                        post(address, JSON, &question(&format!("user:{user}"), "viewer", "document:budget"))
                            .2;
                    assert!(body.starts_with(&format!(r#"{{"decision":{yes},"#)), "{user}: {body}");
                }
            });
        }
    });
}

/// The gate for agents asks this service who may do what, as `streamlog-gate --authorize http://…` does it.
#[test]
fn the_gate_asks_it() {
    use streamlog_gate::{gate::Gate, policy::Policy, rights::Rights};
    let address = start(Some("between them"), true);
    let policy = Path::new(env!("CARGO_MANIFEST_DIR")).join("../gate/policy");
    let rights = Rights::of(&format!("http://{address}"), &policy, Some("between them".into())).unwrap();
    let gate = Gate::new(Policy::load(&policy).unwrap(), rights, None);
    let gate = serve(
        |request| streamlog_gate::refuse(None, request),
        move |request| streamlog_gate::respond(&gate, request),
    );
    let call = |agent: &str, tool: &str, path: &str| {
        let event = format!(
            r#"{{"session_id":"s","cwd":"/work","hook_event_name":"PreToolUse",{agent}"tool_name":"{tool}","tool_input":{{"file_path":"{path}"}}}}"#
        );
        let length = event.len();
        send(
            &gate,
            &format!(
                "POST /hook HTTP/1.1\r\nHost: localhost\r\n{JSON}Content-Length: {length}\r\n\r\n{event}"
            ),
        )
    };
    let explorer = r#""agent_id":"a1","agent_type":"Explore","#;
    let nothing = |(status, _, body): (u16, String, String)| assert_eq!((status, &body[..]), (200, "{}"));
    let refused = |(status, _, body): (u16, String, String)| {
        assert!(status == 200 && body.contains("has no right to this"), "{body}");
    };
    // In the model everybody of the type `agent` reads /work/a, and only `main` writes it.
    nothing(call("", "Read", "/work/a"));
    nothing(call(explorer, "Read", "/work/a"));
    nothing(call("", "Write", "/work/a"));
    refused(call(explorer, "Write", "/work/a"));
    refused(call("", "Read", "/work/b"));
    // For a tool that the gate does not know it asks about a relation that the model does not have: no answer, so no call.
    let (_, _, body) = call("", "Unknown", "/work/a");
    assert!(body.contains("did not answer as it should: status 400"), "{body}");
}
