//! `streamlog mcp`: StreamLog as a workspace for an assistant, served over the Model
//! Context Protocol on standard input and output (docs/integrations/workspace-server.md, *The workspace server*;
//! ROADMAP, *Decided*, item 32).
//!
//! The files of one directory are the source: every call reads them afresh, and `define`
//! and `remove` write a file only when the whole program checks with the change. Every
//! evaluation is bounded by a budget of steps, so that what it returns is reproducible, with
//! a backstop of time; a query with more answers, or a run that paused, stays open under a
//! handle, and `next` goes on. Every call is written to a transcript a person can watch.
//!
//! The protocol is **dual-era**: the stateless revision 2026-07-28 (`server/discover`, the
//! protocol version and client capabilities in the `_meta` of every request, `resultType`
//! and `serverInfo` on every result, `ttlMs` and `cacheScope` on list results), and the
//! `initialize` handshake of 2025-11-25 and 2025-06-18 with `ping`, on the same process.
//! One JSON-RPC message per line; standard error is free for logs; the server ends when
//! standard input does.

mod define;
mod run;
mod step;
mod tools;
mod workspace;

use crate::json::Json;
use std::collections::VecDeque;
use std::io::{BufRead, Write};
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::mpsc::{Receiver, channel};
use workspace::Workspace;

/// The stateless revision, and the earlier ones whose clients open with `initialize`.
const MODERN: &str = "2026-07-28";
const LEGACY: &[&str] = &["2025-11-25", "2025-06-18"];

/// How long a client may keep the list of tools and the result of `server/discover`.
const TTL_MS: i64 = 3_600_000;

const INSTRUCTIONS: &str = "A StreamLog workspace. The files of this directory are the source: every call reads them afresh. `check`, `definitions`, `query`, `run`, `explore` and `test` evaluate a program named by its root file (the one with `main`); `define` and `remove` change a file only if the whole program then checks. Every call is bounded by a budget of steps; a query with more answers or a paused run stays open under a handle, and `next` goes on. Values are written as the program writes them; events as `streamlog run --trace` prints them.";

pub struct Options {
    pub root: PathBuf,
    /// The transcript file; `None`: none is kept.
    pub transcript: Option<PathBuf>,
}

/// A message from the client, as the reader thread hands it over.
enum Incoming {
    Message(Json),
    Malformed(String),
    End,
}

fn server_info() -> Json {
    Json::obj([
        ("name", Json::str("streamlog")),
        ("title", Json::str("StreamLog")),
        ("version", Json::str(env!("CARGO_PKG_VERSION"))),
    ])
}

fn send(message: &Json) {
    let mut out = std::io::stdout().lock();
    let _ = writeln!(out, "{}", message.to_line());
    let _ = out.flush();
}

fn reply(id: &Json, result: Json) -> Json {
    Json::obj([("jsonrpc", Json::str("2.0")), ("id", id.clone()), ("result", result)])
}

fn error(id: &Json, code: i64, message: &str, data: Option<Json>) -> Json {
    let mut e = Json::obj([("code", Json::int(code)), ("message", Json::str(message))]);
    if let Some(data) = data {
        e.set("data", data);
    }
    Json::obj([("jsonrpc", Json::str("2.0")), ("id", id.clone()), ("error", e)])
}

struct Server {
    ws: Workspace,
    /// A client has opened with `initialize`: requests without a protocol version in
    /// their `_meta` are of that era.
    legacy: bool,
    incoming: Receiver<Incoming>,
    /// Messages that arrived while a call ran, to be handled after it.
    waiting: VecDeque<Incoming>,
    ended: bool,
}

pub fn serve(options: Options) -> ExitCode {
    let root = match std::fs::canonicalize(&options.root) {
        Ok(root) if root.is_dir() => root,
        _ => {
            eprintln!("streamlog: {} is not a directory", options.root.display());
            return ExitCode::from(66);
        }
    };
    // Paths are relative to the directory, as include lines are to their files.
    if let Err(e) = std::env::set_current_dir(&root) {
        eprintln!("streamlog: {}: {e}", root.display());
        return ExitCode::from(66);
    }
    let transcript = options.transcript.map(|t| if t.is_absolute() { t } else { root.join(t) });
    let (tx, rx) = channel();
    std::thread::spawn(move || {
        for line in std::io::stdin().lock().lines() {
            let Ok(line) = line else { break };
            if line.trim().is_empty() {
                continue;
            }
            let incoming = match Json::parse(&line) {
                Ok(message) => Incoming::Message(message),
                Err(why) => Incoming::Malformed(why),
            };
            if tx.send(incoming).is_err() {
                return;
            }
        }
        let _ = tx.send(Incoming::End);
    });
    let mut server = Server {
        ws: Workspace::new(root, transcript),
        legacy: false,
        incoming: rx,
        waiting: VecDeque::new(),
        ended: false,
    };
    loop {
        let next = match server.waiting.pop_front() {
            Some(m) => m,
            None if server.ended => break,
            None => match server.incoming.recv() {
                Ok(m) => m,
                Err(_) => break,
            },
        };
        match next {
            Incoming::End => break,
            Incoming::Malformed(why) => {
                send(&error(&Json::Null, -32700, &format!("Parse error: {why}"), None))
            }
            Incoming::Message(message) => server.handle(&message),
        }
    }
    ExitCode::SUCCESS
}

impl Server {
    fn handle(&mut self, message: &Json) {
        let id = message.get("id").cloned();
        let method = message.get("method").and_then(Json::as_str).map(str::to_string);
        let params = message.get("params").cloned().unwrap_or(Json::Obj(Vec::new()));
        match (id, method) {
            // Notifications: `initialized` needs nothing, and a cancellation of a call that
            // is not running has nothing to stop.
            (None, Some(_)) => {}
            (Some(id), Some(method)) => {
                let answer = self.request(&id, &method, &params);
                if answer != Json::Null {
                    send(&answer);
                }
            }
            // A response: the server sends no requests.
            (Some(_), None) => {}
            (None, None) => send(&error(&Json::Null, -32600, "Invalid Request", None)),
        }
    }

    /// The protocol version a request carries in its `_meta`, if it carries one.
    fn version(params: &Json) -> Option<String> {
        params.get("_meta")?.get("io.modelcontextprotocol/protocolVersion")?.as_str().map(str::to_string)
    }

    /// A result of the stateless era: its type and the server's identity.
    fn modern(mut result: Json) -> Json {
        result.set("resultType", Json::str("complete"));
        result.set("_meta", Json::obj([("io.modelcontextprotocol/serverInfo", server_info())]));
        result
    }

    fn request(&mut self, id: &Json, method: &str, params: &Json) -> Json {
        let supported = || {
            let mut all = vec![Json::str(MODERN)];
            all.extend(LEGACY.iter().map(|v| Json::str(*v)));
            Json::Arr(all)
        };
        match method {
            "initialize" => {
                self.legacy = true;
                let asked = params.get("protocolVersion").and_then(Json::as_str).unwrap_or("");
                let version = if LEGACY.contains(&asked) { asked } else { LEGACY[0] };
                return reply(
                    id,
                    Json::obj([
                        ("protocolVersion", Json::str(version)),
                        (
                            "capabilities",
                            Json::obj([("tools", Json::obj([("listChanged", Json::Bool(false))]))]),
                        ),
                        ("serverInfo", server_info()),
                        ("instructions", Json::str(INSTRUCTIONS)),
                    ]),
                );
            }
            "server/discover" => {
                if let Some(v) = Self::version(params) {
                    if v != MODERN {
                        return self.unsupported(id, &v, supported());
                    }
                }
                return reply(
                    id,
                    Self::modern(Json::obj([
                        ("supportedVersions", supported()),
                        ("capabilities", Json::obj([("tools", Json::obj([]))])),
                        ("instructions", Json::str(INSTRUCTIONS)),
                        ("ttlMs", Json::int(TTL_MS)),
                        ("cacheScope", Json::str("public")),
                    ])),
                );
            }
            _ => {}
        }
        // Every other request is of one era: with a version in `_meta`, the stateless one;
        // otherwise the handshake must have come first.
        let modern = match Self::version(params) {
            Some(v) if v == MODERN => {
                let caps =
                    params.get("_meta").and_then(|m| m.get("io.modelcontextprotocol/clientCapabilities"));
                if caps.is_none() {
                    return error(
                        id,
                        -32602,
                        "Invalid params: `_meta` lacks `io.modelcontextprotocol/clientCapabilities`",
                        None,
                    );
                }
                true
            }
            Some(v) => return self.unsupported(id, &v, supported()),
            None if self.legacy => false,
            None => {
                return error(
                    id,
                    -32602,
                    "Invalid params: the request carries no `io.modelcontextprotocol/protocolVersion` in `_meta`, and no `initialize` came before it",
                    None,
                );
            }
        };
        let result = match method {
            "ping" => Json::obj([]),
            "tools/list" => {
                let mut list = Json::obj([("tools", tools::list())]);
                if modern {
                    list.set("ttlMs", Json::int(TTL_MS));
                    list.set("cacheScope", Json::str("public"));
                }
                list
            }
            "tools/call" => {
                let Some(name) = params.get("name").and_then(Json::as_str) else {
                    return error(id, -32602, "Invalid params: `name` is missing", None);
                };
                let args = params.get("arguments").cloned().unwrap_or(Json::Obj(Vec::new()));
                // While the call runs, messages are taken in: a cancellation of this call
                // stops it at its next slice; everything else waits for its turn.
                let (incoming, waiting, ended) = (&self.incoming, &mut self.waiting, &mut self.ended);
                let mut cancelled = || {
                    let mut cancel = false;
                    while let Ok(m) = incoming.try_recv() {
                        match &m {
                            Incoming::Message(msg)
                                if msg.get("method").and_then(Json::as_str)
                                    == Some("notifications/cancelled")
                                    && msg.get("params").and_then(|p| p.get("requestId")) == Some(id) =>
                            {
                                cancel = true;
                            }
                            Incoming::End => *ended = true,
                            _ => waiting.push_back(m),
                        }
                    }
                    cancel
                };
                match tools::call(&mut self.ws, name, &args, &mut cancelled) {
                    // The client cancelled the call: it gets no response (MCP, cancellation).
                    Ok(out) if out.cancelled => return Json::Null,
                    Ok(out) => Json::obj([
                        (
                            "content",
                            Json::Arr(vec![Json::obj([
                                ("type", Json::str("text")),
                                ("text", Json::str(out.text)),
                            ])]),
                        ),
                        ("structuredContent", out.data),
                        ("isError", Json::Bool(out.error)),
                    ]),
                    Err(why) => return error(id, -32602, &why, None),
                }
            }
            _ => return error(id, -32601, &format!("Method not found: {method}"), None),
        };
        reply(id, if modern { Self::modern(result) } else { result })
    }

    fn unsupported(&self, id: &Json, requested: &str, supported: Json) -> Json {
        error(
            id,
            -32022,
            &format!("Unsupported protocol version: {requested}"),
            Some(Json::obj([("supported", supported), ("requested", Json::str(requested))])),
        )
    }
}
