//! The program: reads its options, loads the rules, and answers until it is ended.

use std::net::TcpListener;
use std::path::PathBuf;
use std::process::ExitCode;
use streamlog_apps_common::http;
use streamlog_gate::{gate::Gate, policy::Policy, refuse, respond, rights::Rights};

const USAGE: &str = "usage: streamlog-gate [--listen <address:port>] [--policy <directory>] [--log <directory>] [--authorize table | any | http://<host>[:<port>][/<path>]] [--check]

  --listen     where it waits for requests (127.0.0.1:7070)
  --policy     the directory with gate.kl1 and its tables (policy)
  --log        a directory for the logs of the sessions; without it a gate that starts again has forgotten what the agents have seen
  --authorize  who says who may do what: the table rights.tsv, nobody, or a service that speaks the Authorization API 1.0 (AuthZEN)
  --check      only looks whether the rules and tables are in order

environment: GATE_TOKEN             what a request has to bring as `Authorization: Bearer …`
             GATE_AUTHORIZE_TOKEN   what the gate brings to the service for authorization";

fn run() -> Result<(), String> {
    let (mut listen, mut policy, mut log, mut authorize, mut check) =
        ("127.0.0.1:7070".to_string(), PathBuf::from("policy"), None, "table".to_string(), false);
    let mut arguments = std::env::args().skip(1);
    while let Some(option) = arguments.next() {
        let mut value = || arguments.next().ok_or_else(|| format!("{option} needs a value\n\n{USAGE}"));
        match &option[..] {
            "--listen" => listen = value()?,
            "--policy" => policy = value()?.into(),
            "--log" => log = Some(PathBuf::from(value()?)),
            "--authorize" => authorize = value()?,
            "--check" => check = true,
            "--version" => {
                println!("streamlog-gate {}", env!("CARGO_PKG_VERSION"));
                return Ok(());
            }
            _ => return Err(format!("unknown option {option}\n\n{USAGE}")),
        }
    }
    let secret = |name| std::env::var(name).ok().filter(|token| !token.is_empty());
    let rights = Rights::of(&authorize, &policy, secret("GATE_AUTHORIZE_TOKEN"))?;
    let rules = Policy::load(&policy)?;
    if let Some(log) = &log {
        std::fs::create_dir_all(log).map_err(|e| format!("{}: {e}", log.display()))?;
    }
    if check {
        println!("the rules and tables are in order");
        return Ok(());
    }
    let gate = Gate::new(rules, rights, log);
    let listener = TcpListener::bind(&listen).map_err(|e| format!("{listen}: {e}"))?;
    let token = secret("GATE_TOKEN");
    if token.is_none() && http::is_open(&listener) {
        return Err(format!("others can reach {listen}, so a token is needed: set GATE_TOKEN"));
    }
    println!("listening on {}", listener.local_addr().map_err(|e| e.to_string())?);
    http::serve(
        &listener,
        move |request| refuse(token.as_deref(), request),
        move |request| respond(&gate, request),
    );
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(why) => {
            eprintln!("streamlog-gate: {why}");
            ExitCode::FAILURE
        }
    }
}
