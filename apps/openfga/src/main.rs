//! The command line.

use std::net::TcpListener;
use std::path::Path;
use std::process::ExitCode;
use std::sync::Arc;
use streamlog_apps_common::http;
use streamlog_fga::Service;
use streamlog_fga::ask::Rules;
use streamlog_fga::model::Allowed;
use streamlog_fga::store::{Store, Who};
use streamlog_fga::trial::{self, Report};

const USAGE: &str = "usage: streamlog-fga check <store> <user> <relation> <object>     may this user? yes or no
       streamlog-fga why   <store> <user> <relation> <object>     the same, with the reason or what is missing
       streamlog-fga who   <store> <relation> <object> [<type>]   who can? of a type, `user`, or sets of users, `group#member`
       streamlog-fga what  <store> <user> <relation> <type>       to which objects of this type has the user the relation?
       streamlog-fga test  <store>...                             runs the tests in the files
       streamlog-fga rules <store>                                the model as a program of StreamLog
       streamlog-fga serve <store> [--listen <address:port>] [--no-reasons]
                                                                  answers the Authorization API 1.0 (AuthZEN); 127.0.0.1:7071

  <store> is a file *.fga.yaml, or *.fga with a model alone. A user is `user:anne`, `user:*` or `group:eng#member`, an object `document:plan`.
  --allow-external-files   a store may name files outside of its folder
  status: 0 for yes, 1 for no or for tests that fail, 2 if there is no answer

environment: FGA_TOKEN   what a request to `serve` has to bring as `Authorization: Bearer …`";

fn wrong_use() -> String {
    format!("this is no proper command\n\n{USAGE}")
}

/// Whether the answer is yes.
fn run() -> Result<bool, String> {
    let (mut words, mut outside, mut reasons, mut listen) = (Vec::new(), false, true, None);
    let mut arguments = std::env::args().skip(1);
    while let Some(argument) = arguments.next() {
        match &argument[..] {
            "--allow-external-files" => outside = true,
            "--no-reasons" => reasons = false,
            "--listen" => listen = Some(arguments.next().ok_or("--listen needs an address")?),
            "--version" => {
                println!("streamlog-fga {}", env!("CARGO_PKG_VERSION"));
                return Ok(true);
            }
            "--help" => {
                println!("{USAGE}");
                return Ok(true);
            }
            option if option.starts_with("--") => return Err(format!("unknown option {option}\n\n{USAGE}")),
            _ => words.push(argument),
        }
    }
    let words: Vec<&str> = words.iter().map(String::as_str).collect();
    let [command, path, rest @ ..] = &words[..] else { return Err(wrong_use()) };
    if *command != "serve" && (listen.is_some() || !reasons) {
        return Err(wrong_use());
    }
    if *command == "test" {
        return test(&words[1..], outside);
    }
    let store = Store::load(Path::new(path), outside)?;
    if (*command, rest) == ("rules", &[]) {
        print!("{}", streamlog_fga::rules::program(&store.model));
        return Ok(true);
    }
    let rules = Rules::new(store.model.clone(), &store.model_file)?;
    let tuples = &store.tuples;
    match (*command, rest) {
        ("check", [user, relation, object]) => {
            let yes = rules.check(tuples, &Who::parse(user)?, relation, object)?;
            println!("{}", if yes { "yes" } else { "no" });
            Ok(yes)
        }
        ("why", [user, relation, object]) => {
            let why = rules.why(tuples, &Who::parse(user)?, relation, object)?;
            println!("{}: {}", if why.yes { "yes" } else { "no" }, why.answer);
            why.steps.iter().for_each(|step| println!("  {step}"));
            Ok(why.yes)
        }
        ("who", [relation, object, kinds @ ..]) if kinds.len() < 2 => {
            let kinds = match kinds {
                [kind] => vec![kind.to_string()],
                // Every type of which a tuple may name somebody.
                _ => {
                    let named = |kind: &&String| {
                        let is = |a: &Allowed| matches!(a, Allowed::One(k) | Allowed::All(k) if k == *kind);
                        store.model.relations.values().any(|relation| relation.allowed.iter().any(is))
                    };
                    store.model.kinds.iter().filter(named).cloned().collect()
                }
            };
            let mut none = true;
            for kind in &kinds {
                let (kind, by) = kind.split_once('#').map_or((&kind[..], None), |(k, by)| (k, Some(by)));
                for user in rules.who(tuples, object, relation, kind, by)? {
                    println!("{user}");
                    none = false;
                }
            }
            Ok(!none)
        }
        ("what", [user, relation, kind]) => {
            let all = rules.what(tuples, &Who::parse(user)?, relation, kind)?;
            all.iter().for_each(|object| println!("{object}"));
            Ok(!all.is_empty())
        }
        ("serve", []) => {
            let listen = listen.unwrap_or_else(|| "127.0.0.1:7071".into());
            let listener = TcpListener::bind(&listen).map_err(|e| format!("{listen}: {e}"))?;
            let token = std::env::var("FGA_TOKEN").ok().filter(|token| !token.is_empty());
            println!(
                "{} relations, {} tuples; listening on {}",
                store.model.relations.len(),
                tuples.len(),
                listener.local_addr().map_err(|e| e.to_string())?
            );
            if token.is_none() && http::is_open(&listener) {
                return Err(format!("others can reach {listen}, so a token is needed: set FGA_TOKEN"));
            }
            let service = Arc::new(Service { store, rules, token, reasons });
            let door = service.clone();
            http::serve(
                &listener,
                move |request| door.refuse(request),
                move |request| service.respond(request),
            );
            Ok(true)
        }
        _ => Err(wrong_use()),
    }
}

/// A file that cannot be read fails, and the others are tried all the same.
fn test(paths: &[&str], outside: bool) -> Result<bool, String> {
    let (mut all, mut unread) = (Report::default(), 0);
    for path in paths {
        let report = Store::load(Path::new(path), outside).and_then(|store| {
            let rules = Rules::new(store.model.clone(), &store.model_file)?;
            Ok(trial::run(&rules, &store))
        });
        match report {
            Ok(report) => {
                if paths.len() > 1 {
                    let of = report.tests;
                    println!("{path}: {}/{} tests passing", of.passed, of.all);
                }
                print!("{}", report.text);
                all.merge(report);
            }
            Err(why) => {
                println!("{why}");
                unread += 1;
            }
        }
    }
    println!("{}", all.summary());
    if unread > 0 {
        return Err(format!("{unread} of {} files could not be read or are not supported", paths.len()));
    }
    Ok(all.tests.passed == all.tests.all)
}

fn main() -> ExitCode {
    match run() {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(why) => {
            eprintln!("streamlog-fga: {why}");
            ExitCode::from(2)
        }
    }
}
