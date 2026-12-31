//! `streamlog query`: pure queries asked of a program (docs/reference/queries.md, *Queries*).
//!
//! ```text
//! streamlog query <file> <query> [--answers <n>] [--max-steps <n>]
//! streamlog query <file> [--max-steps <n>]
//! ```
//!
//! With a query, every answer is printed on a line of its own as it is found,
//! `X = cons(1,nil), Y = nil`, or `yes` for a query without variables; if there is none, `no`. `--answers`
//! stops after that many. The status is 0 if there was an answer and 1 if there was none.
//!
//! Without one, the queries are read from standard input, one per line, after the prompt
//! `?- ` (shown when the input is a terminal). After each answer a line `;` asks for the
//! next one, and any other line stops: `yes`. When no further answer is found, `no`. The
//! program file is read again for every query, so that it may change between them. The
//! status is 0 at the end of the input.
//!
//! The answers come from the pure engine of the parallel runtime (`streamlog_host::Answers`),
//! in the order of the reference traversal. `--max-steps` bounds the steps of the engine for
//! each query; a query that reaches it stops with status 5.

use crate::arrivals::lines_of;
use crate::{EX_REJECTED, load_source};
use std::io::{IsTerminal, Write};
use std::process::ExitCode;
use streamlog_core::{Printer, Style, Term};
use streamlog_host::{Answers, Found, inside};

#[derive(Default)]
pub struct Options {
    pub query: Option<String>,
    pub answers: Option<usize>,
    pub max_steps: Option<u64>,
}

/// Loads the program at `path` asked `query`; on failure the diagnostics have been printed. It is loaded with
/// the query, and not read first and asked then (`streamlog_host::Program::ask`): so its initial process is not
/// looked at, which may be the very thing that somebody is working on.
fn ask(path: &str, query: &str) -> Result<Answers, ExitCode> {
    let (prog, vars) = load_source(path, Some(query), false)?;
    inside::answers(&prog, vars).map_err(|e| {
        eprintln!("streamlog: {path}: {e}");
        ExitCode::from(EX_REJECTED)
    })
}

/// An answer as a line: the values of the variables in their written form (§1.2), a list as its
/// constructor term, as a run writes it, or `yes` if the query has no variables.
pub(crate) fn shown(vars: &[String], values: &[Term]) -> String {
    if vars.is_empty() {
        return "yes".into();
    }
    let mut printer = Printer::new(Style::Unicode);
    let parts: Vec<String> =
        vars.iter().zip(values).map(|(x, v)| format!("{x} = {}", printer.term(v))).collect();
    parts.join(", ")
}

/// The next answer; [`Found::Paused`] once the query has taken `max_steps`.
fn search(asked: &mut Answers, max_steps: Option<u64>) -> Found {
    asked.search(max_steps.map_or(u64::MAX, |max| max.saturating_sub(asked.steps())))
}

fn limit_reached(max: Option<u64>) -> ExitCode {
    eprintln!(
        "streamlog: resource stop: the query took {} steps without a further answer (--max-steps)",
        max.unwrap_or_default()
    );
    ExitCode::from(5)
}

pub fn query(path: &str, options: &Options) -> ExitCode {
    match &options.query {
        Some(q) => once(path, q, options),
        None => prompt(path, options),
    }
}

/// `streamlog query <file> <query>`: every answer, or as many as `--answers` says.
fn once(path: &str, query: &str, options: &Options) -> ExitCode {
    let mut asked = match ask(path, query) {
        Ok(asked) => asked,
        Err(code) => return code,
    };
    let mut found = 0;
    while options.answers.is_none_or(|n| found < n) {
        match search(&mut asked, options.max_steps) {
            Found::Answer(answer) => {
                found += 1;
                println!("{answer}");
            }
            Found::End => break,
            _ => return limit_reached(options.max_steps),
        }
    }
    if found == 0 {
        println!("no");
        return ExitCode::from(1);
    }
    ExitCode::SUCCESS
}

/// `streamlog query <file>`: queries from standard input, the answers one at a time.
fn prompt(path: &str, options: &Options) -> ExitCode {
    let terminal = std::io::stdin().is_terminal();
    let mut lines = lines_of(std::io::stdin().lock());
    let mut out = std::io::stdout();
    loop {
        if terminal {
            print!("?- ");
            let _ = out.flush();
        }
        let line = match lines.next() {
            Some(Ok(line)) => line,
            Some(Err(why)) => {
                eprintln!("streamlog: query ignored: {why}");
                continue;
            }
            None => return ExitCode::SUCCESS,
        };
        if line.trim().is_empty() {
            continue;
        }
        let Ok(mut asked) = ask(path, line.trim()) else { continue };
        loop {
            match search(&mut asked, options.max_steps) {
                Found::Answer(answer) => {
                    if !asked.more() {
                        // The search has no alternative left: this was the last answer.
                        println!("{answer}");
                        if answer.iter().len() > 0 {
                            println!("yes");
                        }
                        break;
                    }
                    // In a terminal the `;` that asks for more is typed after the answer.
                    if terminal {
                        print!("{answer} ");
                        let _ = out.flush();
                    } else {
                        println!("{answer}");
                    }
                    match lines.next() {
                        Some(Ok(reply)) if reply.trim() == ";" => {}
                        Some(_) => {
                            println!("yes");
                            break;
                        }
                        None => return ExitCode::SUCCESS,
                    }
                }
                Found::End => {
                    println!("no");
                    break;
                }
                _ => {
                    let _ = limit_reached(options.max_steps);
                    break;
                }
            }
        }
    }
}
