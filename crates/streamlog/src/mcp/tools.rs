//! The tools of the workspace server: their definitions for `tools/list` and what they do.

use super::define::{self, Outcome};
use super::run::{Kind, OpenRun, Report, RunState};
use super::step::{Ended, Stepper, Taken};
use super::workspace::{Open, OpenQuery, Workspace};
use crate::expect;
use crate::json::Json;
use crate::loading::{self, Failure, Loaded, Message};
use std::path::PathBuf;
use std::time::{Duration, Instant};
use streamlog_core::{Printer, Program, Style, Term, expansion_to_string};
use streamlog_pim::{Answers, Next};
use streamlog_psi::account::schedule_lines;
use streamlog_psi::{Exploration, Machine as Reference, Move, every_run_with};
use streamlog_syntax::{Syntax, item_spans, module_source};

/// What a tool returns: text for a reader, the same as data, and whether it is an error of
/// the tool (`isError`). A call that the client cancelled gets no response
/// (`cancelled`); what it found stays with its handle for the next call.
pub struct Reply {
    pub text: String,
    pub data: Json,
    pub error: bool,
    pub cancelled: bool,
}

fn done(text: String, data: Json) -> Reply {
    Reply { text, data, error: false, cancelled: false }
}

fn failed(text: impl Into<String>) -> Reply {
    let text = text.into();
    Reply { data: Json::obj([("error", Json::str(text.clone()))]), text, error: true, cancelled: false }
}

/// The reply to a call that the client cancelled: never sent.
fn dropped() -> Reply {
    Reply { text: String::new(), data: Json::Null, error: false, cancelled: true }
}

/// Remembers whether `cancelled` ever said yes.
struct Watch<'c> {
    ask: &'c mut dyn FnMut() -> bool,
    seen: bool,
}

impl Watch<'_> {
    fn check(&mut self) -> bool {
        self.seen = self.seen || (self.ask)();
        self.seen
    }
}

/// The default budgets: steps of the pure engine for a query, transitions for a run and for
/// an exploration, and the backstop of time for a call.
pub const QUERY_STEPS: u64 = 10_000_000;
pub const RUN_STEPS: u64 = 1_000_000;
pub const EXPLORE_STATES: u64 = 100_000;
pub const SECONDS: u64 = 60;

/// The most answers a call returns.
pub const ANSWERS: u64 = 50;

/// The tools, as `tools/list` gives them.
pub fn list() -> Json {
    let s = |d: &str| Json::obj([("type", Json::str("string")), ("description", Json::str(d))]);
    let n = |d: &str| {
        Json::obj([("type", Json::str("integer")), ("minimum", Json::int(1)), ("description", Json::str(d))])
    };
    let b = |d: &str| Json::obj([("type", Json::str("boolean")), ("description", Json::str(d))]);
    let strings = |d: &str| {
        Json::obj([
            ("type", Json::str("array")),
            ("items", Json::obj([("type", Json::str("string"))])),
            ("description", Json::str(d)),
        ])
    };
    let program =
        s("The root file of the program (the file with `main`), relative to the directory of the server.");
    let budget =
        n("The most steps the call may take (transitions of a run, steps of a search); it pauses there.");
    let seconds =
        n("A backstop of time in seconds (default 60); a call stopped by it is marked as not reproducible.");
    let tool = |name: &str,
                title: &str,
                description: &str,
                props: Vec<(&str, Json)>,
                required: &[&str],
                writes: bool| {
        Json::obj([
            ("name", Json::str(name)),
            ("title", Json::str(title)),
            ("description", Json::str(description)),
            (
                "inputSchema",
                Json::obj([
                    ("type", Json::str("object")),
                    ("properties", Json::Obj(props.into_iter().map(|(k, v)| (k.to_string(), v)).collect())),
                    ("required", Json::Arr(required.iter().map(|r| Json::str(*r)).collect())),
                    ("additionalProperties", Json::Bool(false)),
                ]),
            ),
            (
                "annotations",
                if writes {
                    Json::obj([
                        ("readOnlyHint", Json::Bool(false)),
                        ("destructiveHint", Json::Bool(true)),
                        ("idempotentHint", Json::Bool(true)),
                        ("openWorldHint", Json::Bool(false)),
                    ])
                } else {
                    Json::obj([("readOnlyHint", Json::Bool(true)), ("openWorldHint", Json::Bool(false))])
                },
            ),
        ])
    };
    Json::Arr(vec![
        tool(
            "check",
            "Check a program",
            "Parse, type-check and elaborate a StreamLog program, with its included files and library modules. Returns `ok` and the warnings, or the messages, each with file, line, column and the source line.",
            vec![("program", program.clone())],
            &["program"],
            false,
        ),
        tool(
            "definitions",
            "Show definitions",
            "Without `name`: every name the program declares (data types, environment channels, tables, predicates, procedures), with kind, signature, file and line. With `name`: its declaration and clauses as written in its file; with `expand`, also what they expand to (patterns, clause sets and notation translated).",
            vec![
                ("program", program.clone()),
                ("name", s("A declared name.")),
                ("expand", b("Also show the expansion.")),
            ],
            &["program"],
            false,
        ),
        tool(
            "define",
            "Define or replace",
            "Add or replace definitions in a file of the program, written in the file's syntax: a name's declaration and all its clauses are replaced where they stand (clauses alone replace only the clauses), a new name goes before `main`, and `main` replaces the initial process. The file is written only if the whole program from `program` then checks, and only if no file it read changed meanwhile. These writes bypass the client's own edit permissions and change tracking.",
            vec![
                ("program", program.clone()),
                ("text", s("The declarations and clauses, in the syntax of the file.")),
                ("file", s("The file to change, if not the root: one of the program's files.")),
            ],
            &["program", "text"],
            true,
        ),
        tool(
            "remove",
            "Remove definitions",
            "Remove the declarations and clauses of names from a file of the program, only if the whole program still checks without them.",
            vec![
                ("program", program.clone()),
                ("names", strings("The names to remove.")),
                ("file", s("The file to change, if not the root.")),
            ],
            &["program", "names"],
            true,
        ),
        tool(
            "query",
            "Ask a query",
            "Ask a pure query of a program, written as after `once` in the program's syntax (`ancestor(ann, Y)`). Returns the first answers as bindings, in the order of the reference machine's search (repeats included), and a handle while the search has alternatives left; `next` gives more.",
            vec![
                ("program", program.clone()),
                ("query", s("The query, e.g. `listkit::split(X, Y, [1, 2])`.")),
                ("answers", n("How many answers at most (default 10, at most 50).")),
                ("budget", budget.clone()),
                ("seconds", seconds.clone()),
            ],
            &["program", "query"],
            false,
        ),
        tool(
            "explain",
            "Explain answers",
            "Why each answer of a query over GPU-eligible predicates (tables, all-output rules, tests) holds: one derivation per answer, the shortest and the same on every run, each clause and table row located by file and line. Returns the trees as text and as data, in the canonical order of the answers; with no answer, `no` and the reason. Bounded by a budget of work: the atoms the iteration of T_p derives, over all its iterations.",
            vec![
                ("program", program.clone()),
                ("query", s("The query, e.g. `path(a, Y)`, written as after `once`.")),
                ("answers", n("How many answers to explain at most (default 10, at most 50).")),
                ("budget", n("The work allowed: atoms derived over all iterations (default 10,000,000).")),
            ],
            &["program", "query"],
            false,
        ),
        tool(
            "run",
            "Run a program",
            "Run a program on the parallel runtime (default, one worker) or on the reference machine, with inputs given up front (`c?v` or `c v`, one per element). Returns the events as `--trace` prints them and the state: halted (status 0-3), stopped from outside (inputs used up, 4), resource stop (5), or paused (the budget spent; `next` goes on).",
            vec![
                ("program", program.clone()),
                ("inputs", strings("Input lines, offered in order whenever the run waits.")),
                (
                    "machine",
                    Json::obj([
                        ("type", Json::str("string")),
                        ("enum", Json::Arr(vec![Json::str("pim"), Json::str("psi")])),
                        (
                            "description",
                            Json::str(
                                "`pim`: the parallel runtime; `psi`: the reference machine, which validates every state.",
                            ),
                        ),
                    ]),
                ),
                (
                    "workers",
                    n(
                        "Workers of the parallel runtime (default 1, which makes the pause points reproducible).",
                    ),
                ),
                ("budget", budget.clone()),
                ("seconds", seconds.clone()),
            ],
            &["program"],
            false,
        ),
        tool(
            "explore",
            "Explore every interleaving",
            "Run a small program under every schedule on the reference machine: the traces of all runs that end, what led to each deadlock on a shortest way (the data hold every move), and a fair run that never ends if there is one. States are compared up to renaming. An exploration cut off by its bounds says it is incomplete.",
            vec![
                ("program", program.clone()),
                ("inputs", strings("Input lines, offered to every run in order whenever it waits.")),
                ("max_states", n("The most states (default 100000).")),
                ("budget", n("The most transitions.")),
                ("seconds", seconds.clone()),
            ],
            &["program"],
            false,
        ),
        tool(
            "test",
            "Test programs",
            "Hold program files to their `% events:` and `% expect-error:` lines on both machines, as `streamlog test` does. A file whose runs spend their budget is not concluded.",
            vec![
                ("files", strings("Files or directories, relative to the directory of the server.")),
                ("budget", n("The most transitions of each run (default 1000000).")),
            ],
            &["files"],
            false,
        ),
        tool(
            "next",
            "Go on",
            "Go on with an open query (more answers) or a paused run (a new budget), or close it with `close`.",
            vec![
                ("handle", s("The handle a query or run returned.")),
                ("answers", n("For a query: how many more answers (default 10).")),
                ("budget", budget.clone()),
                ("seconds", seconds.clone()),
                ("close", b("End the query or run instead.")),
            ],
            &["handle"],
            false,
        ),
        tool(
            "start",
            "Start a live run",
            "Start a run that stays open: it runs until it halts, waits for an input on an environment channel, or spends its budget, and the handle keeps it. `offer` gives it an input, `events` lets it go on, `stop` ends it. States: halted, waiting (the channels it receives on), paused, resource stop.",
            vec![
                ("program", program.clone()),
                ("inputs", strings("Input lines to offer first, in order, whenever the run waits.")),
                (
                    "machine",
                    Json::obj([
                        ("type", Json::str("string")),
                        ("enum", Json::Arr(vec![Json::str("pim"), Json::str("psi")])),
                    ]),
                ),
                ("workers", n("Workers of the parallel runtime (default 1).")),
                ("budget", budget.clone()),
                ("seconds", seconds.clone()),
            ],
            &["program"],
            false,
        ),
        tool(
            "offer",
            "Offer an input",
            "Give a live run an input (`c?v` or `c v`, R-IN) and let it go on until it halts, waits again or spends its budget. An input for a channel no task receives on is refused.",
            vec![
                ("handle", s("The handle of a live run.")),
                ("input", s("The input, e.g. `inp?5` or `inp 5`.")),
                ("budget", budget.clone()),
                ("seconds", seconds.clone()),
            ],
            &["handle", "input"],
            false,
        ),
        tool(
            "events",
            "Events of a run",
            "The events a run has kept, and for a paused run more of them: it goes on with a new budget. A waiting run stays waiting.",
            vec![
                ("handle", s("The handle of a run.")),
                ("budget", budget.clone()),
                ("seconds", seconds.clone()),
            ],
            &["handle"],
            false,
        ),
        tool(
            "inspect",
            "Inspect a run",
            "List every task of a run that is paused between calls: its status, where it stands, the mailbox it waits on and how full it is, and the owner of the future it waits for. The run goes on with the next call.",
            vec![("handle", s("The handle of a run."))],
            &["handle"],
            false,
        ),
        tool(
            "stop",
            "Stop a run",
            "End a run from outside (status 4), with the events it had kept, what the machine says of the state it ended in, and for the parallel runtime its counters: transitions, calls and spawns per procedure, messages per channel.",
            vec![("handle", s("The handle of a run."))],
            &["handle"],
            false,
        ),
        tool(
            "ref_start",
            "Step the reference machine",
            "Start the reference machine on a program, to take its transitions one at a time with `ref_step`. Returns the initial state: every task with its status, its process and the transition it has enabled (named by its rule), the mailboxes, the futures, and whether the state is well-typed.",
            vec![("program", program.clone())],
            &["program"],
            false,
        ),
        tool(
            "ref_step",
            "Take transitions",
            "Take transitions of the reference machine: of the task named (`0.L`, `0.s1`), of the rule named (`R-SEND` or `SEND`), or with neither the next ready task in turn; `input` (`c?v`) takes R-IN on a task receiving on `c`. Every state is validated. Returns each transition (task, rule, label) and the state after them.",
            vec![
                ("handle", s("The handle `ref_start` returned.")),
                ("task", s("A task, as the state names it.")),
                ("rule", s("A rule of §3, e.g. `R-RECV`.")),
                ("input", s("An environment input for R-IN, e.g. `inp?5`.")),
                ("count", n("How many transitions (default 1, at most 10000).")),
                ("seconds", seconds.clone()),
            ],
            &["handle"],
            false,
        ),
        tool(
            "ref_state",
            "State of the reference machine",
            "The state of a stepped reference machine: tasks, mailboxes, futures, the transitions enabled, and whether it is well-typed (the validator of §4.1, the search invariant checked by the traversal witness).",
            vec![("handle", s("The handle `ref_start` returned."))],
            &["handle"],
            false,
        ),
    ])
}

/// The arguments of a call.
struct Args<'a>(&'a Json);

impl Args<'_> {
    fn str(&self, key: &str) -> Result<Option<&str>, String> {
        match self.0.get(key) {
            None | Some(Json::Null) => Ok(None),
            Some(Json::Str(s)) => Ok(Some(s)),
            Some(_) => Err(format!("`{key}` must be a string")),
        }
    }
    fn need(&self, key: &str) -> Result<&str, String> {
        self.str(key)?.ok_or_else(|| format!("`{key}` is missing"))
    }
    fn num(&self, key: &str) -> Result<Option<u64>, String> {
        match self.0.get(key) {
            None | Some(Json::Null) => Ok(None),
            Some(v) => v
                .as_u64()
                .filter(|n| *n > 0)
                .map(Some)
                .ok_or_else(|| format!("`{key}` must be a positive integer")),
        }
    }
    fn flag(&self, key: &str) -> Result<bool, String> {
        match self.0.get(key) {
            None | Some(Json::Null) => Ok(false),
            Some(v) => v.as_bool().ok_or_else(|| format!("`{key}` must be true or false")),
        }
    }
    fn strings(&self, key: &str) -> Result<Vec<String>, String> {
        match self.0.get(key) {
            None | Some(Json::Null) => Ok(Vec::new()),
            Some(Json::Arr(items)) => items
                .iter()
                .map(|i| {
                    i.as_str().map(str::to_string).ok_or_else(|| format!("`{key}` must be a list of strings"))
                })
                .collect(),
            Some(_) => Err(format!("`{key}` must be a list of strings")),
        }
    }
}

fn message(m: &Message) -> Json {
    Json::obj([
        ("file", Json::str(m.file.clone())),
        ("line", m.line.map_or(Json::Null, Json::int)),
        ("column", m.col.map_or(Json::Null, Json::int)),
        ("message", Json::str(m.text.clone())),
        ("source", m.source.clone().map_or(Json::Null, Json::Str)),
    ])
}

/// Loads a program inside the workspace, or says why not, as a tool's error.
fn load(ws: &Workspace, program: &str, query: Option<&str>) -> Result<(String, Loaded), Reply> {
    let name = ws.program_path(program).map_err(failed)?;
    let mut read = Vec::new();
    let mut reader = ws.reader(None, &mut read);
    match loading::load(&name, query, &mut reader) {
        Ok(loaded) => Ok((name, loaded)),
        Err(Failure::Unreadable(why)) => Err(failed(why)),
        Err(Failure::Rejected(messages, _)) => {
            let text = messages.iter().map(Message::shown).collect::<Vec<_>>().join("\n");
            Err(Reply {
                text: format!("refused:\n{text}"),
                data: Json::obj([
                    ("ok", Json::Bool(false)),
                    ("messages", Json::Arr(messages.iter().map(message).collect())),
                ]),
                error: false,
                cancelled: false,
            })
        }
    }
}

/// Calls a tool. `cancelled` is asked from time to time whether the client cancelled the
/// call. Returns the result and the line of the transcript.
pub fn call(
    ws: &mut Workspace,
    name: &str,
    args: &Json,
    cancelled: &mut dyn FnMut() -> bool,
) -> Result<Reply, String> {
    let a = Args(args);
    let result = match name {
        "check" => check(ws, &a),
        "definitions" => definitions(ws, &a),
        "define" => change(ws, &a, true),
        "remove" => change(ws, &a, false),
        "query" => query(ws, &a, cancelled),
        "explain" => explain(ws, &a, cancelled),
        "run" => run(ws, &a, cancelled, false),
        "explore" => explore(ws, &a, cancelled),
        "test" => test(ws, &a, cancelled),
        "next" => next(ws, &a, cancelled),
        "start" => run(ws, &a, cancelled, true),
        "offer" => go_on(ws, &a, cancelled, "offer"),
        "events" => go_on(ws, &a, cancelled, "events"),
        "inspect" => inspect(ws, &a),
        "stop" => stop(ws, &a),
        "ref_start" => ref_start(ws, &a),
        "ref_step" => ref_step(ws, &a, cancelled),
        "ref_state" => ref_state(ws, &a),
        other => return Err(format!("Unknown tool: {other}")),
    };
    Ok(result.unwrap_or_else(failed))
}

fn check(ws: &mut Workspace, a: &Args) -> Result<Reply, String> {
    let program = a.need("program")?;
    let out = match load(ws, program, None) {
        Ok((name, loaded)) => {
            let warnings: Vec<Json> = loaded.warnings.iter().map(message).collect();
            let mut text = format!("{name}: well-formed and well-typed");
            for w in &loaded.warnings {
                text.push('\n');
                text.push_str(&w.shown());
            }
            ws.transcribe("check", &name, &format!("ok, {} warnings", warnings.len()), &[]);
            done(text, Json::obj([("ok", Json::Bool(true)), ("warnings", Json::Arr(warnings))]))
        }
        Err(out) => {
            ws.transcribe(
                "check",
                program,
                "refused",
                &out.text.lines().skip(1).map(str::to_string).collect::<Vec<_>>(),
            );
            out
        }
    };
    Ok(out)
}

/// A parameter as the formal syntax writes it.
fn param(p: &Printer, param: &streamlog_core::ParamTy) -> String {
    match param {
        streamlog_core::ParamTy::Val(mode, t) => moded(p, *mode, t),
        streamlog_core::ParamTy::Prom(t) => format!("prom({})", p.ty(t)),
    }
}

fn moded(p: &Printer, mode: streamlog_core::Mode, t: &streamlog_core::Ty) -> String {
    match mode {
        streamlog_core::Mode::In => format!("+{}", p.ty(t)),
        streamlog_core::Mode::Out => format!("−{}", p.ty(t)),
    }
}

fn definitions(ws: &mut Workspace, a: &Args) -> Result<Reply, String> {
    let program = a.need("program")?;
    let (root, loaded) = match load(ws, program, None) {
        Ok(l) => l,
        Err(out) => return Ok(out),
    };
    let prog: &Program = &loaded.program;
    // The names the files declare: those with a place in the source, or in an included file
    // or module; the predicates that elaboration generated have neither.
    let declared = |n: &str, place: &str| {
        prog.sources.spot(place).is_some()
            || prog.sources.included.contains_key(&streamlog_core::Symbol::new(n))
    };
    let file_of = |n: &str| {
        prog.sources.included.get(&streamlog_core::Symbol::new(n)).cloned().unwrap_or_else(|| root.clone())
    };
    let line_of = |place: String| prog.sources.spot(&place).map(|s| s.line);
    let Some(name) = a.str("name")? else {
        let p = Printer::new(Style::Unicode);
        let mut rows = Vec::new();
        let mut row = |kind: &str, n: &str, sig: String, place: String| {
            rows.push((kind.to_string(), n.to_string(), sig, file_of(n), line_of(place)));
        };
        for d in &prog.datas {
            let alts: Vec<String> = d
                .alts
                .iter()
                .map(|(c, tys)| {
                    if tys.is_empty() {
                        c.to_string()
                    } else {
                        format!("{c}({})", tys.iter().map(|t| p.ty(t)).collect::<Vec<_>>().join(", "))
                    }
                })
                .collect();
            if !declared(d.name.as_str(), &format!("data {}", d.name)) {
                continue;
            }
            row("data", d.name.as_str(), alts.join(" | "), format!("data {}", d.name));
        }
        for (c, t) in &prog.ext {
            row("ext", c.as_str(), format!("ch({})", p.ty(t)), format!("ext {c}"));
        }
        for (n, sig) in prog.preds.iter().filter(|(n, _)| declared(n.as_str(), &format!("signature of {n}")))
        {
            let kind = if sig.kind == streamlog_core::PredKind::Table { "table" } else { "pred" };
            let shown = sig.params.iter().map(|(m, t)| moded(&p, *m, t)).collect::<Vec<_>>().join(" × ");
            row(kind, n.as_str(), shown, format!("signature of {n}"));
        }
        for (n, sig) in prog.procs.iter().filter(|(n, _)| declared(n.as_str(), &format!("signature of {n}")))
        {
            let shown = sig.params.iter().map(|t| param(&p, t)).collect::<Vec<_>>().join(" × ");
            row("proc", n.as_str(), shown, format!("signature of {n}"));
        }
        let text = rows
            .iter()
            .map(|(k, n, s, f, l)| {
                format!("{k} {n} : {s}    ({f}{})", l.map_or(String::new(), |l| format!(":{l}")))
            })
            .collect::<Vec<_>>()
            .join("\n");
        let data = Json::Arr(
            rows.into_iter()
                .map(|(k, n, s, f, l)| {
                    Json::obj([
                        ("kind", Json::str(k)),
                        ("name", Json::str(n)),
                        ("signature", Json::str(s)),
                        ("file", Json::str(f)),
                        ("line", l.map_or(Json::Null, Json::int)),
                    ])
                })
                .collect(),
        );
        ws.transcribe("definitions", &root, "every name", &[]);
        return Ok(done(text, Json::obj([("names", data)])));
    };
    // One name: its items as written in its file.
    let file = file_of(name);
    let source = match file.strip_prefix('<').and_then(|f| f.strip_suffix('>')) {
        Some(module) => module_source(module).map(str::to_string),
        None => {
            let mut read = Vec::new();
            let mut reader = ws.reader(None, &mut read);
            reader(std::path::Path::new(&file)).ok()
        }
    };
    let Some(source) = source else { return Err(format!("{file} cannot be read")) };
    let syntax = if file.starts_with('<') { Syntax::Kl1 } else { Syntax::of_path(&file) };
    let items = item_spans(&source, syntax).map_err(|d| format!("{file}: {d}"))?;
    let lines: Vec<&str> = source.lines().collect();
    let mut written = Vec::new();
    for item in items.iter().filter(|i| i.name == name) {
        let from = item.start.line as usize - 1;
        let to = (item.end.line as usize).min(lines.len());
        written.push(lines[from..to].join("\n"));
    }
    if written.is_empty() {
        return Err(format!("`{name}` is not declared in the program"));
    }
    let mut text = format!("{file}:\n{}", written.join("\n"));
    let mut data = Json::obj([
        ("name", Json::str(name)),
        ("file", Json::str(file.clone())),
        ("written", Json::str(written.join("\n"))),
    ]);
    if a.flag("expand")? {
        // The items of the expansion that belong to the name: its own, and the predicates
        // generated for its notation, whose names begin with it.
        let expansion = expansion_to_string(&loaded.program, Style::Unicode);
        let own = |line: &str| {
            let rest = ["pred ", "proc ", "table ", "data ", "Ext: "]
                .iter()
                .fold(line, |l, k| l.strip_prefix(k).unwrap_or(l));
            let ident: String =
                rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_' || *c == ':').collect();
            ident == name || ident.starts_with(&format!("{name}_"))
        };
        let expanded: Vec<&str> = expansion.lines().filter(|l| own(l)).collect();
        text.push_str(&format!("\nexpanded:\n{}", expanded.join("\n")));
        data.set("expanded", Json::str(expanded.join("\n")));
    }
    ws.transcribe("definitions", &root, name, &[]);
    Ok(done(text, data))
}

fn change(ws: &mut Workspace, a: &Args, defining: bool) -> Result<Reply, String> {
    let program = a.need("program")?;
    let file = a.str("file")?;
    let outcome = if defining {
        define::define(ws, program, file, a.need("text")?)
    } else {
        define::remove(ws, program, file, &a.strings("names")?)
    };
    let tool = if defining { "define" } else { "remove" };
    Ok(match outcome {
        Outcome::Written { file, changes, warnings } => {
            let lines: Vec<String> = changes
                .iter()
                .map(|c| {
                    let at = c.lines.map_or(String::new(), |(a, b)| format!("; lines {a}-{b}"));
                    format!(
                        "{}: declaration {}, {} clauses removed, {} added{at}",
                        c.name, c.declaration, c.clauses_removed, c.clauses_added
                    )
                })
                .collect();
            ws.transcribe(tool, &file, "checked, written", &lines);
            let data = Json::obj([
                ("written", Json::Bool(true)),
                ("file", Json::str(file.clone())),
                (
                    "changes",
                    Json::Arr(
                        changes
                            .iter()
                            .map(|c| {
                                Json::obj([
                                    ("name", Json::str(c.name.clone())),
                                    ("declaration", Json::str(c.declaration)),
                                    ("clauses_removed", Json::int(c.clauses_removed as i64)),
                                    ("clauses_added", Json::int(c.clauses_added as i64)),
                                    (
                                        "lines",
                                        c.lines.map_or(Json::Null, |(a, b)| {
                                            Json::Arr(vec![Json::int(a), Json::int(b)])
                                        }),
                                    ),
                                ])
                            })
                            .collect(),
                    ),
                ),
            ]);
            let mut data = data;
            data.set("warnings", Json::Arr(warnings.iter().map(message).collect()));
            let mut text = format!("{file}: checked and written\n{}", lines.join("\n"));
            for w in &warnings {
                text.push('\n');
                text.push_str(&w.shown());
            }
            done(text, data)
        }
        Outcome::Refused(why) => {
            ws.transcribe(tool, program, &format!("refused: {why}"), &[]);
            Reply {
                text: format!("nothing was written: {why}"),
                data: Json::obj([("written", Json::Bool(false)), ("why", Json::str(why))]),
                error: false,
                cancelled: false,
            }
        }
        Outcome::Rejected(messages) => {
            let shown: Vec<String> = messages.iter().map(Message::shown).collect();
            ws.transcribe(tool, program, "refused: the program would not check", &shown);
            Reply {
                text: format!("nothing was written: the program would not check\n{}", shown.join("\n")),
                data: Json::obj([
                    ("written", Json::Bool(false)),
                    ("messages", Json::Arr(messages.iter().map(message).collect())),
                ]),
                error: false,
                cancelled: false,
            }
        }
    })
}

/// An answer with its lists in list notation, and as canonical values.
fn answer(vars: &[String], values: &[Term]) -> (String, Json) {
    if vars.is_empty() {
        return ("yes".into(), Json::obj([]));
    }
    let mut printer = Printer::new(Style::Unicode);
    printer.lists = true;
    let shown: Vec<String> =
        vars.iter().zip(values).map(|(x, v)| format!("{x} = {}", printer.term(v))).collect();
    let data = Json::Obj(
        vars.iter()
            .zip(values)
            .map(|(x, v)| {
                (
                    x.clone(),
                    Json::obj([
                        ("value", Json::str(printer.term(v))),
                        ("canonical", Json::str(v.to_string())),
                    ]),
                )
            })
            .collect(),
    );
    (shown.join(", "), data)
}

/// Searches for up to `want` more answers, within `budget` steps and `seconds`.
#[allow(clippy::too_many_arguments)]
fn search(
    answers: &mut Answers,
    vars: &[String],
    want: u64,
    budget: u64,
    seconds: u64,
    watch: &mut Watch,
) -> (Vec<(String, Json)>, &'static str, bool) {
    let deadline = Instant::now() + Duration::from_secs(seconds);
    let start = answers.steps();
    let mut found = Vec::new();
    let mut reproducible = true;
    let state = loop {
        if found.len() as u64 >= want {
            break if answers.more() { "open" } else { "exhausted" };
        }
        let left = budget.saturating_sub(answers.steps() - start);
        if left == 0 {
            break "paused";
        }
        if Instant::now() >= deadline || watch.check() {
            reproducible = false;
            break "paused";
        }
        match answers.next(left.min(1 << 16) as u32) {
            Next::Answer(values) => found.push(answer(vars, &values)),
            Next::Exhausted => break "exhausted",
            Next::Paused => {}
        }
    };
    (found, state, reproducible)
}

fn query_result(
    handle: Option<&str>,
    found: &[(String, Json)],
    state: &str,
    reproducible: bool,
    steps: u64,
    closed: Option<(String, String)>,
) -> Reply {
    let mut text: Vec<String> = found.iter().map(|(t, _)| t.clone()).collect();
    match (state, handle) {
        ("exhausted", _) if found.is_empty() => text.push("no".into()),
        ("exhausted", _) => text.push("(no further answer)".into()),
        (_, Some(h)) => text.push(format!(
            "({state}{}: `next` with handle {h} for more)",
            if reproducible { "" } else { ", not reproducible" }
        )),
        _ => {}
    }
    let mut data = Json::obj([
        ("answers", Json::Arr(found.iter().map(|(_, d)| d.clone()).collect())),
        ("state", Json::str(state)),
        ("steps", Json::int(steps as i64)),
        ("reproducible", Json::Bool(reproducible)),
        ("handle", handle.map_or(Json::Null, Json::str)),
    ]);
    if let Some((h, what)) = closed {
        text.push(format!("(handle {h} was closed to make room: {what})"));
        data.set("closed", Json::obj([("handle", Json::str(h)), ("what", Json::str(what))]));
    }
    done(text.join("\n"), data)
}

fn query(ws: &mut Workspace, a: &Args, cancelled: &mut dyn FnMut() -> bool) -> Result<Reply, String> {
    let program = a.need("program")?;
    let q = a.need("query")?;
    let (name, loaded) = match load(ws, program, Some(q)) {
        Ok(l) => l,
        Err(out) => return Ok(out),
    };
    let code = streamlog_pim::load(&loaded.program)?;
    let mut answers = Answers::new(code)?;
    let want = a.num("answers")?.unwrap_or(10).min(ANSWERS);
    let mut watch = Watch { ask: cancelled, seen: false };
    let (found, state, reproducible) = search(
        &mut answers,
        &loaded.vars,
        want,
        a.num("budget")?.unwrap_or(QUERY_STEPS),
        a.num("seconds")?.unwrap_or(SECONDS),
        &mut watch,
    );
    // Cancelled: the client never learns a handle, so the search is dropped.
    if watch.seen {
        ws.transcribe("query", &name, &format!("{q}: cancelled"), &[]);
        return Ok(dropped());
    }
    let steps = answers.steps();
    let detail: Vec<String> = found.iter().map(|(t, _)| t.clone()).collect();
    let (handle, closed) = if state == "exhausted" {
        (None, None)
    } else {
        let (h, closed) = ws.open(
            "q",
            Open::Query(Box::new(OpenQuery {
                answers,
                vars: loaded.vars,
                program: name.clone(),
                query: q.to_string(),
                pending: Vec::new(),
            })),
        );
        (Some(h), closed)
    };
    ws.transcribe("query", &name, &format!("{q}: {} answers, {state}", found.len()), &detail);
    if let Some((h, what)) = &closed {
        ws.transcribe("close", h, what, &[]);
    }
    Ok(query_result(handle.as_deref(), &found, state, reproducible, steps, closed))
}

fn explain(ws: &mut Workspace, a: &Args, cancelled: &mut dyn FnMut() -> bool) -> Result<Reply, String> {
    use crate::explain::{Explained, eligible_query, explained};
    let program = a.need("program")?;
    let q = a.need("query")?;
    let (name, loaded) = match load(ws, program, Some(q)) {
        Ok(l) => l,
        Err(out) => return Ok(out),
    };
    let pred = match eligible_query(&loaded.program) {
        Ok(p) => p,
        Err(why) => return Ok(failed(why)),
    };
    let want = usize::try_from(a.num("answers")?.unwrap_or(10).min(ANSWERS)).unwrap_or(10);
    let budget = a.num("budget")?.unwrap_or(QUERY_STEPS);
    let mut watch = Watch { ask: cancelled, seen: false };
    let result = explained(&loaded.program, &pred, &loaded.vars, &name, want, budget, &mut || watch.check())?;
    let (text, data, line) = match result {
        Explained::Stopped => {
            ws.transcribe("explain", &name, &format!("{q}: cancelled"), &[]);
            return Ok(dropped());
        }
        Explained::Budget => {
            let text = format!(
                "the budget of {budget} derived atoms was spent before ext(p) was complete; give a larger `budget`"
            );
            (
                text.clone(),
                Json::obj([("state", Json::str("budget")), ("error", Json::str(text))]),
                "budget spent".to_string(),
            )
        }
        Explained::None(reasons) => {
            let text = std::iter::once("no".to_string())
                .chain(reasons.iter().cloned())
                .collect::<Vec<_>>()
                .join("\n");
            let data = Json::obj([
                ("state", Json::str("no")),
                ("answers", Json::Arr(Vec::new())),
                ("reasons", Json::Arr(reasons.iter().map(Json::str).collect())),
            ]);
            (text, data, "no".to_string())
        }
        Explained::Answers(answers, total) => {
            let mut text: Vec<String> = answers.iter().map(|a| a.text()).collect();
            if total > answers.len() {
                text.push(format!("… {} more answers; ask for more with `answers`", total - answers.len()));
            }
            let items: Result<Vec<Json>, String> = answers.iter().map(|a| Json::parse(&a.json())).collect();
            let data = Json::obj([
                ("state", Json::str("explained")),
                ("answers", Json::Arr(items?)),
                ("total", Json::int(total as i64)),
            ]);
            (text.join("\n"), data, format!("{} of {total} answers", answers.len()))
        }
    };
    ws.transcribe("explain", &name, &format!("{q}: {line}"), &[]);
    Ok(done(text, data))
}

fn run_result(handle: Option<&str>, r: &Report, closed: Option<(String, String)>) -> Reply {
    let mut text = r.events.clone();
    if r.more > 0 {
        text.push(format!("… {} more events, kept for `next`", r.more));
    }
    let state = match &r.state {
        RunState::Halted { status, report, .. } => {
            let mut s = format!("halted, status {status}");
            if let Some(report) = report {
                s.push('\n');
                s.push_str(report.trim_end());
            }
            s
        }
        RunState::StoppedFromOutside => {
            "stopped from outside: the inputs were used up while the run waited (status 4)".into()
        }
        RunState::ResourceStop(why) => format!("resource stop: {why} (status 5)"),
        RunState::Waiting { channels } => {
            format!("waiting for an input on {}: `offer` gives one", channels.join(", "))
        }
        RunState::Paused { reproducible } => {
            format!(
                "paused after {} transitions{}",
                r.steps,
                if *reproducible {
                    ""
                } else {
                    " (by the backstop of time or a cancellation: not reproducible)"
                }
            )
        }
    };
    text.push(format!("[{state}]"));
    if let Some(h) = handle {
        text.push(match &r.state {
            RunState::Waiting { .. } => {
                format!("(`offer` with handle {h} gives it an input; `stop` ends it)")
            }
            _ => format!("(`next` with handle {h} goes on)"),
        });
    }
    for d in &r.diagnostics {
        text.push(d.clone());
    }
    let mut data = Json::obj([
        ("events", Json::Arr(r.events.iter().map(|e| Json::str(e.clone())).collect())),
        ("more_events", Json::int(r.more as i64)),
        ("state", Json::str(r.state.name())),
        ("status", r.state.status().map_or(Json::Null, Json::int)),
        ("steps", Json::int(r.steps as i64)),
        ("reproducible", Json::Bool(!matches!(r.state, RunState::Paused { reproducible: false }))),
        ("handle", handle.map_or(Json::Null, Json::str)),
    ]);
    if let RunState::Halted { report: Some(report), .. } = &r.state {
        data.set("deadlock_report", Json::str(report.clone()));
    }
    if let RunState::Waiting { channels } = &r.state {
        data.set("waiting_on", Json::Arr(channels.iter().map(|c| Json::str(c.clone())).collect()));
    }
    if let Some((h, what)) = closed {
        text.push(format!("(handle {h} was closed to make room: {what})"));
        data.set("closed", Json::obj([("handle", Json::str(h)), ("what", Json::str(what))]));
    }
    done(text.join("\n"), data)
}

fn run(
    ws: &mut Workspace,
    a: &Args,
    cancelled: &mut dyn FnMut() -> bool,
    live: bool,
) -> Result<Reply, String> {
    let tool = if live { "start" } else { "run" };
    let program = a.need("program")?;
    let (name, loaded) = match load(ws, program, None) {
        Ok(l) => l,
        Err(out) => return Ok(out),
    };
    let kind = match a.str("machine")? {
        None | Some("pim") => Kind::Pim { workers: a.num("workers")?.unwrap_or(1) as usize },
        Some("psi") => Kind::Psi,
        Some(other) => return Err(format!("there is no machine `{other}`; `pim` or `psi`")),
    };
    let mut open = OpenRun::start(name.clone(), loaded.program, a.strings("inputs")?, kind, live)?;
    let deadline = Instant::now() + Duration::from_secs(a.num("seconds")?.unwrap_or(SECONDS));
    let mut watch = Watch { ask: cancelled, seen: false };
    let report = open.go(a.num("budget")?.unwrap_or(RUN_STEPS), deadline, &mut || watch.check());
    // Cancelled: the client never learns a handle, so the run is stopped.
    if watch.seen {
        open.stop();
        ws.transcribe(tool, &name, "cancelled: stopped from outside", &report.events);
        return Ok(dropped());
    }
    let (handle, closed) = if open.open() {
        let (h, closed) = ws.open("r", Open::Run(Box::new(open)));
        (Some(h), closed)
    } else {
        (None, None)
    };
    ws.transcribe(
        tool,
        &name,
        &format!("{} ({} transitions)", report.state.name(), report.steps),
        &report.events,
    );
    if let Some((h, what)) = &closed {
        ws.transcribe("close", h, what, &[]);
    }
    Ok(run_result(handle.as_deref(), &report, closed))
}

fn explore(ws: &mut Workspace, a: &Args, cancelled: &mut dyn FnMut() -> bool) -> Result<Reply, String> {
    let program = a.need("program")?;
    let (name, loaded) = match load(ws, program, None) {
        Ok(l) => l,
        Err(out) => return Ok(out),
    };
    let prog = loaded.program;
    let mut inputs = Vec::new();
    for line in a.strings("inputs")? {
        if let Some(input) = crate::runs::input_line(&prog, &line)? {
            inputs.push(input);
        }
    }
    let machine = Reference::new(&prog)?;
    let options = Exploration {
        max_states: a.num("max_states")?.unwrap_or(EXPLORE_STATES) as usize,
        max_transitions: a.num("budget")?.map_or(usize::MAX, |b| b as usize),
        keep: 100,
        validating: true,
        up_to_renaming: true,
        deadline: Some(Instant::now() + Duration::from_secs(a.num("seconds")?.unwrap_or(SECONDS))),
    };
    let mut watch = Watch { ask: cancelled, seen: false };
    let runs = every_run_with(&machine, machine.initial(), &inputs, &options, &mut || watch.check())?;
    // Cancelled: no response; an exploration keeps nothing to go on from.
    if watch.seen {
        ws.transcribe("explore", &name, "cancelled", &[]);
        return Ok(dropped());
    }
    let show = |t: &[streamlog_core::Label]| {
        if t.is_empty() {
            "(no event)".to_string()
        } else {
            t.iter().map(ToString::to_string).collect::<Vec<_>>().join(" ")
        }
    };
    let moves = |m: &[Move]| Json::Arr(m.iter().map(|m| Json::str(m.to_string())).collect());
    let mut text = vec![match &runs.incomplete {
        None => format!(
            "every run explored: {} states, {} transitions",
            runs.coverage.states, runs.coverage.transitions
        ),
        Some(why) => {
            format!("incomplete: {why}; what follows was found and is real, but `none` is not concluded")
        }
    }];
    text.push("traces of the runs that end:".into());
    text.extend(runs.traces.iter().map(|t| format!("  {}", show(t))));
    if runs.deadlocks.is_empty() {
        text.push("deadlocks: none".into());
    } else {
        text.push("deadlocks, each with a shortest way to it:".into());
        for (t, m) in &runs.deadlocks {
            text.push(format!("  {}", show(t)));
            text.extend(schedule_lines(&machine, m, false).iter().map(|m| format!("    {m}")));
        }
    }
    match &runs.endless {
        None => text.push("runs that never end: none".into()),
        Some(e) => {
            text.push(
                "runs that never end: some; a fair one, as a schedule into a cycle and the cycle:".into(),
            );
            text.extend(e.into.iter().map(|m| format!("      {m}")));
            text.push("    then, repeated:".into());
            text.extend(e.cycle.iter().map(|m| format!("      {m}")));
        }
    }
    let data = Json::obj([
        ("complete", Json::Bool(runs.incomplete.is_none())),
        ("incomplete", runs.incomplete.clone().map_or(Json::Null, Json::Str)),
        ("states", Json::int(runs.coverage.states as i64)),
        ("transitions", Json::int(runs.coverage.transitions as i64)),
        ("traces", Json::Arr(runs.traces.iter().map(|t| Json::str(show(t))).collect())),
        ("more_traces", Json::Bool(runs.more)),
        (
            "deadlocks",
            Json::Arr(
                runs.deadlocks
                    .iter()
                    .map(|(t, m)| Json::obj([("trace", Json::str(show(t))), ("schedule", moves(m))]))
                    .collect(),
            ),
        ),
        (
            "endless",
            runs.endless
                .as_ref()
                .map_or(Json::Null, |e| Json::obj([("into", moves(&e.into)), ("cycle", moves(&e.cycle))])),
        ),
    ]);
    let summary = format!(
        "{} traces, {} deadlocks, {}{}",
        runs.traces.len(),
        runs.deadlocks.len(),
        if runs.endless.is_some() { "a run that never ends" } else { "no run that never ends" },
        if runs.incomplete.is_some() { " (incomplete)" } else { "" }
    );
    ws.transcribe("explore", &name, &summary, &[]);
    Ok(done(text.join("\n"), data))
}

fn test(ws: &mut Workspace, a: &Args, cancelled: &mut dyn FnMut() -> bool) -> Result<Reply, String> {
    let files = a.strings("files")?;
    if files.is_empty() {
        return Err("`files` names no file".into());
    }
    let mut paths = Vec::new();
    for f in &files {
        ws.inside(&PathBuf::from(f)).map_err(|e| format!("{f}: {e}"))?;
        paths.push(f.clone());
    }
    let options = expect::Options {
        paths,
        runs: 1,
        budget: Some(a.num("budget")?.unwrap_or(RUN_STEPS)),
        ..expect::Options::default()
    };
    let mut watch = Watch { ask: cancelled, seen: false };
    let results = expect::test_files(&options, &mut |_| !watch.check()).map_err(|(_, why)| why)?;
    // Cancelled between two files: no response.
    if watch.seen {
        ws.transcribe("test", &files.join(" "), "cancelled", &[]);
        return Ok(dropped());
    }
    let verdict = |v: expect::Verdict| match v {
        expect::Verdict::Passed => "passed",
        expect::Verdict::Failed => "failed",
        expect::Verdict::Skipped => "skipped",
        expect::Verdict::Incomplete => "not concluded",
    };
    let mut text: Vec<String> = results.iter().flat_map(|r| r.lines.clone()).collect();
    let passed = results.iter().filter(|r| r.verdict == expect::Verdict::Passed).count();
    let tested = results.iter().filter(|r| r.verdict != expect::Verdict::Skipped).count();
    text.push(format!("{passed} of {tested} files passed"));
    let data = Json::obj([(
        "files",
        Json::Arr(
            results
                .iter()
                .map(|r| {
                    Json::obj([
                        ("file", Json::str(r.file.clone())),
                        ("verdict", Json::str(verdict(r.verdict))),
                        ("lines", Json::Arr(r.lines.iter().map(|l| Json::str(l.clone())).collect())),
                    ])
                })
                .collect(),
        ),
    )]);
    ws.transcribe("test", &files.join(" "), &format!("{passed} of {tested} files passed"), &[]);
    Ok(done(text.join("\n"), data))
}

fn next(ws: &mut Workspace, a: &Args, cancelled: &mut dyn FnMut() -> bool) -> Result<Reply, String> {
    let handle = a.need("handle")?;
    let Some(open) = ws.take(handle) else {
        return Err(format!(
            "there is no open query or run with the handle `{handle}`; open ones: {}",
            ws.handle_names().join(", ")
        ));
    };
    if a.flag("close")? {
        let what = super::workspace::close(open);
        ws.transcribe("next", handle, &format!("closed: {what}"), &[]);
        return Ok(done(
            format!("closed: {what}"),
            Json::obj([("closed", Json::Bool(true)), ("what", Json::str(what))]),
        ));
    }
    let seconds = a.num("seconds")?.unwrap_or(SECONDS);
    match open {
        Open::Query(open) => {
            let OpenQuery { mut answers, vars, program, query, pending } = *open;
            let want = a.num("answers")?.unwrap_or(10).min(ANSWERS);
            // Answers found by a cancelled call come first.
            let mut found = pending;
            let mut watch = Watch { ask: cancelled, seen: false };
            let (more, state, reproducible) = if (found.len() as u64) < want {
                let budget = a.num("budget")?.unwrap_or(QUERY_STEPS);
                search(&mut answers, &vars, want - found.len() as u64, budget, seconds, &mut watch)
            } else {
                (Vec::new(), if answers.more() { "open" } else { "exhausted" }, true)
            };
            found.extend(more);
            let steps = answers.steps();
            if watch.seen {
                ws.transcribe(
                    "next",
                    &program,
                    &format!("{query}: cancelled; {} answers kept", found.len()),
                    &[],
                );
                let open = OpenQuery { answers, vars, program, query, pending: found };
                ws.reopen(handle.to_string(), Open::Query(Box::new(open)));
                return Ok(dropped());
            }
            let detail: Vec<String> = found.iter().map(|(t, _)| t.clone()).collect();
            ws.transcribe("next", &program, &format!("{query}: {} answers, {state}", found.len()), &detail);
            let keep = state != "exhausted";
            if keep {
                let open = OpenQuery { answers, vars, program, query, pending: Vec::new() };
                ws.reopen(handle.to_string(), Open::Query(Box::new(open)));
            }
            Ok(query_result(keep.then_some(handle), &found, state, reproducible, steps, None))
        }
        Open::Run(run) => continue_run(ws, handle, run, a, cancelled, "next", None),
        Open::Step(stepper) => {
            ws.reopen(handle.to_string(), Open::Step(stepper));
            Err(format!("`{handle}` is a stepped reference machine: `ref_step` takes its transitions"))
        }
    }
}

/// Lets an open run go on, after an input is queued if there is one: `next`, `events` and
/// `offer`.
fn continue_run(
    ws: &mut Workspace,
    handle: &str,
    mut run: Box<OpenRun>,
    a: &Args,
    cancelled: &mut dyn FnMut() -> bool,
    tool: &str,
    input: Option<String>,
) -> Result<Reply, String> {
    let seconds = a.num("seconds")?.unwrap_or(SECONDS);
    if let Some(line) = input {
        run.offer(line);
    }
    let deadline = Instant::now() + Duration::from_secs(seconds);
    let mut watch = Watch { ask: cancelled, seen: false };
    let report = run.go(a.num("budget")?.unwrap_or(RUN_STEPS), deadline, &mut || watch.check());
    if watch.seen {
        ws.transcribe(tool, &run.program.clone(), "cancelled; the events stay with the handle", &[]);
        run.unread(report.events);
        ws.reopen(handle.to_string(), Open::Run(run));
        return Ok(dropped());
    }
    ws.transcribe(
        tool,
        &run.program.clone(),
        &format!("{} ({} transitions)", report.state.name(), report.steps),
        &report.events,
    );
    let keep = run.open();
    if keep {
        ws.reopen(handle.to_string(), Open::Run(run));
    }
    Ok(run_result(keep.then_some(handle), &report, None))
}

/// The open run of a handle, or why there is none.
fn take_run(ws: &mut Workspace, handle: &str) -> Result<Box<OpenRun>, String> {
    match ws.take(handle) {
        Some(Open::Run(run)) => Ok(run),
        Some(other) => {
            ws.reopen(handle.to_string(), other);
            Err(format!("`{handle}` is not a run"))
        }
        None => Err(format!(
            "there is no open run with the handle `{handle}`; open ones: {}",
            ws.handle_names().join(", ")
        )),
    }
}

fn go_on(
    ws: &mut Workspace,
    a: &Args,
    cancelled: &mut dyn FnMut() -> bool,
    tool: &str,
) -> Result<Reply, String> {
    let handle = a.need("handle")?;
    let run = take_run(ws, handle)?;
    let input = if tool == "offer" {
        let line = a.need("input")?.to_string();
        // An input is a value of an environment channel's type, for a channel a task of a
        // waiting run receives on.
        let parsed = crate::runs::input_line(run.program(), &line);
        let refused = match (&parsed, run.waiting_on()) {
            (Err(why), _) => Some(why.clone()),
            (Ok(None), _) => Some(format!("`{line}` is no input: write `c?v` or `c v`")),
            (Ok(Some((c, _))), Some(channels)) if !channels.contains(&c.to_string()) => {
                Some(format!("no task receives on `{c}`; the run waits on {}", channels.join(", ")))
            }
            _ => None,
        };
        if let Some(why) = refused {
            ws.reopen(handle.to_string(), Open::Run(run));
            return Err(why);
        }
        Some(line)
    } else {
        None
    };
    continue_run(ws, handle, run, a, cancelled, tool, input)
}

fn inspect(ws: &mut Workspace, a: &Args) -> Result<Reply, String> {
    let handle = a.need("handle")?;
    let run = take_run(ws, handle)?;
    let list = run.inspect();
    ws.reopen(handle.to_string(), Open::Run(run));
    let lines: Vec<String> = list.lines().map(|l| l.to_string()).collect();
    let text = if lines.is_empty() { "no task to show".to_string() } else { lines.join("\n") };
    Ok(done(text, Json::obj([("tasks", Json::Arr(lines.into_iter().map(Json::str).collect()))])))
}

fn stop(ws: &mut Workspace, a: &Args) -> Result<Reply, String> {
    let handle = a.need("handle")?;
    let mut run = take_run(ws, handle)?;
    let kept = run.go(0, Instant::now(), &mut || false);
    let what = run.stop();
    let mut text = kept.events.clone();
    text.push(format!("[stopped from outside (status 4)] {what}"));
    let counters = run.counted.clone().map(|c| c.replace("streamlog: counters: ", "").trim_end().to_string());
    if let Some(c) = &counters {
        text.push(format!("[counters] {c}"));
    }
    ws.transcribe("stop", &run.program.clone(), "stopped from outside", &kept.events);
    Ok(done(
        text.join("\n"),
        Json::obj([
            ("events", Json::Arr(kept.events.iter().map(|e| Json::str(e.clone())).collect())),
            ("state", Json::str("stopped from outside")),
            ("status", Json::int(4)),
            ("steps", Json::int(kept.steps as i64)),
            ("what", Json::str(what)),
            ("counters", counters.map_or(Json::Null, Json::str)),
        ]),
    ))
}

fn ref_start(ws: &mut Workspace, a: &Args) -> Result<Reply, String> {
    let program = a.need("program")?;
    let (name, loaded) = match load(ws, program, None) {
        Ok(l) => l,
        Err(out) => return Ok(out),
    };
    let stepper = Stepper::start(name.clone(), loaded.program)?;
    let (text, mut data) = stepper.describe();
    let (h, closed) = ws.open("s", Open::Step(Box::new(stepper)));
    data.set("handle", Json::str(h.clone()));
    ws.transcribe("ref_start", &name, &format!("stepping as {h}"), &[]);
    let mut text = format!("{text}\n(`ref_step` with handle {h} takes transitions)");
    if let Some((old, what)) = closed {
        ws.transcribe("close", &old, &what, &[]);
        text.push_str(&format!("\n(handle {old} was closed to make room: {what})"));
        data.set("closed", Json::obj([("handle", Json::str(old)), ("what", Json::str(what))]));
    }
    Ok(done(text, data))
}

/// The stepped reference machine of a handle, or why there is none.
fn take_stepper(ws: &mut Workspace, handle: &str) -> Result<Box<Stepper>, String> {
    match ws.take(handle) {
        Some(Open::Step(stepper)) => Ok(stepper),
        Some(other) => {
            ws.reopen(handle.to_string(), other);
            Err(format!("`{handle}` is not a stepped reference machine"))
        }
        None => Err(format!(
            "there is no open stepper with the handle `{handle}`; open ones: {}",
            ws.handle_names().join(", ")
        )),
    }
}

fn ref_step(ws: &mut Workspace, a: &Args, cancelled: &mut dyn FnMut() -> bool) -> Result<Reply, String> {
    let handle = a.need("handle")?;
    let mut stepper = take_stepper(ws, handle)?;
    let count = a.num("count")?.unwrap_or(1).min(10_000);
    let deadline = Instant::now() + Duration::from_secs(a.num("seconds")?.unwrap_or(SECONDS));
    let result = stepper.step(a.str("task")?, a.str("rule")?, a.str("input")?, count, deadline, cancelled);
    let program = stepper.program.clone();
    let (taken, ended) = match result {
        Ok(r) => r,
        Err(why) => {
            ws.reopen(handle.to_string(), Open::Step(stepper));
            return Err(why);
        }
    };
    let moves: Vec<String> = taken.iter().map(Taken::shown).collect();
    let why = match &ended {
        Ended::Count => "done".to_string(),
        Ended::Halted(outcome) => format!("halted: {}", streamlog_core::Label::Halt(*outcome)),
        Ended::Waiting(channels) => {
            format!("waiting: only inputs are enabled, on {}; give one with `input`", channels.join(", "))
        }
        Ended::NotEnabled(what) => what.clone(),
        Ended::Interrupted => "stopped by the backstop of time or a cancellation".into(),
    };
    let (state, mut data) = stepper.describe();
    data.set(
        "taken",
        Json::Arr(
            taken
                .iter()
                .map(|t| {
                    Json::obj([
                        ("task", Json::str(t.actor.clone())),
                        ("rule", Json::str(t.rule.clone())),
                        ("label", t.label.clone().map_or(Json::Null, Json::Str)),
                    ])
                })
                .collect(),
        ),
    );
    data.set("ended", Json::str(why.clone()));
    ws.transcribe("ref_step", &program, &format!("{} transitions; {why}", taken.len()), &moves);
    ws.reopen(handle.to_string(), Open::Step(stepper));
    let mut text = moves;
    text.push(format!("[{why}]"));
    text.push(state);
    Ok(done(text.join("\n"), data))
}

fn ref_state(ws: &mut Workspace, a: &Args) -> Result<Reply, String> {
    let handle = a.need("handle")?;
    let stepper = take_stepper(ws, handle)?;
    let (text, data) = stepper.describe();
    ws.reopen(handle.to_string(), Open::Step(stepper));
    Ok(done(text, data))
}
