---
name: streamlog-embedding
description: Embed and drive StreamLog programs from a host application. In Rust, through the crate streamlog-host (Program, Options, Run, Event, Value, Answers, Services: load and check, start, read events, offer inputs, ask queries, grant files, clock and network, choose a device, asynchronous hosts). From any other language, through the line protocol of `streamlog run` over pipes. Use this skill whenever someone wants to call StreamLog from Rust or another program, connect environment (Ext) channels to an application, feed inputs or collect outputs programmatically, or run @gpu all on a chosen device from code.
---

# Embedding StreamLog in a host application

A StreamLog program talks to the outside only through its environment channels (`Ext`).
The host plays the environment: it receives every `c!v` the program sends, and it may
offer an input `c?v` whenever a task is receiving on `c`. Only values of external types
cross: data, sets, `int`, `rat`, `string`; never channels or futures.

There are two ways in. Pick by host language.

## From Rust: `streamlog-host`

One crate is the interface for hosts. It is on crates.io:

```toml
[dependencies]
streamlog-host = "=1.0.0-beta.25"
```

Keep the `=` while StreamLog is a beta: the interface may still change from one beta to the next, and Cargo would take a later one by itself.
`cargo add streamlog-host@=1.0.0-beta.25` writes the line. Rust 1.85 or later. Nothing but StreamLog's own crates is pulled in. Never depend on the other crates
(`streamlog-pim`, `streamlog-core`, …): they are the inside and change with every version. https://docs.rs/streamlog-host, or `cargo doc -p
streamlog-host --open` in the host's own project, has every type with examples.

The steps are always the same:

1. **Read and check**: `Program::from_file("prog.kl1")?`, or `Program::from_text(text, Syntax::Kl1)?`. The error lists the messages of the
   checker with file, line, column and excerpt; printed with `{}` it looks like the output of `streamlog check`. A text can include
   modules of the library (`:- include(listkit).`), a file also other files and tables from files.
2. **Start**: `program.start(Options::new())?`. The run works on its own threads from then on. A program can be started as often as
   you like, also at the same time; a copy (`clone`) is a handle to the same program.
3. **Serve the events**, with `for event in run.events()` or with `run.next(timeout)`:

| `Event` | Meaning | What the host does |
| --- | --- | --- |
| `Output(channel, value)` | the program sent `value` on `channel` | consume it; `channel == "out"` compares |
| `Error(e)` | a task failed with `e` | log it; the run goes on |
| `Caught(e)` | a task failed in a group that reports it | nothing: the program knows |
| `Waiting` | nothing moves without an input | `run.offer("line", value)?`, or `run.stop()` when there are no more |
| `Halted(Outcome::Completed)` | `✓`: no task remains | done; there were errors if any `Error` came |
| `Halted(Outcome::Deadlocked)` | `δ` | `run.report()` says who waits on what |
| `Stopped(why)` | `Stop::Asked` after `stop()`; `Stop::Limit(_)`; `Stop::Fault(_)` | log it; a fault is a bug of StreamLog, to be reported at https://github.com/bojingler/StreamLog/issues |
| `Paused` | only with `Options::budget` | `run.resume(steps)` |
| `Input(..)`, `Note(_)` | with `Options::trace`; something to log | |

`Event` is open: a `match` needs a last case `_ => {}`. After `Halted` or `Stopped` the loop over `events()` ends by itself.

**Values.** `offer` takes anything that is `Into<Value>`: integers, `&str` and `String`, `Vec<T>` for a list, `BTreeSet<T>` for a set, `(A, B)`
for a `pair`. The other way: `i64::try_from(value)?`, `Vec::<String>::try_from(&value)?`. For your own data types:

```text
let circle = program.construct("circle", [2.into()])?;      // circle(2)
match value.view() {
    View::Constructor("circle", mut args) => { let r = i64::try_from(args.next().unwrap())?; … }
    View::Constructor(name, args) => …
    _ => …
}
```

`value.to_string()` writes a value as a program does, `program.read("line", "pair(42,done)")?` reads one at the type of a channel, and
`program.to_json("out", &value)?` and `program.read_json("line", text)?` do the same in JSON.

**Options** (each but `serve` has the default of `streamlog run`, which grants a program the clock, random numbers and its arguments without being asked):

| Option | Meaning | Default |
| --- | --- | --- |
| `workers(n)` | threads at most, each started when there is work for it | one per processor |
| `device(name)` | computes the bulk queries; refused at the start if it is not there | `cores` |
| `max_tasks(n)` | tasks at one time before `Stopped(Stop::Limit(_))` | 1,000,000 |
| `max_pending(n)` | events the host may leave unread before a task at an output waits | 65,536 |
| `budget(steps)` | pause after so many steps | none |
| `trace(true)` | inputs are events too, and the talk with the module `host` | `false` |
| `serve(services)` | what a program that includes `host` may do | nothing |
| `eager(true)` | replies of `host` at once, not only when nothing else moves | `false` |
| `on_event(f)` | `f` is called when there is something to read | none |

**The module `host`** (clock, files, TCP) is served by the crate. Everything is denied until it is granted by name, the clock too:

```text
Options::new().serve(Services::none().clock().read("data/").listen("127.0.0.1:7000"))
```

A complete host is in [references/host.rs](references/host.rs). Read it before writing one: the loop, inputs, a device, a query, and
the exit statuses of the command line.

Things to know:

- **An input is taken only while a task receives on its channel.** Otherwise `offer` returns `Error::NotReceiving` and nothing changes.
  Offering the next input at each `Waiting` always works. A host that offers at other times must be ready to be refused, and offer
  again.
- **A run that waits for input never ends by itself**: that is the language and no hang. Decide in the host when there are no more
  inputs, and call `stop()`. While a timer or the network can still move the run on, `run.is_served()` is `true`: then call `next` again
  instead.
- **An asynchronous host** gives `on_event` a function that wakes its task (a `Notify`, a channel), and then calls
  `run.next(Duration::ZERO)` until it gives `None`. The function runs on a thread of the run: it must not wait, and not use the `Run`.
- **Threads** may share a `Run` (`&Run` or `Arc<Run>`): one reads the events, others offer. Every event goes to one reader.
- **Dropping a `Run` ends it.** What it had sent and nobody read is lost; `stop()` keeps it readable.
- **Values may be as large as memory allows**; copying one costs nothing worth mentioning.
- **The first start compiles** and computes the relations of the bulk queries; `program.prepare(&options)?` does that ahead.
- **A limit on memory** is one for the process: `docs/integrations/rust.md`, *Embedding*.

## Asking a pure query from Rust

To ask a program's predicates a question, as `streamlog query` does, no `main` of your own is needed:

```text
for answer in program.ask("ancestor(\"ann\", Who)")? {
    println!("{}", answer.get("Who").unwrap());
}
```

The query is written as after `once`, in the program's syntax. The answers come in the order of the reference machine's search, with
duplicates, and each is found when it is asked for: `.next()` finds the first only. A search without an end is bounded by
`answers.search(steps)`, which gives `Found::Answer(_)`, `Found::End` or `Found::Paused`. Asking reads no file and compiles only the
program's text, so a program with large tables can be asked often. The query must be ground where a predicate wants an input, as
everywhere.

## From any other language: `streamlog run` over pipes

Start `streamlog run <file>` as a child process (add `--trace` to also see inputs, errors
and the outcome on standard output):

- read standard output line by line: each line is `c!v` (with `--trace`, also `c?v`, `err(e)`, `caught(e)`, and at the end `✓` or `δ`; a run that
  ends because its input ended, by a signal or at a limit, has no such last line, so wait for the end of the output and look at the status);
- or let it speak JSON, `--io json`: `{"channel": "c", "value": …}` in both directions, which most languages read without a parser of your own;
- write inputs to standard input as lines `c?v` (or `c v`). The runtime reads the next line
  only when the run is waiting, and delivers it only if a task is receiving on that
  channel at that moment; otherwise, and for malformed or ill-typed lines, it reports the
  line on standard error and skips it. While a timer of the module `host` is pending, the
  line waits instead, for the timer may bring the program to its receive (since 0.3.41).
  Writing ahead is therefore safe only when the lines come in the order in which the
  program receives them;
- close standard input to end a waiting run, or send SIGTERM to end a running one too: it
  prints what it had shown and exits with status 4 (keep reading its output until it ends:
  after 5 seconds it goes without its reports);
- read standard error for diagnostics and the deadlock report, and use the exit status
  (0–5 for runs, 64–73 for the tool) as the result;
- or let the run write a channel's sets to a file, `--write report=out.tsv` (also `.json`,
  `.jsonl`), and read the file when the run ends.

Values are printed canonically and without spaces outside strings (`{b,c,d}`, `pair("Web Shop",42)`), so a
line can be split at the first `!` or `?`.
