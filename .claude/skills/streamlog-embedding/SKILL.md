---
name: streamlog-embedding
description: Embed and drive StreamLog programs from a host application. In Rust, through the streamlog_pim::Machine API (load, check, compile, start, wait_event, offer inputs, inspect futures, deadlock report, interrupt, devices). From any other language, through the line protocol of `streamlog run` over pipes. Use this skill whenever someone wants to call StreamLog from Rust or another program, connect environment (Ext) channels to an application, feed inputs or collect outputs programmatically, or run @gpu all on a chosen device from code.
---

# Embedding StreamLog in a host application

A StreamLog program talks to the outside only through its environment channels (`Ext`).
The host plays the environment: it receives every `c!v` the program sends, and it may
offer an input `c?v` whenever a task is receiving on `c`. Only values of external types
cross: data, sets, `int`, `string`; never channels or futures.

There are two ways in. Pick by host language.

## From Rust: `streamlog_pim::Machine`

The crates are not on crates.io. Depend on a checkout of the StreamLog repository by
path (or by git, once you have access to the repository):

```toml
[dependencies]
streamlog-core    = { path = "../StreamLog/crates/streamlog-core" }
streamlog-syntax  = { path = "../StreamLog/crates/streamlog-syntax" }
streamlog-check   = { path = "../StreamLog/crates/streamlog-check" }
streamlog-pim     = { path = "../StreamLog/crates/streamlog-pim" }
streamlog-devices = { path = "../StreamLog/crates/streamlog-devices" }   # only to pick a device
```

Rust 1.85 or later, edition 2024. No other crates are pulled in.

The steps are always the same:

1. **Parse**: `streamlog_syntax::load(src, Syntax::Kl1 | Syntax::Formal)` returns a
   `Program` or diagnostics (`Display`). `Syntax::of_path(path)` picks the syntax by file
   extension. Text may include modules of the standard library (`:- include(listkit).`).
   A program that includes files is read from its file: `streamlog_syntax::load_file(path)`
   returns the program and its warnings, and resolves each include line relative to the
   including file; `load_in(src, syntax, Some(path))` does the same for text you already
   read from `path`. A diagnostic about an included file carries its name in `Diag::file`,
   and `d.located("prog.kl1")` prints it in front, as `streamlog check` does;
   `streamlog_syntax::excerpt(src, line, col)` gives the source line with a mark under the
   column, and `prog.sources.spot_at(&e.place, e.at.as_ref())` where a checker error
   stands: at the action or atom it is about, else where its place
   begins (`prog.sources.spot(&e.place)`).
2. **Check and elaborate**: `streamlog_check::elaborate(&mut prog)`. It type-checks the
   program and expands its operator and list notation (`X + 1`, `if X > 0, … then`,
   `[H | T]`) in place into the calls of the built-ins that run; the diagnostics speak of
   the notation as written. Never skip it: the runtime trusts that the program is
   well-typed. `check_program(&prog)` only checks (it elaborates a copy), and
   `streamlog_pim::load` elaborates a program that still has notation; the reference
   machine `streamlog_psi` takes only an elaborated one.
3. **Compile**: `streamlog_pim::load(&prog)` computes `ext(p)` of the eligible predicates and
   returns the code. `load_with(&prog, &|rules| streamlog_devices::extensions(name, rules).map(|e| e.ext))`
   computes them on a device instead.
4. **Start**: `Machine::start(code, config)` with a `Config` (below). The run starts at once,
   on its own worker threads.
5. **Serve events** in a loop with `wait_event()` (or `next_event(timeout)`):

| `Event` | Meaning | Host action |
| --- | --- | --- |
| `Label(Label::Out(c, v))` | the program sent `v` on `c` | consume it |
| `Label(Label::Err(e))` | a task failed with `e` | log it; the run goes on |
| `Quiescent` | nothing can move without the environment | `offer(&c, &v)` an input, or `interrupt()` to end the run |
| `Halt(Outcome::Completed)` | `✓`: no task remains | done; errors happened if any `Err` came |
| `Halt(Outcome::Deadlocked)` | `δ` | `deadlock_report()` says who waits on what |
| `Stopped(Stop::Resource(_))` | the task limit was hit | report it |
| `Stopped(Stop::Fault(_))` | an internal check failed | a StreamLog bug; keep the program |

After `Halt` or `Stopped`, nothing more comes.

Other calls on `Machine`:

- `offer(&channel, &value) -> Result<(), String>`: refused, with nothing changed, unless a task
  is receiving on the channel and the value has its payload type. Build values with
  `streamlog_syntax::parse_value(&prog, "pair(42,done)")` and channel names with
  `Symbol::new("inp")`.
- `offer_if_receiving(&channel, &value) -> Result<bool, String>`: for a host that offers while the
  run goes on. `Ok(false)` means that no task took it and the input is still yours: a task that
  `receiving()` has just named may have been removed with its group since.
- `receiving()`: the environment channels a task is receiving on (stable while quiescent).
- `inspect(&φ)`: the state of a future bound by the `ν` prefix of the initial process
  (`FutState::None`, `Some(v)` or `Err(e)`).
- `trace()`: the visible labels so far, inputs included, if the run keeps them
  (`Config { trace: true, .. }`, or `Config::traced()`); empty otherwise.
- `interrupt()`: ends the run from outside; returns whether it was waiting and whether an
  `err` had been emitted. Needs `&mut self`.
- `device_diagnostics()`: what a device failed on, if a batch had to fall back to `cpu`.

`Config` (all fields public; start from `Config::default()`):

| Field | Meaning | Default |
| --- | --- | --- |
| `workers` | worker threads at most, each started when there is work for it | number of cores |
| `quantum` | transitions per turn before a task yields | 256 |
| `max_tasks` | live tasks before a resource stop | 1,000,000 |
| `jitter` | `Some(seed)`: random turn lengths, to shake out schedule assumptions in tests | `None` |
| `batch` | `Some(Policy { size, timeout })` batches `@gpu all`; `None` evaluates each at its own step | size 256, timeout 1 ms |
| `engine` | `Some(streamlog_devices::engine(name, &code.extensions(), code.instances())?)` evaluates batches on a device (`instances` are the relation instances that requests may name, computed at the request on that device; the default engine computes them on the CPU) | `cpu` |
| `record` | test mode only | `None` |
| `trace` | keep every visible label for `trace()` (a long run should not) | `false` |
| `collect` | reclaim unreachable futures and channels when their table has doubled and grown by at least this many; a pure search gives back unreachable frames once it holds four times as many cells; `None` never | 65,536 |
| `max_pending` | outputs the host may leave unread before a task at an output waits; `None` no bound | `None` |

A complete host, which compiles against the crates and runs on `cpu` and `metal`, is in
[references/host.rs](references/host.rs). Read it before writing a host: it shows the
event loop, input offering, device selection and the exit statuses used by the command
line (0–5 for runs; 65 rejected, 69 device unavailable, 70 internal).

Things to know:

- `wait_event()` blocks without limit, because a StreamLog run has no time limit. Use
  `next_event(timeout)` when the host must stay responsive.
- To bound a run by work rather than by time, give it `Config { budget: Some(n), .. }`: it
  takes exactly `n` transitions, then `Event::Paused` comes with every task held at a safe
  point. `resume(m)` grants `m` more, `set_budget(m)` sets the budget to exactly `m`,
  `hold()` pauses it at once whatever is left, and `budget_left()` says what is. A pause is
  no outcome: the run goes on when it gets more. With a budget no search is split across
  workers, and on one worker the point of every pause is the same in every run.
- A host that runs for days should read the events as they come: without `max_pending`,
  outputs it does not take accumulate. Set `max_pending: Some(n)` if it may fall behind.
  Futures and channels that nothing reaches are reclaimed by themselves (`collect`).
- A run that waits for input never ends by itself (that is the semantics, not a hang).
  Decide in the host when the environment is done, and call `interrupt()`.
- Inputs can be offered only while a task is receiving. To queue inputs ahead, keep them
  in the host and offer the next one at each `Quiescent`.
- A value you `offer` may be as deep as memory allows (a list of a million elements is
  fine), and so may the values a run sends back: nothing walks them recursively. The same holds
  for a value read from text (`parse_value`, an input line), as `cons(1,cons(2,nil))` or as `[1,2]`.
- A run has no memory limit unless the host installs one: put
  `#[global_allocator] static MEMORY: streamlog_memory::Counting = streamlog_memory::Counting;`
  in the host and call `streamlog_memory::set_limit(Some(bytes))`. A run then stops with
  `Event::Stopped(Stop::Resource(_))` when it passes seven eighths of the limit, as
  `streamlog run --max-memory` does. The limit is for the whole process.
- `load_formal`, `load_kl1`, `check_program`, `elaborate` and `load` run on a large stack of their own,
  so any thread may call them. `load_with` does not: for a program near the nesting limit
  (10,000 levels), call it inside `streamlog_core::deep(|| …)`.
- To write a value the way `streamlog run --write` does, use `streamlog_syntax::write`:
  `shape(&prog, payload_type, format)` says whether a channel's values are rows,
  `rows_text(value, &columns, format, Layout { decimals })` gives TSV, JSON or JSON Lines
  text, `value_json(&prog, value, ty, layout)` any value as JSON, and
  `streamlog_syntax::data::encode(text, encoding, mark)` the bytes in UTF-8, UTF-16 or
  UTF-32. Rationals come out exact (`12.5`, `1/3`) unless `decimals` is set.

## Asking a pure query from Rust

To ask a program's predicates a question without a `main` of your own, as `streamlog query`
does, load it with the query and drive the answers one at a time:

```text
let (mut prog, vars) = streamlog_syntax::load_query(&src, Syntax::Kl1, Some(path), "ancestor(ann, Y)")?;
streamlog_check::elaborate(&mut prog)?;              // the query is checked like a clause
let mut answers = streamlog_pim::Answers::new(streamlog_pim::load(&prog)?)?;
loop {
    match answers.next(1 << 16) {                     // at most this many engine steps
        Next::Answer(values) => { /* values[i] is the value of vars[i] */ }
        Next::Exhausted => break,
        Next::Paused => {}                            // not found yet: decide whether to go on
    }
}
```

The query is written as after `once`, in the program's syntax; `vars` are its variables in
order of first occurrence (`_` excluded). Answers are ground values, in the order of the
reference machine's search, with duplicates. `answers.more()` after an answer says whether
the search has an alternative left. A search without end only ever returns `Paused` or
answers: bound it by the steps you give. Diagnostics about the query carry the file name
`<query>` (`streamlog_syntax::QUERY_FILE`).

## From any other language: `streamlog run` over pipes

Start `streamlog run <file>` as a child process (add `--trace` to also see inputs, errors
and the outcome on standard output):

- read standard output line by line: each line is `c!v` (with `--trace`, also `c?v`,
  `err(e)`, and finally `✓` or `δ`);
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

Values are printed canonically and without spaces (`{b,c,d}`, `pair(42,done)`), so a
line can be split at the first `!` or `?`.
