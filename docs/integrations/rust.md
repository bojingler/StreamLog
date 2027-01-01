# In a program in Rust

The crate **`streamlog-host`** (`crates/streamlog-host`, since `1.0.0-beta.8`) runs a program inside another one, without the line protocol: it hands over what
the program sends, takes the inputs, and gives the answers to queries. Clock, files and network are open to the program only as far as the host grants
them. It is on [crates.io](https://crates.io/crates/streamlog-host):

```toml
[dependencies]
streamlog-host = "=1.0.0-beta.25"
```

The `=` keeps an update from changing the interface under a host while this is a beta. The other crates named `streamlog-…` there are the inside
of this one and of the command line, and promise nothing. The [pages of the crate](https://docs.rs/streamlog-host) say everything, with examples that are
tested; in a clone `cargo doc -p streamlog-host --open` shows them.

| Type | What it does |
| --- | --- |
| `Program` | `from_file(path)` and `from_text(text, syntax)` read and check a program, or give the messages of the checker, each with its place and excerpt. `start(options)` runs it, `ask(query)` asks it a query ([*Queries*](../reference/queries.md#queries)). `read`, `read_json` and `to_json` read and write a value at the type of an environment channel, `construct` applies a constructor. `prepare(options)` compiles ahead of the first start |
| `Options` | `workers`, `device`, `max_tasks`, `max_pending`, `budget`, `trace`, `eager`, `serve`, `on_event`. What is not given is the default of `streamlog run` |
| `Run` | `next(timeout)` gives the next event, `events()` all of them until the run is over. `offer(channel, value)` gives an input, `receiving()` says which channels take one now. `stop()`, `resume(steps)`, `report()`, `is_served()`, `is_over()` |
| `Event` | `Output(channel, value)`; `Error(value)` and `Caught(value)`; `Waiting`: nothing moves without an input; `Halted(outcome)`; `Stopped(why)`; `Paused` with a budget, `Input` with `trace`, and `Note` |
| `Answers` | The answers to a query, as an iterator. `search(steps)` looks for the next one for so many steps at most |
| `Value` | From and into `i64`, `String`, `Vec<T>` for lists, `BTreeSet<T>` for sets, `(A, B)` for `pair`; `view()` looks into any other |
| `Services` | What a program that includes the module `host` gets: `clock`, `random` or `seed`, `arguments`, `environment`, `read`, `write`, `listen`, `connect`. All is denied until it is granted, the clock and random numbers too |
| `Error` | Why something was refused |

```rust
use streamlog_host::{Event, Options, Program};

let program = Program::from_file("sum.kl1")?;
let run = program.start(Options::new().workers(8))?;
let mut inputs = [5, 6, 7].into_iter();
for event in run.events() {
    match event {
        Event::Output(channel, value) => println!("{channel}: {value}"),
        Event::Waiting => match inputs.next() {
            Some(n) => run.offer("line", n)?,
            None => run.stop(),
        },
        _ => {}
    }
}
```

- **Every way of waiting.** A host that has nothing else to do loops over `events()`; one that has calls `next` with a time. One with
  a loop of its own, asynchronous for example, gives `on_event` a function that wakes this loop, and then calls `next` without
  waiting until it gives nothing. No library is chosen for it. Threads may share a `Run`: one reads, another offers.
- **An input is taken when a task receives.** `offer` refuses it otherwise, with `Error::NotReceiving`, and nothing changes. It need not
  wait for `Waiting`, but then it must be ready to be refused: a task that `receiving()` has just named may have been removed with its
  group.
- **`Waiting` with a timer running.** `is_served()` says whether a timer or the network can move the run on by itself. A host that has no
  more inputs waits on in that case, and otherwise ends the run.
- **A program is compiled at its first start**, once for each device, whatever the number of runs. The relations of its bulk
  queries are computed then, on the device that the options name.
- **`ask` reads no file.** The query is asked of the program as it was read. A program without an initial process can be asked, and only
  `start` refuses it. A search without an end is bounded with `search(steps)`.

**What is promised.** `streamlog-host` alone is the interface for hosts. From `1.0.0` on it follows semantic versioning; until then a
beta may change it, and the CHANGELOG says so. `crates/streamlog-host/interface.txt` lists all of it, and a test holds the crate
to the list. The other crates are the inside of StreamLog and may change with every version. `streamlog run` is a host of this
kind itself; what it needs beyond the interface, for its reports, is in the module `inside`, which is not promised either.

**A limit on memory** belongs to the process and not to a run, so it is not among the options. A host that wants that of the
command line installs the allocator of `streamlog_memory` (`#[global_allocator] static MEMORY: streamlog_memory::Counting =
streamlog_memory::Counting;`) and calls `streamlog_memory::set_limit(Some(bytes))`: a run then ends with `Stopped(Stop::Limit(_))` when
the memory in use passes seven eighths of the limit (or the point set with `set_soft_limit`), and an allocation that would pass the
limit fails, which aborts the process unless `exit_at_limit` asked for an exit instead. Like all other crates, this one is not
promised.

**Below the interface**, for the tests and tools of this repository: `streamlog_syntax::load_file` and its relatives read a program,
`streamlog_check::elaborate` checks it and expands its notation, `streamlog_pim::load` compiles it, and `streamlog_pim::Machine` runs it under
a `Config`, which also has what only tests set (`jitter`, `record`, `recording`). `streamlog_pim::ControlledRun` is the controlled
harness of §5.1, whose `Batching` says how the requests of `@gpu all` are grouped. Their source describes them. The passes
over a program recurse once per level of its nesting; those named here run on a stack of their own that holds the deepest program the
parsers accept (`streamlog_core::deep`), except `load_with` and the reference machine. Values are walked without recursion
everywhere, whatever their depth.
