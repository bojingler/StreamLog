---
name: streamlog-run-and-test
description: Run, debug and test StreamLog programs with the `streamlog` command line or the tools of the workspace server `streamlog mcp`. Covers check, run (the parallel runtime), ref run (the reference machine), ref explore (every interleaving), query (ask a pure query, answers one at a time), explain (why an answer holds), the server's tools (check, definitions, define, remove, query, run, explore, test, next, live runs with start/offer/events/stop, and the reference machine stepped by ref_start/ref_step/ref_state), --trace, feeding inputs to environment channels, exit statuses 0–5 and 64–73, writing results to files (--write, TSV/JSON), deadlock reports, err(fail) and poisoned futures, comparing schedules, and regression tests with `% events:` expectations through `streamlog test`. Use this skill whenever a .sl or .kl1 program has to be executed, a run hangs, deadlocks, fails or behaves differently between runs, someone asks what an exit status or diagnostic means, or a StreamLog program needs tests.
---

# Running, debugging and testing StreamLog programs

## Commands

The file always comes first; options follow it (`streamlog run prog.kl1 --trace`, not
`streamlog run --trace prog.kl1`, which is a usage error).

| Command | What it does |
| --- | --- |
| `streamlog check <file>` | parse and type-check; status 0 or 65. Also warns, on standard error, about a named variable that occurs only once in its clause (`file:line:col: warning: …`); warnings leave the status at 0. A program of several files is checked from the file with `main`; a message about another file starts with its name |
| `streamlog run <file> [options]` | run on PIM, the parallel runtime |
| `streamlog ref run <file> [options]` | run on PSI, the reference machine: one transition at a time, validating the state after each. Both machines run the negated calls and aggregates of specification v0.12, and `tabled all` and `@gpu all` over the predicates that only v0.12 makes eligible |
| `streamlog ref explore <file> [options]` | run a small program under **every** schedule on PSI: all its traces, what led to each deadlock and who waits for what (`--moves` for every move by rule), and a fair run that never ends if there is one, as a schedule into a cycle and the cycle |
| `streamlog replay <file> <record>` | check a run recorded with `run --record` against the reference machine (below) |
| `streamlog query <file> '<query>'` | ask the program a pure query and print every answer, `Y = bob`; without a query, a `?-` prompt where `;` asks for the next answer (below) |
| `streamlog fmt <file> --kl1 \| --formal \| --ascii` | print the program in another syntax. Without one of them it prints the formal syntax, for a `.kl1` file too |
| `streamlog test <file or directory>…` | hold programs to the `% events:` and `% expect-error:` lines written in them, on both machines |
| `streamlog fmt <file> --expand` | print the program that runs: operators, conditions and lists expanded into built-in calls, generated predicates and `cons`/`nil`, head patterns into equations and clause sets into chains of `if`, and every included file and library module, in the order they were read; combine with `--kl1`, `--formal` or `--ascii`. Without `--expand`, `fmt` prints the file it is given, with its include lines and its comments (`% events:` and `% input:` lines too), each before the item it preceded; a comment inside a clause moves to before the next item. `--expand` prints no comments |
| `streamlog devices` | list devices for `@gpu all` and which this machine has |
| `streamlog --version` | the version and its stage (`beta`; `alpha` before `1.0.0-beta.1`), the commit it was built from, the specification it implements, the devices built in: quote it in a bug report |

Options of `run`: `--trace`, `--workers <n>` (default: number of cores), `--quantum <n>`
(transitions per turn, default 256), `--max-tasks <n>` (default 1,000,000: the tasks that
exist at one time; a parent that waits for its children counts as long as it waits. A tree of tasks is worked off branch by branch, so few of
them exist at once, and one of depth 20 needs no option; tasks that really wait all at once cost about 1 KB each),
and for bulk queries `--device`, `--batch`, `--flush` (see streamlog-bulk-queries).
`run --record run.rec` records a run of the parallel runtime, and `streamlog replay <file>
run.rec` checks it on the reference machine: status 0 if the run is an execution the
specification allows, status 1 with the first step it cannot follow if not. Use it when a
`run` printed something you believe it should not: if the replay passes, the program
allows that output, and the cause is in the program, not the runtime. It works for every
program, ends, groups and the module `host` included (host replies are recorded as inputs).
`run --counters` reports at the end what the run did: calls and spawns per procedure,
messages per channel, outputs, transitions, and how turns ended, and for a program with
relation arguments where the instances that `@gpu all` asked for were computed (on the device, by which way, or on the CPU). Use it to find the procedure that does the work or the channel that
carries the traffic; `run --batches`
lists the batches of `@gpu all` requests (streamlog-bulk-queries). `run --inspect <ms>`
lists every task and what it waits for, every `<ms>` milliseconds while the run goes on, and
once while the whole run waits for an input:
use it on a run that seems stuck or slow, to see where its tasks stand.
Options of `ref run`: `--trace`, `--schedule round-robin | random:<seed>`,
`--max-steps <n>`, `--no-validate`, `--steps`. Every command also takes `--max-memory <MiB> | none`
(default: four fifths of the memory of the machine or the container).

Both `run` and `ref run` take `--io json`: each output is then a JSON line
`{"channel": "out", "value": [1, 2]}`, and each input line is read in the same form, at
the channel's type (`{"channel": "ask", "value": {"rat": "7/3"}}`, `"a"` for a string or
for a constant, `{"some": [3]}` for a constructor). Use it when another program produces
the inputs or reads the outputs. With `--trace`, inputs (with `"input": true`), errors, caught
failures and the outcome are JSON lines too: `{"err": "std::fail"}`, `{"caught":
"std::fail"}`, `{"outcome": "✓"}`.

**Rationals in JSON are exact, and come in two forms.** One with a finite decimal is written
as a number with all its digits (`0.5`, `3`), any other as `{"rat": "1/3"}`; there is no
option to tag them all. So one channel may carry both, and the reader must take both, the
numbers as decimals and not as binary floating point, which would round them. On input a
`rat` channel takes a JSON number or `{"rat": "n/d"}`, always with a denominator (`"2/1"`, not
`"2"`), and no bare string.

Inputs are read only when the run waits (quiescent), so a run is reproducible from its
input lines. A run that waits for a timer of the module `host` waits too: a line that comes
then is taken if a task receives on its channel, and otherwise stays until one does, with
the lines behind it (since 0.3.41). If no timer is pending, a line that no task receives on
is reported and skipped. `--inputs eager` offers each line as soon as a task receives on its
channel, also while other tasks still compute: use it for a program that must react
before it is idle, and expect runs to differ from one to the next.

A program that includes the library module `host` gets the time, timers, random numbers,
its arguments and environment variables from `run` and `ref run`:

```kl1
:- include(host).
:- ext out : ch(int).

main :- host::start(K), host::random(K, 6, X), out ! X.
```

`host::now(K, T)`, `host::after(K, Ms, F!)` (spawn it to race a timer), `host::random(K,
N, X)`, `host::args(K, L)`, `host::env(K, Name, Y)`, `host::read_file(K, Path, Y)`,
`host::write_file(K, Path, Text, Y)`, `host::append_file`, `host::list_dir`, and the
cancellable timer `host::alarm(K, Ms, Name, F!)` with `host::cancel(K, Name)` all go
through the one server that `host::start(K)` spawns; pass `K` to every task that asks.
Options: `--seed n` repeats the random numbers (the run prints the seed it used), `-- a b`
passes arguments, `--allow-env` lets the program read environment variables, and
`--allow-read path` / `--allow-write path` grant a single file, or a directory with everything
below it (neither `..` nor a symbolic link leads out). Without a grant the reply is `host::failed("not allowed")`:
match it like any other reply, `host::text(S)` or `host::failed(Why)`. The grants and the
program's paths are relative to the directory the command runs in. Grant the file that the
program needs (`--allow-read notes.txt`) rather than its directory; a file to write need not
exist yet.

TCP needs grants too: `--allow-listen 127.0.0.1:7000` for `host::listen`, `--allow-connect
example.org:7000` for `host::connect`, each repeatable, `*` for any port; an address is
compared as it is written, so `localhost` does not grant `127.0.0.1`. `--max-connections n`
(256) limits how many are open: further clients wait, unanswered, until one closes. Run a server with `--inputs eager`, or a long computation for
one connection holds up the others; it goes on when standard input has ended, and SIGTERM or
Ctrl-C ends it with status 4. For a test let the program listen on port 0 and print the
address it got. Nothing is encrypted: keep a server on the loopback interface, behind a proxy
with TLS. The types of all of them are in streamlog-programming
(`references/syntax.md`, *The module `host`*).

Replies are inputs: they arrive when the run waits, so a timer races work that itself waits
for the host or for inputs. If the work computes without a pause, the timer is seen only
afterwards, unless the run has `--inputs eager`. The end of standard input does not end a run
whose timers are still pending: a service that lives on timers runs with `< /dev/null` and is
stopped by a signal. When a group removes a task that used the host, the run shows
`caught(poisoned(aborted))` from the module, and `caught(closed)` for a reply the task was
still waiting for; neither is an error of the run. The other tasks keep the host, and a timer
the task waited for is cancelled.

In `streamlog test` the lines `% host-…:` of the file say what the program finds: the clock, files,
arguments, connections (*Testing a program that uses the host*, below). Nothing outside the
test is touched, so run the program once with its grants too.

If `streamlog` is not on the PATH, `cargo install streamlog --version 1.0.0-beta.20` builds it from
crates.io and puts it there (the version has to be named while StreamLog is a beta). In a checkout of the
repository `cargo build --release` leaves it at `target/release/streamlog`. Rust 1.85 or later is the only requirement.

Without the command line, `web/` in the repository is a page that does `check`, `ref run`
and `ref explore` in the browser, with the same texts and exit statuses, input lines
included (`sh web/build.sh`, then serve `web/` over HTTP, even locally: a browser starts
no worker from a file). It has no parallel runtime and no devices, includes only the
standard library, and refuses programs nested more than about a thousand levels deep
(status 70), which the command line takes.

## What a run prints

- **Standard output:** one line per output event `c!v` on an environment channel, values
  in canonical form (`pair(42,done)`, `{b,c,d}`). With `--trace`, the full visible trace
  instead: `c!v`, inputs `c?v`, `err(e)`, `caught(e)`, and the outcome `✓` or `δ` at the end. A run
  ends with `✓` when no task is left, even if messages are still in mailboxes: a ring or
  pipeline may leave its last stop message unread.
- **Standard error:** `err(e)` and `caught(e)` (without `--trace`), the deadlock report,
  ignored inputs, and all other diagnostics. `caught(e)` (specification v0.13) is a failure
  of a member of a group, which its group caught: it is not an error of the run.
- **Standard input:** one input event per line, `c?v` or `c v`. A line is read only when
  the run is *waiting* (nothing can move without the environment). Blank lines and lines
  starting with `%` are skipped. A malformed line, an unknown channel, a channel nobody is
  receiving on, or a value of the wrong type is reported and skipped, never delivered. The
  exit status does not show it: look at standard error if the inputs come from elsewhere.

## Writing results to files

`run` and `ref run` can write what a channel carries to a file instead of printing `c!v`:

```text
streamlog run reach.sl --write report=reach.tsv          # a set of rows, tab-separated
streamlog run reach.sl --write report=reach.json         # rows as [["a","b"], …]; any other value as JSON
streamlog run reach.sl --write report=- | sort | head    # rows on standard output
streamlog run prices.sl --write totals=t.tsv --decimals totals=2 --encoding totals=utf-16le
```

- The format comes from the extension (`.tsv`/`.tab`, `.json`, `.jsonl`/`.ndjson`) or
  `--format c=tsv|json|jsonl`. TSV and JSON Lines need a channel of type `set(τ)` with `τ`
  a row: `int`, `rat`, `string`, a data type of constants, or a one-constructor type like
  `pair(node,node)` whose arguments are such types (they become the cells). A `.json` file
  takes any value. The options are checked before the run; a mismatch is status 64.
- Each value sent replaces the file; `--append` keeps all of them (not for `.json`).
  Other channels still print their lines; `--trace` still prints everything.
- A written set of rows reads back as a table (`table t : … from "reach.tsv"`), the same set, unless it was rounded with `--decimals`. So it
  has no header line, and its cells are written as a table reads them: strings as their
  text without quotes (`Web Shop`, with `\t`, `\n`, `\r`, `\\` for those characters),
  constants by name, numbers as numerals; in JSON, strings and constants as JSON strings.
  Rows come in canonical order.
- Rationals are exact: `12.5`, `-0.125`, and `1/3` (`{"rat": "1/3"}` in JSON) when no finite
  decimal exists. `--decimals c=2` gives fixed places (`12.50`, `0.33`), rounded half to
  even; only use it when a rounded figure is what you want.
- UTF-8 without a byte order mark by default; `--encoding c=utf-16le` (and `-be`,
  `utf-32le`, `utf-32be`) writes with a mark. `--crlf` for Windows line ends.

## Exit statuses

| Status | Meaning |
| --- | --- |
| 0 | successful: `✓`, no `err` (a `caught(e)` does not count) |
| 1 | completed with errors: `✓`, and some task failed |
| 2 | deadlocked: `δ`, no `err`; a deadlock report precedes the exit |
| 3 | deadlocked with errors |
| 4 | terminated from outside: standard input ended while the run was waiting (and no timer of the host was pending), or SIGTERM or Ctrl-C stopped it (no outcome) |
| 5 | resource stop: `run` hit `--max-tasks`; `ref run` hit `--max-steps`, or a task's process or search goal nested more than 50,000 levels (deep non-tail recursion); either hit `--max-memory` |
| 64 | usage error (for example options before the file) |
| 65 | the program was rejected by the checker |
| 66 | the file could not be read |
| 69 | the requested device is not available on this machine |
| 70 | an internal check failed: a bug in StreamLog, worth reporting with the program |
| 73 | a file of `--write` or `--record` could not be written (no such directory, no permission, disk full, or a row that the format cannot hold) |
| 141 | the reader of standard output closed it early (`streamlog run p.sl \| head -1`): the command ended quietly, as after a broken pipe |

A program that nests more than 10,000 levels (a list of 10,000 elements written out as `cons(…)`,
say; `[1,2,…]` is one level) is rejected with status 65 and a message saying so; terms that a run
builds and the values of input lines have no such bound, except memory (with `--io json` a value has at most 1,000 levels of arrays and objects, two for each constructor). Every command takes
`--max-memory <MiB>` (or `none`; the default is four fifths of the memory of the machine, or of the container it
runs in): a run that uses too much stops with status
5 and says so. A program that grows by mistake meets the default late on a large machine, so
set a lower one while you develop. For programs you do not trust, set it, and `--max-tasks`, to what you can
spare.

A run that never halts and never waits has no status; it goes on until it is stopped.
Stop it with SIGTERM or Ctrl-C: it prints what it had shown, says where it stood, gives its
`--counters` and `--record`, and ends with status 4 (within 5 seconds, else without its
reports; a second signal ends it at once). Don't use SIGKILL first, which loses all of that.
`run` has no step or time limit. To bound a suspect program, use
`ref run <file> --max-steps 1000`.

## Asking queries

`streamlog query` tries out the predicates of a program without writing a `main` for them,
as a Prolog prompt does:

```text
$ streamlog query family.kl1 'ancestor(ann, Y)'
Y = bob
Y = cid
Y = dot
$ streamlog query family.kl1 'listkit::split(X, Y, [1, 2])' --answers 2
X = nil, Y = cons(1,cons(2,nil))
X = cons(1,nil), Y = cons(2,nil)
$ streamlog query family.kl1 'ancestor(cid, _)'
no
```

- A query is what follows `once`: atoms separated by `,` (KL1-flavoured) or `.` (formal),
  in the syntax of the file, with operators and list notation; a final `.` is allowed in
  KL1. Its variables are those a clause head would have: capitalised in KL1, undeclared
  identifiers in the formal syntax. `_` is not shown.
- It is checked like a clause whose head lists the variables, all outputs. So every answer
  must ground every variable, and inputs must be given: `listkit::append(X, [1], [1, 2])`
  is refused (`append` wants its first two arguments), while `listkit::split(X, Y, [1,2])`
  enumerates. Where nothing fixes a type, ascribe it: `listkit::length(([] : list(int)), N)`.
- A library predicate needs its module included in the program; the message says which
  include line.
- `query` searches top-down, as `once` and `all` do. On a left-recursive relation
  (`path(X, Y) :- path(X, Z), edge(Z, Y)`) or a cyclic graph it never finds the end and goes on
  up to the memory limit; `--max-steps <n>` ends it before (status 5). If the predicate is a relational one (GPU-eligible), ask `streamlog explain` (below), which
  evaluates it bottom-up and gives every answer with `'path(a, Y)'`.
- Answers come one at a time, in depth-first order with duplicates, exactly as the
  reference machine's search yields them. `yes` answers a query without variables; `no`
  says there is none. Status 0 with an answer, 1 without, 65 refused.
- A search without end keeps printing (or keeps searching): bound it with `--answers <n>`
  or `--max-steps <n>` (status 5).
- Without a query, `streamlog query <file>` reads queries from standard input, one per
  line, after `?- `. After an answer, type `;` for the next or Enter to stop (`yes`); `no`
  means no further answer. The file is read again for each query, so edit and ask again.

## Explaining an answer

`streamlog explain <file> '<query>'` shows why each answer of a query over GPU-eligible
predicates (tables, all-output Datalog rules, tests) holds: one derivation, the same on
every run and device, with each clause and table row located by file and line (rows read
from a file at their line there). The query is written as for `streamlog query`: one atom,
or several separated by `,` (`.` in the formal syntax), with variables.

```text
$ streamlog explain reach.sl 'path(a, d)'
path(a, d)            clause 2 of path, reach.sl:6
├─ edge(a, b)         table edge, reach.sl:3
└─ path(b, d)         clause 2 of path, reach.sl:6
   ├─ edge(b, c)      table edge, data/edges.tsv:2
   └─ path(c, d)      clause 1 of path, reach.sl:5
      └─ edge(c, d)   table edge, data/edges.tsv:3
```

Use it when a `tabled all` or `@gpu all` returns a row you did not expect: the tree shows
which clause and which facts produced it. With variables (`'path(a, Y)'`) every answer is
explained in order (`--answers <n>` for the first n); `--json` gives one JSON line per
answer for tools. No answer prints `no` (status 1) and, on standard error, why: the atom
that matches no row, or that the atoms match rows separately but never together.

- **Which derivation.** The one of least *stage*: the fewest rounds of bottom-up evaluation
  (the shallowest tree, not the one with fewest nodes); of the clauses that derive the atom
  in that round, the first in the file; of its instances, the one whose premises come first
  in canonical order. An ambiguous answer (two parses of a sentence) is explained once, by
  that derivation; to see a part of another one, explain an atom only that one uses
  (`'chart(np, 3, 8)'`).
- **Why not, when a negated call removes the answer.** `explain auth.kl1 'allowed("bob", "read", "plan.txt")'`
  says only that no row of `allowed` matches. Explain the parts as one query instead: the
  positive premises and the negated atom, `'granted("bob", "read", "plan.txt"), denied("bob", "read", "plan.txt")'`,
  which shows the grant and the deny row that overrides it.
- **Negated calls and aggregates.** A negated call in a derivation is a leaf, `¬dst(a)` with `no row of dst`; an aggregate shows its
  value, `count{y | path(a, y)} = 3`, with the rows it ranges over below it.
- **What it does not explain.** A predicate that is searched from the top down: one with an input parameter that is not a relation, or whose
  clauses build structures or take them apart, as `append` on lists does. The query is refused with the condition it misses (status 64), and
  no GPU has to do with it. `streamlog query` gives the answers of such a predicate, and `ref_step` of the workspace server shows its search step by step.

The workspace server has the same as its tool `explain`, bounded by a `budget` of derived atoms.

`streamlog plan <file> '<query>' [--device d]` shows how the bulk engine evaluates the
same kind of query, but for those that pass sets to relation arguments: components, the steps of each rule, and the rows, inferences and time of
every round. `streamlog run <file> --bulk-report` writes that report for the evaluation at
load to standard error.

## The workspace server: `streamlog mcp`

When the plugin `streamlog` is installed and `streamlog` is on the `PATH`, the same work can
be done through the server's tools (`mcp__plugin_streamlog_streamlog__…`), which keep state
between calls and return data rather than text. Prefer them over the shell when:

- answers of a query are wanted a few at a time (`query`, then `next` with the handle);
- a run should be watched in parts: `run` with a `budget` of transitions pauses, `next`
  goes on, and on one worker it pauses at the same point every time;
- a definition is to be changed: `define` writes the file only if the whole program from
  `program` (its root file) still checks, and says what it did (`declaration replaced`,
  clauses removed and added, the lines); `remove` refuses to delete what is still called.
  Read the file afterwards rather than assuming its layout; tell the user that these writes
  bypass the editor's change tracking.

- a program talks with its environment: `start` runs it and leaves it *waiting* on its
  input channels; `offer` gives it one input at a time (`inp?5`) and returns what it sent
  back; `inspect` lists its tasks and what each waits for, between calls, without
  ending it; `stop` ends it, and on the parallel runtime also says what the run did: calls
  per procedure, messages per channel, transitions. This is the way to try a server or
  an interactive program, but not one that includes the module `host`: nobody answers its requests there, so use `streamlog run`, or `streamlog test` with
  `% host-…:` lines.
- a deadlock or a strange interleaving needs explaining: `ref_start`, then `ref_step` by
  task (`0.R`), by rule (`R-RECV`) or in turn, shows each transition with the rule of the
  specification that took it, and the state after it (every task, what it waits on, the
  mailboxes and futures, and whether the state is well-typed). `input` gives R-IN its value.

Each call of `run`, `start`, `offer`, `events` or `next` ends in one of these states:
`halted` (status 0 to 3), `stopped from outside` (the inputs given ran out, 4),
`resource stop` (5), `paused` (no status: give `next` or `events` a new budget), or, for a
live run, `waiting` (no status: `offer` an input). A result with `reproducible: false` was ended by the
backstop of time; rerun with a smaller budget to get a point that repeats. `explore` says
`complete: false` when a bound cut it off: then its `none` proves nothing. Events come as
`--trace` prints them, so they can be copied into `% events:` lines. Every call is written
to `.streamlog/transcript.log`, which the user can follow with `tail -f`. Paths are relative
to the project; files outside it are refused.

## Reading diagnostics

A message about a program names the file, line and column and shows the line, with a mark
under the column:

```text
bad.kl1:4:29: warning: `Z` occurs only once in its clause; write `_` if nothing else needs it, or check its spelling
  4 | likes(X, Y) :- likes(Y, X), Z = 1.
    |                             ^
```

A type, mode or linearity error names a place (`clause 2 of p`, `clause of q`, `signature
of p`, `main`) and points at the action or atom it is about, line and column; an error
about the end of a body (an output left unbound) or about a declaration points where the
clause or declaration begins. The message itself says which variable or argument is
wrong. Messages about an included file name that
file, `<listkit>` a library module, and `<query>` the query of `streamlog query`.

**Deadlock report** (status 2 or 3). It lists every remaining task and what it waits on:

```text
streamlog: deadlock: 1 task remains, and none can move
  task 0.s0: waitc(inbox#0) at a receive in `server`
    the mailbox of `inbox#0` holds 0 of 4 messages
```

Tasks are named by how they came to exist: `0` is the initial task, `0.L` and `0.R` the
two sides of a `|`, `0.s0` the first task that task `0` spawned, `0.s0.s1` the second
that `0.s0` spawned. Both machines name them alike, whatever the schedule, so a task can be
found again in a report of the other machine. Channels and futures carry different numbers
there (`Bank#1` in `run`, `Bank@0#27` in `ref run`), and `ref run` shows the rest of the
task's body in place of the procedure's name.

`waitc(c)`: receiving on an empty mailbox. `blk(c)`: sending to a full one.
`waitf(φ)`: waiting for an unresolved future, and the report says which task owns `φ!`.
`cycle: task 0 → task 0` means a task waits for something only it can provide. A server
left waiting on its inbox `C ? M` after its last client has gone is a deadlock too: let it read
the receive end with `on C⁻ ? M then … else …`, which ends with the last client, or shut it
down with a message.

**`err(fail)`**: in a procedure, an equation did not unify, `once` found no answer, or the
destination of an `all` form did not unify with the collected set. The task is removed.
**`err(poisoned(fail))`**: a task waited on a future whose owner failed. Look for the
first `err`; later ones are usually consequences.

Specification v0.13 adds the errors `closed`, `dropped` and `aborted`, which `run` and `ref run` report:
- **`err(closed)`**: a plain receive at the end of a stream (no task can reach a send end
  any more and the queue is empty; use `on … then … else` to take the end as normal), or a
  send to a channel no task can receive from.
- **`err(poisoned(fail))` at the end of a stream**: a task that could send on the channel
  failed; the messages it sent before are received first.
- **`err(poisoned(dropped))`**: a promise was sent in a message that no one will receive,
  so its future was poisoned.
- **`caught(fail)`** followed by an outcome `std::failed(std::fail)` on the group's future:
  a member of a group failed, the other members were removed, and the run goes on.

**Resource stop** (5) and **termination at end of input** (4) say whether the state was
waiting or still running, and how many tasks remained.

## Debugging workflow

1. `streamlog check` first. A program that runs has passed the checker, so types, modes and
   linearity are not the problem; look at the logic and the communication. Read its
   warnings too: a variable that occurs only once is often a misspelling, and in the formal
   syntax a misspelt constant in a clause head is a variable that matches everything.
   A predicate that answers wrongly is quickest to test on its own with `streamlog query`.
2. Reproduce with `--trace` to see inputs, errors and the outcome in order.
3. Compare the machines. PIM schedules by itself, so vary it: `--workers 1`, `--workers 4`,
   `--quantum 1`. PSI is deterministic per schedule: `ref run --schedule random:1`, `random:2`, …
   If the traces differ between schedules, the program is nondeterministic. That is
   legitimate (two tasks writing to `out`, two receivers on one channel), but then a test
   has to allow every outcome.
4. Explore every schedule of a small version: `streamlog ref explore <file>` lists the
   traces of all runs, so a test can allow each of them, and tells for
   every deadlock what led to it on a shortest way: which task started, sent, received or ended
   (`client (task 0.s2) sends book(5) on Desk@0#0`), and which tasks remain, each with what it
   waits for. `--moves` prints every move by its rule instead. It also says whether some run never ends, and counts only
   fair runs: a loop that continues only because some ready task is never scheduled is not
   one (a fair scheduler would run that task), while a receiver that is woken every round
   and always loses the message is one. States are compared up to renaming, so a server
   that makes a fresh reply channel per request still closes its cycle. Inputs come from
   standard input as for `run` and are offered to every run in the same order. They are read
   to their end before the first run, so end the input if the program receives on an
   environment channel: `< inputs.txt`, or `< /dev/null` for none. Status 0
   means every run ends with `✓` or waits for input; 1 means some run deadlocks, emits an
   `err` or never ends; 5 means the exploration stopped at `--max-states` (default 1,000,000)
   and is incomplete: what it printed was found, but its `none` proves nothing. Keep the
   program small: the number of states grows with every task that can move independently.
5. If PIM and PSI disagree on a deterministic program, or a run ends with status 70, that is
   a StreamLog bug, and so is a panic. Keep the smallest program that shows it, and suggest to the user to report it at
   https://github.com/bojingler/StreamLog/issues/new/choose with `streamlog --version`; post nothing yourself unless they ask.

PSI is a reference interpreter, not a fast one. It applies the rules literally (every
clause of a predicate is tried, no indexing), slows down as a search grows, and validates
every state. On an Apple M4 Max a validated run takes roughly ten thousand steps a second
on a small state, fewer as the state grows, and without validation some hundreds of
thousands. So a search of a few hundred thousand steps, such as the eight queens (about
350,000 for a plain program) or a cryptarithm, makes a validated `streamlog test` take minutes: hold a smaller
instance to its `% events:` (the six queens have 4 solutions), and run the full one with
`streamlog run`, or test it with `% validate: off` in the file (or `--no-validate` for every
file). `streamlog ref run f.kl1 --steps` writes how many steps the run took to standard
error (`streamlog: <n> steps`); that is the `--max-steps` or `% max-steps:` it needs under the
same schedule, so give a random schedule some room above it. A long search that is mostly forced (the obvious cells of a sudoku) runs faster as a
procedure loop of small `once` queries than as one deep search.

## What the language guarantees, and what it doesn't

- Guaranteed: a mailbox is first in, first out; with one sender and one receiver, messages
  arrive in order. `once` and `if` see the depth-first first answer; table rows and set
  elements are enumerated in canonical order. Every waiter on a resolved future proceeds.
  The value of an `all` form does not depend on scheduling.
- Not guaranteed: the order of outputs from different tasks; which of several receivers
  gets a message; that a woken receiver gets the message before a competitor. Fairness
  ensures that every runnable task eventually runs; it does not ensure service on a busy
  channel.
- Yours to ensure: a send to a full mailbox waits (`blk(c)` in a deadlock report). In a
  cycle of tasks, as in Hamming's problem, give the channels capacities such that no
  sender waits on a mailbox whose reader is itself waiting to send, or the run deadlocks
  (status 2).
- Yours to ensure, for receives too: a task that has taken a value out of one channel and
  waits for another deadlocks with a task that takes them in the other order, in some runs
  only. Let every task take them in one fixed order (idiom 17 of **streamlog-programming**),
  or put each back before taking the next, or let one task own the state and serve requests.

## Testing programs

State the expected trace inside the program and check it on both machines with
`streamlog test`:

```kl1
% events: out!1 out!2 out!3 ✓
:- data msg = item(int) | stop.
:- ext out : ch(int).
:- pred item_of(+msg, -int).
item_of(M, N) :- M = item(N).
:- proc producer(+ch(msg)).
producer(C) :- C ! item(1), C ! item(2), C ! item(3), C ! stop.
:- proc consumer(+ch(msg)).
consumer(C) :- C ? M, if item_of(M, N) then out ! N, consumer(C) else true.
main :- new C : ch(msg, 2), spawn producer(C), consumer(C).
```

- `% events:` is one allowed trace: the lines of `--trace`, joined by single spaces. Give
  several `% events:` lines if the program may legitimately produce several traces. The
  lines may stand anywhere in the file. Values are written as `--trace` prints them: a
  list is `cons(1,cons(2,nil))`, not `[1, 2]`. Rather than
  typing a long term, take the line from a run, `streamlog run f.kl1 --trace | tr '\n' '
  '`, and read it before you paste it: a test that only repeats what the program printed
  proves nothing.
- `% input:` lines are the standard input, in order, as `c?v`; `streamlog test` has no JSON.
  To pin down a program's JSON, run it with `--io json` and compare the output with a file.
  A run that ends at the end of input has no outcome, so its events end without `✓`.
- A failure that a group catches is an event: `caught(fail)` stands in the line where it
  happened (streamlog-programming, idioms 15).
- `% expect-error: <text>`: the program must be rejected, with a message containing the
  text. Use it to pin down what must not compile.
- `% max-steps: <n>`: the step limit of the reference runs of this file (default 100000);
  raise it for a long search; `ref run --steps` tells you what a run needs.
- `% validate: off`: the reference runs of this file skip the check of configuration typing
  after every transition, which takes most of their time on a long search. The reference machine takes one step per action (a call, a
  send, a receive, a spawn) and one per step of a search; a clause set is a chain of `if`s,
  so each clause it tries costs a query. A ring of ten tasks passing a token a thousand
  times fits within the default.
- `% events: none`: the run shows no event at all; it waits for an input.
- A file fails if an expectation in it would not be read: a misspelt word (`% event:`; the message says
  which was meant), an empty line, `% events:` that is indented or stands after code, or in a file without
  `main`. A remark such as `% input: a number a line` is taken for one: write it without the colon.
- A file without any of these lines is only type-checked.
- A file without `main` is a file for others to include: `test` skips it (`skip …`) and
  checks it through the files that include it. So a test directory may hold shared
  declarations, `:- include("common.kl1").`, next to the tests.

```sh
streamlog test tests/                      # every .sl and .kl1 file below tests/
streamlog test tests/server.kl1 --runs 10  # more random schedules
streamlog test tests/server.kl1 --explore 200000  # explore more states for a rare deadlock
streamlog test tests/ --device cores       # the parallel runs with bulk queries on a device
streamlog test tests/ --no-validate        # faster reference runs, without the check of every state
```

For each file it runs `ref run` round-robin and with N random schedules, and `run` with 1
and 4 workers, quantum 1 and the default, N times each (N = 3 unless `--runs` says
otherwise). The reference runs check the typing of the state after every transition; on
a long search that is most of their time, and `--no-validate` leaves it out. Every trace
must be one of the allowed ones, and every run must end with status 0–4. If they all pass, it
explores the other runs like `ref explore`, up to 5,000 states (`--explore <n>`, 0 for none), and
fails the file if one shows another trace, deadlocks (unless a trace with `δ` is allowed) or never ends. Read the `ok` line:
`(16 runs; every run explored, 312 states)` excludes a rare deadlock, `(16 runs; 5000 states
explored, not every run)` does not; then test a smaller version of the program, or raise the
number. It prints `ok`
or `FAIL` per file, a failing file with its first wrong trace, the allowed ones and the
diagnostics, and a count of the files tested at the end. Exit status: 0 all passed, 1 something failed, 64
usage, 66 a path that does not exist, 69 a device this machine does not have.

**`ok` without `every run explored` says that no run looked at went wrong, not that none can.** A
deadlock may need a rare order of steps. For a program with several tasks, test a version small
enough to be explored, with fewer clients and shorter lists; `streamlog ref explore <file>` shows
its traces and how large it is.

Keep test programs small. A program whose behaviour depends on input is best tested with
several files that differ only in their `% input:` lines.

### Testing a program that uses the host

A program with `:- include(host).` needs lines that say what it finds. One of them is enough to turn
the host of the test on, and what no line gives is not there:

```kl1
% host-clock: 1000
% host-args: "127.0.0.1:0"
% host-client: "127.0.0.1:0" "one\ntwo\n" "one\ntwo\n"
% events: log!"127.0.0.1:49152" log!"nobody for a minute" at!61000 ✓
:- include(host).
:- ext log : ch(string), at : ch(int).

main :- host::start(K), host::args(K, As), once As = [A], host::listen(K, A, X), begin(X, K).

:- proc begin(+host::link, +snd(host::message)).
begin(host::no_link(_), _) :- log ! "cannot listen".
begin(host::link(L, A), K) :- log ! A, serve(L), host::now(K, T), at ! T.

:- proc serve(+snd(host::order)).
serve(L) :- host::accept(L, 60000, X), take(X, L).
:- proc take(+host::link, +snd(host::order)).
take(host::no_link(_), _) :- log ! "nobody for a minute".
take(host::link(C, _), L) :- echo(C), serve(L).

:- proc echo(+snd(host::order)).
echo(C) :- host::receive_line(C, 1000, Y), answer(Y, C).
:- proc answer(+host::reply, +snd(host::order)).
answer(Y, C) :- if host::text(T) = Y then host::send_line(C, T, 1000, _), echo(C) else true.
```

| Line | Says |
| --- | --- |
| `% host-clock: 1000`, `% host-clock: 0 to 5000` | the time at the start, in ms; how far the clock may go |
| `% host-args: "a" "b"`, `% host-env: "NAME" "value"`, `% host-seed: 7` | arguments, an environment variable, the seed of `random` |
| `% host-file: "path" "text"`, `% host-file: "path" failed "not UTF-8"` | a file, or one that cannot be used |
| `% host-file-after: "path" "text"`, `% host-file-after: "path" none` | the file at the end of every run |
| `% host-client: "address" "sends" "receives"` | a client of the program's listener, and what it must have received |
| `% host-server: "address" "sends" "receives"`, `… failed "refused"`, `… late` | a server that the program connects to |

- The clock stands still while the program can move and goes to the next timer when everything waits:
  a limit of a minute is tested at once. A program that sets timers for ever needs an end,
  `0 to 5000`.
- The requests and replies are not in the trace: `% events:` has only the program's own channels, and
  `caught(…)`.
- Another file is `"not found"`, another address `"refused"`, and without a `% host-env:` line no variable may
  be read. Write a second test for these cases: a program that never saw `host::failed(…)` is half
  tested.
- The other side of a connection sends everything at once and finishes. Text that comes in parts, and work
  that is too slow for its limit, need a real run.
- Without any such line nothing is answered: then `% input:` lines give the replies,
  `host_in?host::rep(0, host::time(1000))`, and `% events:` has the requests too. Only for a test of the
  talk itself.
