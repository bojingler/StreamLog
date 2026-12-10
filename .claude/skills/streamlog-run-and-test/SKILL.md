---
name: streamlog-run-and-test
description: Run, debug and test StreamLog programs with the `streamlog` command line. Covers check, run (the parallel runtime), ref run (the reference machine), --trace, feeding inputs to environment channels, exit statuses 0–5 and 64–70, deadlock reports, err(fail) and poisoned futures, comparing schedules, and regression tests with `% events:` expectations through the bundled sl-expect script. Use this skill whenever a .sl or .kl1 program has to be executed, a run hangs, deadlocks, fails or behaves differently between runs, someone asks what an exit status or diagnostic means, or a StreamLog program needs tests.
---

# Running, debugging and testing StreamLog programs

## Commands

The file always comes first; options follow it (`streamlog run prog.kl1 --trace`, not
`streamlog run --trace prog.kl1`, which is a usage error).

| Command | What it does |
| --- | --- |
| `streamlog check <file>` | parse and type-check; status 0 or 65 |
| `streamlog run <file> [options]` | run on PIM, the parallel runtime |
| `streamlog ref run <file> [options]` | run on PSI, the reference machine: one transition at a time, validating the state after each |
| `streamlog fmt <file> --kl1 \| --formal \| --ascii` | print the program in another syntax |
| `streamlog fmt <file> --expand` | print the program that runs: operators, conditions and lists expanded into built-in calls, generated predicates and `cons`/`nil`; combine with `--kl1`, `--formal` or `--ascii` |
| `streamlog devices` | list devices for `@gpu all` and which this machine has |
| `streamlog --version` | the version (alpha while it is 0.x), the commit it was built from, the specification it implements, the devices built in: quote it in a bug report |

Options of `run`: `--trace`, `--workers <n>` (default: number of cores), `--quantum <n>`
(transitions per turn, default 256), `--max-tasks <n>` (default 1,000,000), and for bulk
queries `--device`, `--batch`, `--flush` (see streamlog-bulk-queries).
Options of `ref run`: `--trace`, `--schedule round-robin | random:<seed>`,
`--max-steps <n>`, `--no-validate`. Every command also takes `--max-memory <MiB> | none`
(default 8192).

If `streamlog` is not on the PATH, build it in a checkout of the StreamLog repository:
`cargo install --path crates/streamlog` puts it on the PATH, and `cargo build --release`
leaves it at `target/release/streamlog`. Rust 1.85 or later is the only requirement.

## What a run prints

- **Standard output:** one line per output event `c!v` on an environment channel, values
  in canonical form (`pair(42,done)`, `{b,c,d}`). With `--trace`, the full visible trace
  instead: `c!v`, inputs `c?v`, `err(e)`, and the outcome `✓` or `δ` at the end.
- **Standard error:** `err(e)` (without `--trace`), the deadlock report, ignored inputs,
  and all other diagnostics.
- **Standard input:** one input event per line, `c?v` or `c v`. A line is read only when
  the run is *waiting* (nothing can move without the environment). Blank lines and lines
  starting with `%` are skipped. A malformed line, an unknown channel, a channel nobody is
  receiving on, or a value of the wrong type is reported and skipped, never delivered.

## Exit statuses

| Status | Meaning |
| --- | --- |
| 0 | successful: `✓`, no `err` |
| 1 | completed with errors: `✓`, and some task failed |
| 2 | deadlocked: `δ`, no `err`; a deadlock report precedes the exit |
| 3 | deadlocked with errors |
| 4 | terminated from outside: standard input ended while the run was waiting (no outcome) |
| 5 | resource stop: `run` hit `--max-tasks`; `ref run` hit `--max-steps`, or a task's process or search goal nested more than 50,000 levels (deep non-tail recursion); either hit `--max-memory` |
| 64 | usage error (for example options before the file) |
| 65 | the program was rejected by the checker |
| 66 | the file could not be read |
| 69 | the requested device is not available on this machine |
| 70 | an internal check failed: a bug in StreamLog, worth reporting with the program |

A program, or an input line, that nests more than 10,000 levels (a list of 10,000
elements written out as `cons(…)`, say) is rejected with status 65 and a message saying so;
terms that a run builds have no such bound, except memory. Every command takes
`--max-memory <MiB>` (default 8192, or `none`): a run that uses too much stops with status
5 and says so. For programs you do not trust, set it, and `--max-tasks`, to what you can
spare.

A run that never halts and never waits has no status; it goes on until it is killed.
`run` has no step or time limit. To bound a suspect program, use
`ref run <file> --max-steps 1000`.

## Reading diagnostics

**Deadlock report** (status 2 or 3). It lists every remaining task and what it waits on:

```text
streamlog: deadlock: 1 task remains, and none can move
  task 1: waitc(inbox#0) at a receive in `server`
    the mailbox of `inbox#0` holds 0 of 4 messages
```

`waitc(c)`: receiving on an empty mailbox. `blk(c)`: sending to a full one.
`waitf(φ)`: waiting for an unresolved future, and the report says which task owns `φ!`.
`cycle: task 0 → task 0` means a task waits for something only it can provide. A server
left waiting on its inbox after its last client has gone is a deadlock too: shut it down
with a message.

**`err(fail)`**: in a procedure, an equation did not unify, `once` found no answer, or the
destination of an `all` form did not unify with the collected set. The task is removed.
**`err(poisoned(fail))`**: a task waited on a future whose owner failed. Look for the
first `err`; later ones are usually consequences.

**Resource stop** (5) and **termination at end of input** (4) say whether the state was
waiting or still running, and how many tasks remained.

## Debugging workflow

1. `streamlog check` first. A program that runs has passed the checker, so types, modes and
   linearity are not the problem; look at the logic and the communication.
2. Reproduce with `--trace` to see inputs, errors and the outcome in order.
3. Compare the machines. PIM schedules by itself, so vary it: `--workers 1`, `--workers 4`,
   `--quantum 1`. PSI is deterministic per schedule: `ref run --schedule random:1`, `random:2`, …
   If the traces differ between schedules, the program is nondeterministic. That is
   legitimate (two tasks writing to `out`, two receivers on one channel), but then a test
   has to allow every outcome.
4. If PIM and PSI disagree on a deterministic program, or a run ends with status 70, that is
   a StreamLog bug. Keep the smallest program that shows it.

PSI is a reference interpreter, not a fast one. It slows down sharply as a search grows
and validates every state. Keep it to small inputs, use `--max-steps` to bound it, and add
`--no-validate` when you only need the trace.

## What the language guarantees, and what it doesn't

- Guaranteed: a mailbox is first in, first out; with one sender and one receiver, messages
  arrive in order. `once` and `if` see the depth-first first answer; table rows and set
  elements are enumerated in canonical order. Every waiter on a resolved future proceeds.
  The value of an `all` form does not depend on scheduling.
- Not guaranteed: the order of outputs from different tasks; which of several receivers
  gets a message; that a woken receiver gets the message before a competitor. Fairness
  ensures that every runnable task eventually runs; it does not ensure service on a busy
  channel.

## Testing programs

State the expected trace inside the program and check it on both machines with the
bundled script `scripts/sl-expect`:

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
  several `% events:` lines if the program may legitimately produce several traces.
- `% input:` lines are the standard input, in order. A run that ends at the end of input
  has no outcome, so its events end without `✓`.
- A file without `% events:` is only type-checked.

```sh
sl-expect tests/*.sl tests/*.kl1           # check, then run every file on both machines
sl-expect --runs 10 tests/server.kl1       # more random schedules
STREAMLOG=/path/to/streamlog sl-expect …   # a binary that is not on the PATH
```

The script is at `scripts/sl-expect` next to this file; run it with `sh`. On Windows, use
the `sh` that Git for Windows brings (`& "$env:ProgramFiles\Git\bin\sh.exe" sl-expect …`
in PowerShell), or WSL. For each file
it runs `ref run` round-robin and with N random schedules, and `run` with 1 and 4 workers,
quantum 1 and the default, N times each (N = 3 unless `--runs` says otherwise). Every
trace must be one of the allowed ones, and every run must end with status 0–4. Exit
status: 0 all passed, 1 something failed, 64 usage. Reference runs are bounded by
`SL_MAX_STEPS` (default 100000) steps.

Keep test programs small. A program whose behaviour depends on input is best tested with
several files that differ only in their `% input:` lines.
