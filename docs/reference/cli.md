# The command line

`streamlog --help` lists the commands and their options. This page says what a run does with them: how it ends, how it is stopped, recorded, replayed and tested. How a program
talks to the outside is in [host-protocol.md](host-protocol.md), queries in [queries.md](queries.md).

## Commands

| Command | What it does | More |
| --- | --- | --- |
| `streamlog check <file>` | reads and checks a program, and prints what is wrong with it | [diagnostics.md](diagnostics.md) |
| `streamlog fmt <file>` | prints a program in one form: as it is, with `--formal`, `--ascii` or `--kl1` in that syntax, with `--expand` with its notation translated | [syntax.md](../language/syntax.md) |
| `streamlog run <file>` | runs a program on the parallel runtime | this page, [host-protocol.md](host-protocol.md) |
| `streamlog ref run <file>` | runs it on the reference machine, rule by rule | this page |
| `streamlog ref explore <file>` | runs every interleaving of a small program on the reference machine | [testing.md](testing.md#every-interleaving) |
| `streamlog replay <file> <record>` | checks that a recorded run is an execution of the reference machine | [*Record and replay*](#record-and-replay) |
| `streamlog test <file or directory>…` | holds programs to the traces written in them | [testing.md](testing.md) |
| `streamlog query <file> [<query>]` | asks a pure query and prints its answers | [queries.md](queries.md#queries) |
| `streamlog explain <file> <query>` | shows why the answers of a relational query hold | [queries.md](queries.md#explanations) |
| `streamlog plan <file> <query>` | shows how the bulk engine computes the relations of a query | [queries.md](queries.md#plans) |
| `streamlog mcp` | serves the programs of a directory to an assistant | [workspace-server.md](../integrations/workspace-server.md) |
| `streamlog devices` | lists the devices, and which of them this machine has | [running.md](../guides/running.md#devices) |
| `streamlog device check <name>`, `streamlog conform`, `streamlog bench` | for those who work on StreamLog: check a device, run the cases of the specification, measure | [building.md](../implementation/building.md) |
| `streamlog --version` | the version, its commit and the specification | |

## Exit statuses

The exit status of `run` and `ref run` says how the run ended (§5, X1 to X5):

| Status | Meaning |
| --- | --- |
| 0 | Successful: the run halted with `✓` and no `err`; a `caught(e)` is not an `err` |
| 1 | Completed with errors: `✓`, and some `err` was emitted |
| 2 | Deadlocked: `δ`, no `err`. The deadlock report precedes the exit |
| 3 | Deadlocked with errors |
| 4 | Terminated from outside: standard input ended while the run was waiting, or SIGTERM or Ctrl-C came (*Stopping a run*). No outcome is reported, since the run has none |
| 5 | Resource stop. `run`: the limit on live tasks was reached. `ref run`: the step limit given with `--max-steps` was reached, or the process of a task, or a goal of its search, nested more than 50,000 levels (it grows with every call that is not the last of its body). Both: the memory limit was reached (`--max-memory`). A diagnostic precedes the exit |

The other statuses belong to the tool and not to a run. They mean the same for every command:

| Status | Meaning |
| --- | --- |
| 64 | Wrong usage: an unknown command, option, device, channel, format or encoding on the command line, a missing or wrong value, a directory to grant that does not exist, or a query of a kind that `explain` or `plan` does not show |
| 65 | The program, or the query, is refused. This includes a file that it includes and a table file that cannot be read |
| 66 | A file or directory named on the command line cannot be read, or the file is not text in its encoding: the program, the record of `replay`, a path of `test` |
| 69 | This machine does not have the device |
| 70 | An internal check failed: a mistake in StreamLog. The message says where to report it |
| 73 | A file cannot be written ([*Sets written to files*](files.md#sets-written-to-files), `--record`) |
| 141 | The reader closed standard output early |

The commands that do not run the program for its events use these besides:

| Command | Status |
| --- | --- |
| `check`, `fmt` | 0 the program is accepted |
| `query`, `explain` | 0 there was an answer, 1 there was none; `query` 5 at the limit of `--max-steps`, and 0 at the end of a prompt |
| `plan`, `devices`, `help`, `--version` | 0 |
| `test`, `conform`, `device check` | 0 everything passed, 1 something did not |
| `ref explore` | 0, 1 or 5 ([*Every interleaving*](testing.md#every-interleaving)) |
| `replay` | 0 the run is an execution of the reference machine, 1 it is not, or the file is no record |

## Stopping, recording and options of a run

### Stopping a run

(Since `0.3.40`.) SIGTERM and SIGINT (Ctrl-C), or Ctrl-C and Ctrl-Break in a
console of Windows, end a run of `streamlog run`, not the process: the tasks stop at their
next safe points, what the run had shown is printed to the end, and a diagnostic says what
ended the run, whether the state was quiescent, and whether an `err` had been emitted
(specification §5, X4). Then come the reports that were asked for (`--counters`,
`--record`, `--batches`), and the status is 4. If the run had halted just before, it has its
outcome and that status.

- A run that does not stop within 5 seconds, because nobody reads its output or a worker is
  inside a long evaluation, is given up: the process ends with status 4 and says that its
  last outputs, counters and record are missing.
- A second signal of the same kind ends the process at once, as if it were not handled.
- A signal that the process was started ignoring (`nohup`) stays ignored.
- The other commands do not handle signals: they end at once.

### Task names

The deadlock report and the report of an interrupted run name each task by
the path by which it came to exist (§3.1): `0` is the initial task, R-PAR makes `0.L` and
`0.R` of it, and the k-th task that a task spawns (or makes in a new group) is its
`s<k-1>`, so `0.s0.s1` is the second task spawned by the first task the initial task
spawned. The names do not depend on the schedule, and `run` and `ref run` give the same
task the same name (since 0.3.18; `run` numbered its tasks before).

### Record and replay

(Since `0.3.19`.) `streamlog run <file> --record <rec>` writes a record of the
run, and `streamlog replay <file> <rec>` runs the reference machine along it and checks
that the run of the parallel runtime is one of its executions, validating every state as
`ref run` does (`--no-validate` skips that; `--max-steps <n>`, default 10,000,000, bounds
the replay). Status 0 and a line on standard output if it is; status 1 and the first step
the reference machine cannot follow if not.

The record is text, one entry per line after the header `% streamlog record 2`: `alloc
<task> <n>`, the channels each task allocated, in order, by the runtime's numbers; `chan <n>
send|recv <task>`, the steps on each channel in their order, those of `on` included; `member
<task> <k>`, for a member of a group, how many times it bound a future, made a task or a
group, or ended (a failure in the group cuts such steps off); `event <task> <label>`, the
visible events in their order, inputs and errors included; and `status <s>`, the exit
status. (Format 1, of 0.3.19 to 0.3.41, had no `member` and left out the receives of `on`;
such a record is refused.) Tasks are named as in the reports (*Task names*). Nothing else is
needed: every other step of a task is its own and commutes with every other task's, and a
future is bound once, before anyone reads it. A task runs its allocations in program order
on both machines, so the replay pairs the runtime's numbers with the reference machine's
names.

A run that waited for input at its end (status 4) replays to the same wait. A run that was
stopped while its tasks could move, by a signal or by the limit on live tasks, has the entry
`cut` before its status (0.3.40): its record is the beginning of an execution, and the replay
follows it as far as it goes.

**Programs with v0.13's ends, capabilities in messages or groups** (since 0.3.24), and so
every program that uses the module `host` (its server runs in a group; its replies are
inputs of the record). Whether a channel is closed or abandoned depends on when tasks drop
names, which the order of the operations does not fix, so the replay searches: a step that
drops no name for good is taken at once; a step that does (a task's last use of an end, its
end, a failure, R-KILL) waits until nothing else can move, so that every decision sees the
names held as long as possible; then each such step is tried in turn, depth first, and no
state twice. So is a step that gives a group or a channel its mark: a member fails only when
the others have done what they did in the run. The summary says how many such choices it
made.
The runtime adds, for these programs, what its books saw, in the order of their lock: `drop
<task> <occ>…`, the names a task no longer holds (`12`, the send end `12+`, the receive end
`12-`); `held <task> <n>` and `gone <task> <n>`, what a send on an end read about
abandonment; `end <task> <n>`, a receive or `on` on an end that found the channel closed;
and `alloc <task> f<n>` for the futures a task allocated. The replay tries the dropping
steps in the order of the `drop` entries first; they are a hint, never a requirement.

What such a replay costs is in proportion to the length of the record, if the state of the
program does not grow. Between its steps the replay drops from the state of the reference
machine the channels and futures that nothing can reach any more, which no rule reads again;
it remembers a state it has tried by the choices that lead to it, in a few dozen bytes, and
holds only about a hundred states in full. On a shared M3 Ultra, not in a timed run, the
replay of a recorded `soak.kl1` with 99,000 entries took 21 s and 26 MiB, and that of a
service with a million entries 43 s and 110 MiB. Two things still make a replay long: a
state that is itself large, which every step copies and the validation types afresh; and a
record that no execution follows, for which the other orders of the dropping steps are tried
before it is refused, many of them where many tasks could drop names at the same time.
`--max-steps` bounds it.

```text
$ streamlog run hub.kl1 --record run.rec --workers 16
$ streamlog replay hub.kl1 run.rec
the run is an execution of the reference machine: 475 steps, outcome ✓ (22 choices of a dropping step)
```


```text
$ streamlog run sieve.kl1 --record run.rec <<< 'limit?30'
$ streamlog replay sieve.kl1 run.rec
the run is an execution of the reference machine: 1744 steps, outcome ✓
```

A record serves a second judge, too: a [checker that is proven in Lean](../../proofs/README.md#what-runs) computes the steps that the replay has found anew, by functions that take only steps of the
specification's rules. It needs a clone of the repository, and leaves out runs with `tabled all` and `@gpu all` so far.

Until `1.0.0-beta.26` a replay could refuse a run that is an execution: where the last member of a group came to its end just as a failure marked the group from above, the record counted it as
ended, and the group had reported `aborted`. Such a record has to be made again.

### Memory

Every command takes `--max-memory <MiB>` or `--max-memory none`: the memory the process may take. Without
the option it is four fifths of the memory of the machine, or of the container if that has less (the limits of its control groups under
Linux), and never more than 2,048 MiB for `streamlog mcp`. It is a part of what there is, not of what is free at the moment, so
that a program meets the same limit on every run. (Until `1.0.0-beta.12` it was 8,192 MiB on every machine.) A run that passes seven eighths of
it stops at its next safe point, a transition of a task or a turn of a part of a search,
with status 5 and the report of an interrupted run. A single transition may allocate much
(two long strings joined, say), so if the limit itself is reached first,
the process writes `streamlog: resource stop: the memory limit of N MiB is reached` and
exits with status 5 at once, without a report. What is counted is what the system's allocator takes for each
block, and the buffers of a GPU that shares the machine's memory (`metal`, and `opencl` on a Mac with Apple silicon); both since
`1.0.0-beta.13`. The allocator also keeps memory that was given back, so the size of the process seen
by the system can be somewhat larger. The buffers of a GPU with memory of its own are not counted. A table of more than
67,108,864 rows (2²⁶) is made for a bulk query only if the limit leaves room for it, on the CPU and
on a GPU that shares the machine's memory. Otherwise the relations are computed without the device, slower
and with the same result; a run with `--device` says so. Of the relations that are computed when the program is loaded, those stay in memory that a `tabled all` or an `@gpu all` of the program can read
(since `1.0.0-beta.23`; before, all of them). With `--max-memory none`, running out of
memory ends the process with an abort: a Rust program cannot report a failed allocation. A term that holds
the same part many times counts that part once, and whatever a run does with it (making,
sending, comparing, unifying, collecting it in a set) goes into that part once: `node(t, t)`
made two hundred times over is a value of two hundred nodes. Written out it has more leaves
than anyone can read, so printing it, or sending it on a channel of `Ext`, needs the memory of
the whole text and ends at the limit.

A run that is waiting is not ended by the machine and is never turned into `✓` or `δ` (X2). A
run that neither halts nor waits goes on (X3): `run` has no time or step limit, and `ref run`
has none without `--max-steps`. `run` writes lines that follow each other at once together; a line is
held back for a millisecond at most, and not at all once the run computes without showing
another one or waits. A reader that closes standard output early (`streamlog run p.sl
| head -1`) ends any command quietly with status 141, as a shell reports a process that a
broken pipe ended (since 0.2.30).

Options of `run`: `--workers <n>`, the greatest number of worker threads, each of them started when
there is work for it (default: the number of cores); `--quantum <n>`, the transitions a task may take before it goes to the back of those that
have used up theirs (default 256; a worker runs the newest of its tasks first, and every other one in
its turn); `--max-tasks <n>`, the limit on tasks that exist at one time
(default 1,000,000); `--bulk-report`, the report of the evaluation of `ext(p)` at load on
standard error ([*Plans*](queries.md#plans)).

- **`--counters`** (0.3.17): at the end of the run, also of one that a signal stops
  (*Stopping a run*), standard error tells what the run did (not when the process is ended
  at once, by SIGKILL or by an allocation that the memory limit refuses): transitions and turns, tasks that ended, how
  turns ended (waiting in a queue, parked on an environment channel, at a bulk query),
  calls and spawns per procedure, messages per channel (all channels made by one `ν` count
  together, under its name), and outputs per environment channel. Each worker counts in a
  table of its own, so counting adds no lock; without the option the run counts nothing.
  The counts of calls, spawns and messages are fixed by the program wherever its
  interleavings agree on them; transitions and turns vary with the schedule. A run with
  relation instances adds a line (0.3.37): ``streamlog: relation instances: N computed on
  the device `d` (D by the dense plan, K only for the constants asked for, L from a part of a
  recursion below), F followed from the one before, M on the CPU``.
- **`--inspect <ms>`** (0.3.22): the inspector. Every `<ms>` milliseconds, at least, the
  run is held at its workers' next safe points, standard error gets a line `streamlog:
  inspect after <t> ms: <n> task(s)` and every task that exists, with its status, where
  it stands, the mailbox it waits on and the owner of the future it waits for (as in the
  reports, *Task names*), and the run goes on. Holding the run changes no step it takes;
  it only costs the time of the pause. While every task waits for an input the run stands
  still, so its tasks are listed once per wait, after `<ms>` milliseconds of it (since 0.4.19;
  before, nothing was listed then). The workspace server's tool `inspect` gives the
  same list for a live run between calls.

```text
streamlog: inspect after 30 ms: 1 task(s)
  task 0: runnable, at a call in `count`
```

- **`--batches`** (0.3.17): at the end, a line per batch of `@gpu all` requests (and, since `1.0.0-beta.21`, of `tabled all` over sets that the query passes), in the
  order they were evaluated: its number, the device, its requests counted by the
  predicate (or relation) queried, and why it was formed: `when full` (`--batch`),
  `after the timeout` (`--flush`), or `when the workers were idle`.

```text
streamlog: 2 batch(es) of @gpu all requests
  batch 0 on cores: 2 request(s) (reach 2), flushed when full
  batch 1 on cores: 2 request(s) (reach 2), flushed when the workers were idle
```

### Bulk queries

On `run`, the queries of `@gpu all`, and those of `tabled all` over sets that they pass with 16 elements or more, are collected into batches and
evaluated on a device (§5, *GPU phases*). Three options say how, and none of them can
change what a program does, because batching must not be observable:

- `--batch <n>`: a batch is flushed when it has `n` requests (default 256);
- `--flush <ms>`: or when its oldest request has waited that long (default 1), or never by
  time with `--flush none`. A batch is also flushed whenever no task can run;
- `--device <name>`: where batches are evaluated, and where `ext(p)` of the GPU-eligible
  predicates is computed when the program is loaded (default `cores`, every core of the
  processor; for batches it was `cpu`, one thread, before `1.0.0-beta.4`).
  `streamlog devices` lists the devices and says which of them the machine has. The
  devices are `cpu`, `rows`, `host`, `cores`, `metal`, `opencl`, `cuda`, `ane` and `xpu`;
  a machine with several NVIDIA GPUs has a CUDA device for each, `cuda` the first and
  `cuda:1`, `cuda:2`, … the others, listed after `cuda`. `ane` (since 0.3.26, macOS 14.4
  or later on Apple silicon) is `cores` with the products of the dense plan on the Neural
  Engine through Core ML. A device
  that the machine does not have ends the command with status 69 before the run starts. A
  device that fails later is made up for on the CPU, with a diagnostic on standard error:
  the result is the same. A program with numbers outside the 32 bits of a device's columns
  is evaluated on the CPU in the same way, without a diagnostic if no device was named.

`ref run` evaluates every query at its own transition and has no batches.

### Checking a device, and measuring

The other commands that concern devices: `streamlog device check <name>` runs the
conformance tests of [`device-contract.md`](../implementation/device-contract.md) on one device (status 0 passed, 1
differs, 69 not on this machine), in `--rounds <n>` rounds (default 300) of random inputs from `--seed <n>` on, with up to `--rows <n>` rows, and with `--dense-max` also the case at the size limit
of the dense plan, 16,384 constants, a product and a closure whose results are known
(since 0.3.26; it takes long on `host`, whose kernel goes through a row for every element,
and on `ane`); after a check of `ane` or `xpu` it prints where Core ML's plan put the
products of each size it was given; `streamlog conform --device <name>` runs the cases of the
specification with the batches and `ext(p)` on that device (`--machine psi` runs them on the reference machine, and `--repeats <n>` each case so many times); `streamlog bench` measures
inference rates: the pure engine with one task per worker, each of `--rounds <n>` times thirty
reversals of a list of thirty elements (default 3,000; 300 before `1.0.0-beta.7`), and the parts of its `if`
searches that idle workers took; one `all` and one `once` searched by every worker
(`--depth <n>`: a tree of `2ⁿ` leaves; the answer of `once` is at the last leaf),
integer arithmetic at four magnitudes, from a machine word to 52 words (sums of a thousand
consecutive integers, a tenth as many as rounds, once adding the numbers and once their squares),
`ext(p)` on each device, for a random graph of `--nodes <n>` nodes (default 2,500) and `--edges <n>` edges (default 6,500; `--closures <n>`: the closures of `n` independent graphs, which
`xpu` spreads over its members; with up to 65,536 nodes they go over from joins to the dense plan,
which counts the inferences of the joins but does not make them one by one: a line under the
table says so), and batches
of bulk requests on each device, several at a time (`--batches <n>`, default 64;
`--in-flight <n>`, default 4). With `--device xpu` it first measures what rounds and batches
take on `xpu`'s members and prints it, so that the measurement is not counted in the first
timed run.
With `--dense <n,…>` (since 0.3.26) it measures only the dense plan of `ext(p)` against the
joins, for each size: the linear closure of a ring of `--parts <k>` parts (default 16, each
node with an edge to every node of the next part, a round per part) and of a random
relation of `--density <percent>` of the pairs (default 5), first by the joins on `cores`
(where they stay under the engine's limit on the rows of a table; with `--joins` on the GPUs too), then for each value of the
argument that the recursion keeps (since `1.0.0-beta.5`), then by the dense plan
on each device (`cores`, the GPUs, `ane`, or those of `--device`). Every plan must give the
same rows, rounds and inferences; it shows the time of the whole of `ext(p)` and of its
rounds alone.

### Options of `ref run`

Options of `ref run`: `--schedule round-robin` (the default; every execution it produces is
fair) or `--schedule random:<seed>`, `--no-validate`, which turns off the check of
configuration typing (§4.1) after every transition, and `--steps`, which writes the number of
steps the run took to standard error at its end (`streamlog: <n> steps`). That number is the
step limit the run needs: under the same schedule, `--max-steps` of that number lets it end
as it did, and one less stops it with status 5.
