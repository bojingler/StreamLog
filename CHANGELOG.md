# Changelog

All notable changes to the StreamLog implementation are recorded here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and the implementation follows
[Semantic Versioning](https://semver.org/spec/v2.0.0.html).

Implementation versions are separate from the version of the specification. Each entry names
the specification version it implements. The specification keeps its own change history in
`spec/foundation_specification.md`.

Only the current release keeps its details here: its own section, and the entries of the
pushes since it under *Unreleased*. Everything before is compressed. At a release `0.x.0`,
the entries of the pushes that led to it are compressed into its section, and the release
before it shrinks to a summary with a link to the changelog at its tag. Nothing is lost:
every detail remains with its commit, in the commit message and in this file as it stood
at that commit.

## [Unreleased]

Version `0.4.6` (2026-12-22), the sixth after the release `0.4.0`. It brings a program analysis
that serves an editor, the last of the programs that 0.4 names, and makes a search through a
set take linear time. `0.4.5` brought a key-value server and made the walk down a received list
take linear time. `0.4.4` brought TCP to the library
module `host`; it failed two tests on Windows and came to `main` only with `0.4.5`, which repairs
them. `0.4.3` repaired that module; `0.4.2` took specification v0.13.3, which
corrects erratum E7; `0.4.1` changed only the documents.

### Added (0.4.6)

- **A program analysis that serves an editor** (`examples/knowledge/analysis-server.kl1`), on
  TCP. The editor says what a file defines, uses and imports whenever it has changed, and asks
  for undefined names, unused definitions, the uses of a definition, or everything undefined in
  the project. The facts are a set value that one task holds; each connection has a worker that
  takes the set as it is and asks its bulk query of it, so an answer is about one state of the
  project, and several editors are served at a time. The answers follow from nine small rules, two
  of them with negation; nobody keeps an index.
- **`examples/knowledge/tools/facts.py`** stands in for an editor: it reads the facts of StreamLog
  programs in the KL1 syntax. Over the library and the examples, 1,730 uses at the time, the server
  finds one undefined name, and rightly: the table that `rdfs-rules.kl1` leaves to its includer.
- **Its test** plays an editor that changes six files at random, imports in circles included, and
  compares every answer with a plain computation of its own: 150 changes on the runtime, 50 with
  the device `cores`, 8 on the reference machine. It catches a missing rule for indirect imports and
  facts that stay when a file changes; both were injected.

### Fixed (0.4.6)

- **A search through a set takes time in its size, not in its square** (`streamlog-pim`,
  `engine.rs`). Every return to the choice point of `member` copied all elements of the set.
  Taking the facts of one file out of 16,000 took 5.7 s and takes 0.03 s on the M4 Max with other
  work on it; again the factor is the result. The bulk engine was not concerned. Found with the
  analysis server. Test: `a_search_through_a_large_set_copies_none_of_it`.
- **A task carries a large value at no cost** (`streamlog-core`, `term.rs`). In a program whose
  channels have ends, the runtime looks after every step for the names that the task still
  holds, and it walked through every value the task had, however large. The arguments of a term now
  know whether a name or a variable occurs in them, and a value without one is passed by at
  once. A task that carries a set of 10,000 numbers through 20,000 rounds took 1.4 s and takes
  0.06 s, measured as above. The reference machine substitutes by the same knowledge. Test:
  `a_large_value_costs_nothing_at_the_steps_that_only_carry_it`, for a list and for a set.

### Added (0.4.5)

- **A key-value server under a supervisor** (`examples/kv-server.kl1`), one of the programs that
  0.4 names (ROADMAP): `put`, `get`, `del` and `list`, a line each. Every connection has a worker
  in a group of its own; the store is a task outside these groups; the supervisor numbers the
  connections and says when one opens, closes or fails. `kill?n` on standard input makes a
  worker fail.
- **Its fault test** (`crates/streamlog/tests/servers.rs`): eight clients at work, each keeping
  its own books, while 60 workers are killed at random moments, with four workers of the runtime
  and with one. Every `put` and `del` that was answered is kept; only the clients of killed
  workers see their connections end; no other worker fails. It catches a store that answers
  outside a group, and one that loses a `put` it has answered: both were injected, and each was
  caught in three runs of three. The server also runs on the reference machine, and a recorded
  run with a kill replays.

### Fixed (0.4.5)

- **A walk down a list that came as a value takes time in its length, not in its square**
  (`streamlog-core`, `Term`). A list from a message, a future, the environment or a built-in such
  as `set::to_list` was copied from each element on as a program took it apart. Terms now share
  their arguments, and a copy of a term counts a reference. The library's maps walk such lists:
  400 calls of `mapkit::put` on a map of 800 keys took 10.6 s and take 0.17 s, on the M4 Max with
  other work on it, so the factor and not the times is the result. Found with the key-value
  server. Tests: `a_walk_down_a_received_list_copies_no_rest_of_it`,
  `copies_share_their_arguments`.

  A term that holds the same part many times is now small in memory, and its size as a tree can
  be exponential in it: `node(t, t)` again and again. Whatever looks at all of a term (sending
  it, printing it, the validator of the reference machine) still takes the time of the tree,
  where before a copy had met the memory limit.
- **TCP on Windows** (`crates/streamlog/src/net.rs`, `streamlog-signal`). A connection that was
  let go of kept its place, its socket and two threads for up to two minutes when the other
  side neither read nor closed, since Windows does not end a read or write that is blocked when
  the connection is shut down; now they are cancelled (`CancelIoEx`). And a long text was sent
  in one write, which Windows takes whole although nobody reads, so that `host::send` was done
  before its time limit; now it is written in pieces of 64 KiB. Found by CI; a test of its own
  checks the first (`crates/streamlog-signal/tests/unblock.rs`).

### Added (0.4.4)

- **TCP** (`docs/syntax.md`, *TCP*; `lib/host.kl1`, `crates/streamlog/src/net.rs`). The module
  `host` has `listen`, `connect`, `accept`, `receive`, `receive_line`, `send`, `send_line` and
  `finish`, answered by `run` and `ref run`. A listener or a connection is a send end, and the
  host closes it when no task holds it any more: a worker that ends, fails or is removed with
  its group closes its connection, and there is no `close`. Every request that can wait has a
  time limit, after which the reply is `host::late` and nothing is lost. Text only, in UTF-8.
  No encryption. No dependency was added.
- **`--allow-listen <address:port>`, `--allow-connect <host:port>`** grant addresses, each
  repeatable, and **`--max-connections <n>`** (256) limits how many are open.
- A run that uses the network can be recorded, and replays without one.
- Tests with real sockets on the loopback interface (`crates/streamlog/tests/net.rs`): an echo
  server whose workers fail while others go on, a recorded server and its replay, grants, 32 MiB
  to a program that does not receive, places that are free again, time limits, and a signal. The
  library's own test gives the host's replies as inputs (`lib/tests/tcp.kl1`). The programming
  skill has a server as idiom 16.

### Fixed (0.4.4)

- **A server no longer slows down with every connection it has served** (`streamlog-pim`,
  `Shared::resolve`). In a program with ends or groups, a future that a task had waited for
  stayed on the list of resources that the runtime visits whenever a task lets go of a name,
  until the next collection, up to 65,536 resources later. The cost of a round so grew with the
  number of rounds before it. A resolved future leaves the list at once. No result was wrong.
  Found with many short connections one after the other. Test:
  `what_settling_visits_does_not_grow_with_the_run`.

### Fixed (0.4.3)

- **The host survives its clients** (`lib/host.kl1`). A task that a group removed while it
  waited for a reply of the host took the module's server with it: the server's reply went to
  a channel nobody could receive from, that send failed, and the server failed with it. Every
  other task then lost the clock, timers, files and the rest, with `closed` or
  `poisoned(closed)`. The task that was to fetch the reply went with the client too, so one
  reply was left unread. Now the server fetches the replies itself and hands each over in a
  group of its own; a reply that finds nobody shows as `caught(closed)`. A timer whose task was
  removed is cancelled, so that it does not keep the run going. This concerns `0.3.14`
  to `0.4.2`, the release `0.4.0` included, and programs that use the host inside groups that
  can fail. Found while designing TCP. Test:
  `a_client_removed_while_it_waits_leaves_the_host_to_the_others`, on both machines, with
  quiescent and eager inputs. The types of the messages between the module's tasks changed
  (`host::put`, `host::entry`), and `host_out` can carry `host::hang_up(n)`; a program that calls
  the module's procedures needs no change.

### Verified (0.4.6)

- On the M4 Max, 2026-12-22: formatting and lints, for Windows too; 442 tests; 367 conformance
  cases on the parallel runtime, on `metal` and on `xpu`, 357 on the reference machine; the
  model check of the wake protocol. No device or proof changed; CUDA was not run.

### Verified (0.4.5)

- On the M4 Max, 2026-12-22: formatting and lints, for Windows too; 439 tests; 367 conformance
  cases on the parallel runtime, on `metal` and on `xpu`, 357 on the reference machine; the
  model check of the wake protocol. `streamlog bench` before and after the change of the terms,
  three times in turn: no difference beyond that between runs. Tests on Windows and Linux run in
  CI. No proof changed; CUDA was not run.

### Verified (0.4.4)

- On the M4 Max, 2026-12-22: formatting and lints; 433 tests; 367 conformance cases on the
  parallel runtime, on `metal` and on `xpu`, 357 on the reference machine; the model check of the
  wake protocol. A server of the programming skill took 8,000 connections one after the other,
  with quiescent and with eager inputs: its memory rose to 46 MiB and stayed there, and no
  thread or socket was left. No device or proof changed; CUDA was not run.

### Verified (0.4.3)

- On the M4 Max, 2026-12-22: formatting and lints; 421 tests; 367 conformance cases on the
  parallel runtime, 357 on the reference machine. No engine, device or proof changed.

### Verified (0.4.2)

- On the M4 Max, 2026-12-22: formatting and lints; 420 tests; 367 conformance cases on the
  parallel runtime, on `metal` and on `xpu`, 357 on the reference machine; the Lean build, the
  proof scan and the audit of the axioms.

### Changed (0.4.2)

- **Specification v0.13.3** (2026-12-22), which corrects erratum E7 (`spec/ERRATA.md`; register
  C44). Lemma 11 says which names a step can make reachable. It forgot the channels of `Ext`
  that the body of a procedure mentions and that no task held before; they are now its third
  case, with the new regression case R40. The stability of closed and abandoned channels
  follows as before. No rule, verdict or trace changes, so no machine does. All seven errata
  found so far are corrected. `streamlog --version` names v0.13.3.
- **Proofs**: the Lean statement of Lemma 11 had the third case from the start, and the
  statement of the specification now agrees with it. New: R40 on the step with its settling
  (`RegressionDyn13`, where the counterexample of E7 was), and the lemma's added sentence, that
  a channel of `Ext` is neither closed nor abandoned (`ext_not_closed`, `ext_not_closed_wt`).
  158 jobs, 7,296 constants, 3,504 theorems, on the three standard axioms only.
- Test: R40 on the reference machine (`crates/streamlog-psi/tests/v013.rs`).

### Fixed (0.4.2)

- `conformance/README.md` still said that the machines do not run the programs of v0.13; they
  do since `0.3.8` and `0.3.11`.

### Verified (0.4.1)

- `0.4.0` (`6397d5b`) on fresh clones, each with a target directory of its own, on
  2026-12-22:
  - on an Apple M3 Ultra (macOS), ended at 02:31: formatting, lints and the build; 419 tests;
    the 367 conformance cases on the parallel runtime and on `cpu`, `rows`, `host`, `cores`,
    `metal`, `opencl`, `ane` and `xpu`, 357 on the reference machine; `device check` on each
    device (`xpu` 1,200 rounds); the generated programs on every device (18 tests); the Lean
    build (158 jobs), the proof scan and the audit of all 7,291 constants, on the three
    standard axioms only; the 24 loom programs;
  - there too the heavy property runs (`STREAMLOG_PROPERTY_RUNS=2000`,
    `STREAMLOG_PIM_REPEATS=50`): 419 passed, 0 failed;
  - on Linux with an RTX 4090, ended at 02:18: 417 tests; the same cases on the parallel
    runtime and on `cpu`, `rows`, `host`, `cores`, `opencl`, `cuda` and `xpu`; the device
    checks, the generated programs and loom;
  - both clones unchanged afterwards.

  Continuous integration was green on all five checks: the tests on Linux, macOS and
  Windows, loom and the Lean build. The GPUs under Windows were not run; `0.3.26` was the
  last version verified there.

### Changed (0.4.1)

- `0.4.0` is released on GitHub (tag `v0.4.0`) with its five packages and their checksums; the
  README names the releases that have them.
- The page at <https://bojingler.github.io/StreamLog/> is that of `0.4.0`, with specification
  v0.13.2 (README, *In the browser*).

## [0.4.0] - 2026-12-22

The fourth alpha release, *Systems that stay up*: channels that close, promises carried by
messages, and groups of tasks that report one outcome; a host that gives programs time,
files and chance; runs that can be recorded, replayed, inspected, counted and stopped; and a
runtime whose memory stays bounded, shown by a run of 72 hours. The process layer is proved
in Lean, for the language of v0.12 and again for that of v0.13.

Implements StreamLog Formal Specification v0.13.2; `0.3.0` implemented v0.12.1. v0.13
(2026-12-17) adds channel ends, closing and abandonment, capabilities in messages, `on`, and
groups; v0.13.1 and v0.13.2 correct the errata E5 and E6 that the implementation reported.
Both machines run all of it. As of `0.4.0`: 419 tests; 367 conformance cases on the
parallel runtime and on every device, 357 on the reference machine; the Lean
build 158 jobs and 7,291 constants (3,501 theorems), on the three standard axioms only.

Between the releases, each push to `main` raised the last number: `0.3.1` to `0.3.24`
(2026-12-17), `0.3.25` to `0.3.37` (2026-12-18), `0.3.38` (2026-12-20), `0.3.39` to `0.3.42`
(2026-12-22). Their entries are compressed below, each item with the versions it came in;
in full they are in the commits and in the changelog of `0.3.42`, the last push before the
release:
[`6dcca31`](https://github.com/bojingler/StreamLog/blob/6dcca31038384e703b4240b515cb20bccb817a9f/CHANGELOG.md).

What 0.4 leaves is in the ROADMAP. TCP follows in 0.4.x. A budget for groups and a check for
freedom from deadlock are not in v0.13. Erratum E7, a gap in the wording of Lemma 11, awaits
the specification's author. The owner decided that making the engines fast comes after 1.0,
and with it where dense rounds run, from a measurement at startup.

### Added

- **Specification v0.13** (`0.3.7` to `0.3.11`, `0.3.23`), slice by slice, the reference
  machine first:
  - the syntax and the checker (`0.3.7`): channel ends `c⁺` and `c⁻` with the types `snd(μ)`
    and `rcv(μ)`, message types `τ ; prom(σ̄)`, sends and receives that carry capabilities,
    `on … then … else`, `group φ! q(ē)`, and `std::error` and `std::outcome` in the prelude;
  - the reference machine (`0.3.8`): reachability, settling after every step, the nine new
    rules, `caught(e)`, which is no error of the run, and the validator for the three kinds
    of owner of a promise;
  - the parallel runtime: groups (`0.3.10`), whose members notice a failure before any
    effect outside their task and are removed; ends and capabilities in messages (`0.3.11`),
    with books of which names each task, mailbox and future holds, kept only by programs
    that can reach such a construct, never early, and exact at a send;
  - v0.13.2 (`0.3.23`): a send on a channel that is abandoned but not plainly so may go
    through, and a fair run does not go on sending for ever; the reference machine gives a
    task both steps, and `ref explore` follows both;
  - the cases N57–N67, B35–B46 and C13, and R35–R39 of §4.5.
- **The process layer in Lean** (`0.3.5`, `0.3.6`, `0.3.12`, `0.3.29` to `0.3.35`; ROADMAP
  *Decided* 38):
  - for v0.12: Theorem 2 (progress), Theorem 3 (one owner per unresolved future, no second
    bind, and what a task waits for in a fair execution), and Corollary 1.1 (ground outputs
    on normal return) for every execution, by the lifting (L1) and (L3);
  - for v0.13: the syntax and typing in place, every static lemma with the new constructs;
    the dynamics, with settling; Lemma 11 (closed stays closed, abandoned stays abandoned);
    Theorem 1 with three kinds of owner; Theorem 2; Theorem 3 with all three clauses of
    fairness. Each result names its hypotheses (`proofs/README.md`).
- **The host** (`0.3.13` to `0.3.15`, `0.3.20`), as the owner decided it (*Decided* 36):
  - `--io json`: events and inputs as JSON lines, mapped as `--write` maps values, with a
    rational that has no finite decimal as `{"rat": "1/3"}`;
  - `--inputs eager`: a line is offered as soon as a task receives on its channel;
  - the library module `host`: the clock, timers, cancellable alarms, random numbers
    (`--seed`), arguments, environment variables (`--allow-env`) and files
    (`--allow-read`, `--allow-write`), each denied unless granted, every failure a value. A
    path must lie inside a grant as written and with its links followed.
- **Tools** (`0.3.16` to `0.3.24`, `0.3.37`, `0.3.40`):
  - `run --record` and `streamlog replay` (`0.3.19`; every program since `0.3.24`): the
    record names the steps on each channel and the visible events by task, and the reference
    machine must be able to follow it. The differential test replays every run it makes.
    A run that is cut off replays as far as it went (`0.3.40`);
  - SIGTERM and Ctrl-C end a run, not the process (`0.3.40`): it prints what it had shown,
    says where it stood, gives its counters and its record, and exits with status 4;
  - `run --counters` and `--batches` (`0.3.17`), with where the instances of relation
    arguments were computed (`0.3.37`); `run --inspect <ms>` (`0.3.22`) and the workspace
    server's `inspect` (`0.3.20`), every task with what it waits for;
  - tasks have the same names on both machines, by the path by which they came to exist
    (`0.3.18`); `fmt` keeps comments (`0.3.16`).
- **Bounded memory** (`0.3.36`, `0.3.38`; *Decided* 39): futures and channels that nothing
  reaches are collected at safe points, once their table has doubled; their numbers are
  used again; an output waits while the command line has 65,536 unprinted
  (`Config::collect`, `Config::max_pending`, `Machine::resources_live`).
- **Dense relations** (`0.3.25` to `0.3.28`, `0.3.37`; *Decided* 35, 37): a recursion over a
  dense binary relation of 256 to 16,384 constants runs its rounds as products of bit
  matrices, with the rows, rounds and inferences of the joins, on every device (the
  primitive `product`) and on the Apple Neural Engine through Core ML (the device `ane`);
  over numbers as well as constants since `0.3.37`. `streamlog plan` says so, `streamlog
  bench --dense` measures it, `device check --dense-max` checks the largest size.
- **Relation instances on the device** (`0.3.37`; *Decided* 40): what a program asks about a
  set that a task holds is computed on the device that the run names, joins, closures by the
  dense plan, aggregates and all; without `--device` on the CPU, as before.
- **Programs** (`0.3.20`, `0.3.24`, `0.3.36`, `0.3.37`), in `examples/`: a pipeline whose slow
  consumer holds its producer back, a workflow with a deadline and a compensation, a publish
  and subscribe hub, a logic circuit, an authorization service whose memberships change, the
  agent of the ROADMAP's *Outlook* with a stand-in for the model, the hub round after round
  for a run of days (`soak.kl1`), and a network exposure service large enough to keep a GPU
  or the Neural Engine at work (`knowledge/exposure.kl1`).
- **The browser page is online** (`0.3.22`, `0.3.23`): <https://bojingler.github.io/StreamLog/>,
  published from a release's package by a workflow that is started by hand.
- **The evaluation of the skills** (`0.3.41`, `docs/evaluations/0.4.md`): three assistants with
  only the skills and the binary wrote nine programs of streams, failures, time, stopping,
  knowledge and JSON, all with the answers derived beforehand. What they found is under
  *Fixed*; the skills now have the forms of v0.13 in both grammars, whole programs with ends,
  groups and a deadline, and the module `host` with its types.
- **Random programs with v0.13's features** (`0.3.42`): the reference machine checks Theorems 1
  to 3 on them after every step, and every run of the parallel runtime on them must replay on
  the reference machine. What they found is under *Fixed*.
- `docs/features.md`, the detailed description of what the language has; the README names
  each item in one line (`0.3.25`).

### Changed

- **The trace of visible labels is kept only when asked** (`Config::trace`,
  `Config::traced()`): `Machine::trace()` of an embedding host is empty otherwise (`0.3.36`).
- **A rational without a finite decimal is `{"rat": "1/3"}` in every JSON StreamLog writes**,
  no longer the string `"1/3"`; JSON tables read both (`0.3.13`).
- `streamlog run` reads standard input on a thread of its own, at most 1,024 lines ahead
  (`0.3.40`).
- `streamlog_devices::engine` computes relation instances on its device (`0.3.37`).
- CI and the release workflow build with Rust 1.100.1 (`0.3.17`).

### Fixed

- **Input lines were lost while a timer was pending** (`0.3.41`): with the module `host`, a line
  that came while no task received on its channel was dropped, though the timer would have
  brought the program to its receive. It waits now, and the lines behind it. Found by the
  evaluation of the skills.
- **The parallel runtime could show traces that the specification does not allow** (`0.3.42`),
  in programs with channel ends or groups and with unlucky timing: a send went through on a
  channel that nobody could read any more, because the task that had handed the receive end to
  a new task, or had failed, still counted as its holder; a channel took its mark from the
  second of two failures; and what a removal in a group caused was shown before the failure.
  Found by the random programs, about one in a thousand; six loom programs hold it now.
- **`--inputs eager` lost outputs and ended runs with status 4** when an input was read after
  the runtime had reported that it waited (`0.3.26`), and could hold outputs back until the
  next input line (`0.3.42`).
- **`streamlog replay` refused correct runs** of programs with `on` or groups (`0.3.42`). The
  record's format is now 2; a record of format 1 must be made again.
- **The memory limit counted memory that ended threads had freed** (`0.3.38`): a program whose
  threads come and go drifted towards its limit with nothing allocated. The first copy of
  the exposure service on the Neural Engine was stopped so after 2 h 10 min.
- **Programs with ends, capabilities in messages or groups grew slower the longer they ran**
  (`0.3.36`): settling looked at every future and channel ever made.
- `device check` did not have the shape of rule behind the bug that `0.3.0` fixed shortly
  before its release; it has now (`0.3.4`).

### Measured

- **The dense plan against the joins**, in timed runs of 2026-12-18, the median of five, the
  machine given to StreamLog alone (`0.3.27`, `0.3.28`). Seconds of the rounds alone, on a
  *ring* of 16 parts and a *random* relation of 5 % of the pairs:

  | Graph, n | M4 Max: joins, `cores` | dense, `cores` | `metal` | `ane` | Linux: joins, `cores` | dense, `cores` | `cuda` |
  | --- | --- | --- | --- | --- | --- | --- | --- |
  | ring, 1024 | 0.313 | 0.014 | 0.038 | 0.022 | 1.524 | 0.021 | 0.012 |
  | ring, 2048 | 2.036 | 0.066 | 0.074 | 0.077 | 11.598 | 0.091 | 0.041 |
  | ring, 4096 | over the row limit | 0.309 | 0.253 | 0.465 | over the row limit | 0.447 | 0.142 |
  | ring, 8192 | over the row limit | 1.853 | 1.187 | 5.652 | over the row limit | 2.675 | 0.668 |
  | random, 4096 | over the row limit | 0.229 | 0.148 | 0.152 | over the row limit | 0.315 | 0.094 |
  | random, 8192 | over the row limit | 1.443 | 0.502 | 0.955 | over the row limit | 1.644 | 0.377 |

  Where a GPU starts to pay depends on the machine: from about 4,096 constants on the M4 Max,
  from about 1,024 with the RTX 4090.
- **The run of several days** (`0.3.36`, `0.3.39`), on an Apple M3 Ultra that did other work
  meanwhile, to 2026-12-21: 472,950,000 rounds of `soak.kl1` in 72 hours. The resident size
  rose from 47.4 to 67.5 MiB in the first 2 h 36 min and grew by no more than 0.03 MiB in the 69
  hours after (it fell once, to 61.5). **It missed the criterion set beforehand**, 10 % around
  the first hour's value, by reaching 26 %; the owner accepted it on 2026-12-22, because what
  the program holds does not grow: in four hours more, with the runtime's counts, never more
  than 65,542 futures and channels, 8,846 collections, and a heap between 1 and 31 MiB.
  Trials show that other work on the machine raises the resident size in a step while the heap
  stays the same; they do not show the size of the steps in the long run.
- **The exposure service beside it**, 4,096 hosts: 185,000 changes of its policy in 69 hours on
  the GPU, 120,500 in 33 hours on the Neural Engine, without a trend in memory that can be told
  from zero.

### Verified

- `0.3.42` (`6dcca31`), whose code this release has, on 2026-12-22:
  - on an Apple M3 Ultra (macOS): formatting and lints; 419 tests; 367 conformance cases on the
    parallel runtime and on `cpu`, `rows`, `host`, `cores`, `metal`, `opencl`, `ane` and `xpu`, 357
    on the reference machine; the 24 loom programs;
  - on Linux with an RTX 4090: 417 tests; the same cases on the parallel runtime and on `cpu`,
    `rows`, `host`, `cores`, `opencl`, `cuda` and `xpu`; the device checks of `host`, `cores`,
    `opencl`, `cuda` and `xpu`;
  - 34,080 random programs with v0.13's features, four runs of each on the parallel runtime: the
    reference machine could follow every record.
- The Lean proofs are those of `0.3.35`: a build without a warning, and an audit of all 7,291
  constants, which rest on the three standard axioms only.
- Not run: the GPUs under Windows, whose machine was not available. `0.3.26` was the last version
  verified there; CI runs the tests and the CPU devices on Windows at every push.
- The release commit itself was verified on fresh clones; `0.4.1` records it.

## [0.3.0] - 2026-12-17

The third alpha release, *Knowledge at scale*: rules with negation and aggregates over facts
read from files or held by a task as a value, evaluated on the devices and explained answer
by answer; and the bulk layer is proved, for the language of v0.11 and again for that of
v0.12.

Implements StreamLog Formal Specification v0.12.1; `0.2.0` implemented v0.11. In between:
negated calls and the aggregates `count`, `sum`, `min` and `max`, stratification, a wider
fragment for `tabled all` and `@gpu all`, and relations as arguments (v0.12, with the errata
E2–E4 corrected in v0.12.1).

In short: tables read from files (TSV, JSON, JSON Lines, in UTF-8 or by byte order mark),
sets written to files, `streamlog explain` and `streamlog plan`; the device primitives
`reduce` and `arith` and columns that hold numbers; instances of relation arguments kept
while their sets are alive; the programs of `examples/knowledge/`, three of them on public
data; CUDA on Windows, one device per GPU; in Lean, Lemma 7 and Theorems 4 and 5, for v0.11
and for v0.12. The release passed on a fresh clone on the M4 Max with 351 tests and 336
conformance cases on the parallel runtime and every device there, after its heavy runs had
found, before it reached `main`, an aggregate that the bulk engine did not compare with a
destination bound before it. The full entry, with the measurements and the pushes `0.2.1` to
`0.2.48` before the release, is in the changelog at its tag:
[`v0.3.0`](https://github.com/bojingler/StreamLog/blob/v0.3.0/CHANGELOG.md).

## [0.2.0] - 2026-12-13

The second alpha release, *First programs*: the classics of the line run, written in the
language as it now is, and every fact, lemma and theorem of §4 in the scope of the proof
track is proved.

Implements StreamLog Formal Specification v0.11; `0.1.0` implemented v0.8. In between:
built-in predicates as one schema, with exact integers of any size, set values and order
tests in GPU-eligible predicates (v0.9); type parameters with the prelude `list`, `option`
and `pair`, the ascription, and the base type `rat` (v0.10, with the correction E1 of
v0.10.1 that the proofs found); qualified names that a program declares (v0.11).

In short: operator and list notation, patterns and clause sets, included files and a
standard library written in StreamLog (`docs/syntax.md`); `streamlog test`, `query`,
`ref explore` and `mcp`, a live workspace for an assistant; guides for people who come from
KL1, Prolog, actors and Datalog, grammars for editors, binaries per release, and the checker
and the reference machine in the browser; the fourteen programs that 0.2 names, in
`examples/` and held to their traces on both machines, four of them timed on Linux; in
Lean, typing invariant under renaming and Lemmas 5, 6, 8 and 10 complete; continuous
integration on Linux, macOS and Windows, required for `main`; the first evaluation of the
skills (`docs/evaluations/0.2.md`). The release passed on a fresh clone on the M4 Max with
284 tests and 265 conformance cases on the parallel runtime and every device there. The
full entry, with the pushes `0.1.1` to `0.1.35` before the release, is in the changelog at
its tag: [`v0.2.0`](https://github.com/bojingler/StreamLog/blob/v0.2.0/CHANGELOG.md).

## [0.1.0] - 2026-12-09

The first alpha release: what the tools accept is sound as far as we know, and the build can
be named.

Implements StreamLog Formal Specification v0.8. Stage 1 (the reference machine), Stage 2
(the parallel runtime) and Stage 3 (the bulk engine and its devices) have passed their
gates on the development machine: every N, B, G and S case of the specification passes on
both machines, with bulk queries on the CPU, through Metal and through OpenCL; the property
runs report no violation of configuration typing; the runs of the parallel runtime are
executions of the reference machine; and no result disagrees with a verdict or a trace of
the specification. Stage 4 (the whole machine: every core and every device at once) has
passed its gate too: the devices `cores` and `xpu` are conforming, and the search of a
single `all`, `once` or `if` is spread over idle workers with the reference's results.
The CUDA device is written and unverified: it has never been executed. The Lean proofs of the static layer are complete; of the dynamic layer, preservation
(Theorem 1) is proved under two stated hypotheses, one of which is not proved.

In short: the reference machine (§3 rule by rule, configuration typing validated after
every transition), the parallel runtime (a fair scheduler, the wake protocol model-checked
with loom, or-parallel `all`, `once` and `if`), and the bulk engine with the devices `cpu`,
`rows`, `host`, `cores`, `metal`, `opencl` and `xpu`; the formal and the KL1-flavoured
front ends; the command line with `check`, `run`, `ref run`, `conform`, `devices`, `device
check` and `bench`; the Claude Code plugin `streamlog` with four skills; and in Lean the
static layer, the search up to Lemma 5(e1) and Theorem 1. The full entry, with the
development before the release, is in the changelog at its tag:
[`v0.1.0`](https://github.com/bojingler/StreamLog/blob/v0.1.0/CHANGELOG.md).
