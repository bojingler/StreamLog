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
before it shrinks to a summary with a link to the changelog at its tag. A release within a
series, such as `0.4.7`, has a section of its own and leaves the others of the series as they
are. Nothing is lost: every detail remains with its commit, in the commit message and in this
file as it stood at that commit.

## [Unreleased]

Version `0.4.23` (2026-12-24) implements specification v0.13.12, which fixes the written form of a value of a data type:
its constructor term, lists included, in traces and wherever else a value is shown (§1.2). No program and no trace
changes; three commands still showed lists in another form.

### Changed (0.4.23)

- **`explain`, `plan` and the workspace server write a list as a run does**, `cons(1,cons(2,nil))` and `nil`, and not
  `[1, 2]` and `[]`, as `query` has done since `0.4.18`. In the data of the workspace server's `query`, the `value` of a variable is
  this form, and the member `canonical`, which held it beside the list notation, is gone. A list may still be written
  `[1, 2]` in a program, in a query and in an input line, and `fmt` prints programs with it. JSON output has arrays, as before.
- **The compatibility corpus is recorded for v0.13.12**, on which the language is to close: the same 582 programs with
  the same 772 traces as in `0.4.20`.

### Verified (0.4.23)

- On an Apple M4 Max (macOS): 542 tests, 385 conformance cases on the parallel runtime, also with `metal`, `opencl`, `ane` and
  `xpu`, 375 on the reference machine, and the device checks. A new test compares one value in the trace, `query`,
  `explain`, `plan` and the workspace server.
- `0.4.22` is released on GitHub (tag `v0.4.22`) with its five packages and their checksums, and the page at
  <https://bojingler.github.io/StreamLog/> is that of `0.4.22`. The packages ran the conformance suite on an Apple M3 Ultra, on
  Linux with an RTX 4090 and, for the first time, on Windows 11 with two RTX 5090; the one for Linux on ARM ran an example
  on GitHub's machine only. The notes of `0.4.0`, `0.4.7` and `0.4.10` now warn of the false deadlock that `0.4.22` repairs.

## [0.4.22] - 2026-12-23

A correction release within 0.4. It repairs a false deadlock in programs with groups and replies of the host that were lost,
and brings what the work towards Beta has corrected since `0.4.10`: forms that a closed language should not have are
refused, and the document of the concrete syntax is complete. It has the code of `0.4.21`.

Implements StreamLog Formal Specification v0.13.11. As of `0.4.22`: 541 tests; 385 conformance cases on the parallel
runtime, 375 on the reference machine; 7,826 constants in the Lean development (3,766 theorems), on the three standard axioms
only.

**If a program has groups that can fail, take this version**: the releases `0.4.0`, `0.4.7` and `0.4.10` can end such a run
with a deadlock that the program does not have (*Fixed*, first item).

**A program for `0.4.10` may need a change** (*Refused now*). `streamlog check` names each place in a program and says what to write.

It brings together the pushes `0.4.11` to `0.4.21` of 2026-12-23, compressed below, each item with the version it came in.
In full they are in the commits and in the changelog of `0.4.21`, the last push before the release:
[`52dedc1`](https://github.com/bojingler/StreamLog/blob/52dedc15f1a14184687f54a6a3899c9e984bad7b/CHANGELOG.md).

### Fixed

- **A run no longer ends in a deadlock that the program does not have** (`0.4.16`). Several senders wait at a full mailbox, or
  several receivers at an empty one; one of them is woken, and its group fails before it runs. The wake-up was lost with it:
  the next in the queue slept for ever, and the run ended with status 2 or 3 although a message or a free slot was there. It
  needs a group that fails while one of its members waits together with a task outside; a test program made for it failed
  about once in a hundred runs. With `--inputs eager`, an input could go to a task that was being removed, and be lost.
- **A reply of the host is never lost** (`0.4.15`). A string with a carriage return, a null character or a combining accent was
  written in a form that the reader refused: a program that read a text with CR LF line ends waited for ever. For the same
  reason `fmt` could print a program that `check` refused. Strings have one written form now, and all of it is read.
- **Values of any size come in** (`0.4.15`, `0.4.18`). A list of more than some 10,000 elements was refused in an input line.
- **A run that is stopped from outside gives all its memory back** (`0.4.14`). It concerns processes that run many programs,
  `streamlog mcp` and hosts in Rust; a search shared by several workers could be left behind.
- **`streamlog ref explore` could leave traces out** and still say that every run was explored, in a program that can come
  back to a state it was in (`0.4.20`). The deadlocks it listed, and "deadlocks: none", were right.
- **`streamlog run --inspect` was silent while every task waited for an input** (`0.4.19`).
- **The checker crashed** on some programs with a constructor declared twice (`0.4.20`); the declaration is refused.
- **At the boundary** (`0.4.15`): a value with a `?` in a string was split there; a line that is not UTF-8 ended the input
  without a word; a byte order mark made the first line invalid; a table row that starts with `#` read back as a comment.
- **KL1: a constructor may stand on the left** of an equation between goals, `cons(X, _) = [1, 2]` (`0.4.15`).
- `streamlog conform` cut a string in a script apart at a blank or a parenthesis (`0.4.21`).

### Refused now

A refusal can be lifted later, and what Beta accepts stays accepted. So these go before it.

- **Numbers**: a leading zero, in a program and in an input line, `007`, `00`, `01/2` (`0.4.17`, specification v0.13.11); a number
  directly followed by a letter, `1then` (`0.4.15`); and `1.0` in the formal syntax, which was read as `1 . 0`
  (`0.4.12`, specification v0.13.6).
- **Names of a library module that are not public** (`0.4.13`, specification v0.13.7), in a program that includes the module:
  `listkit::reverse_onto`, `deal`, `merge`, `max_from` and `min_from`; `mapkit::with_key`, `firsts` and `seconds`;
  `numkit::gcd_nat` and `isqrt_from`; `host::ask`, `host::request` and `host::opened`; the constructors of `host::message` and
  `host::order`; the channels `host_out` and `host_in`; and declarations of the program's own in the module's namespace.
- **A clause set over `host::reply` without a clause for further cases** (`0.4.13`): it is an open type, to which a later version may
  add cases.
- **Forms that were read by accident** (`0.4.17`): `rows` with no row after it, and a comma after the last row; `c((x))` for
  a receive; a data type named like a type parameter, such as `φ`; in the KL1 syntax, an aggregate over a name in small letters; a
  JSON object that has a member twice.
- **In a test file, an expectation that would not be read** (`0.4.18`): misspelt, empty, indented or after code. Such a file
  passed before, whatever the program did. A run that shows no event is expected with `% events: none`.

### Changed

- **Specification v0.13.4 to v0.13.11**, by its author: depth-first search is the meaning of the forms that search, for
  good; what a later version may take from a program, and what a library module may; open and closed public types; the
  errata E8 and E9 corrected, which the proofs found; and the numbers above. No rule of typing or of the machines and no required
  trace changes.
- **`docs/syntax.md` is complete and becomes normative with Beta** (`0.4.15`, `0.4.18`). It says what it defines, what Beta promises and
  what not, and has the limits in one table.
- **`int`, `rat`, `string`, `set`, `ch`, `snd`, `rcv`, `fut` and `prom` are free names** for everything but data types (`0.4.12`).
- **`streamlog query` shows values in their written form** (`0.4.18`): `cons(1,cons(2,nil))`, as a run writes them, and no longer
  `[1, 2]`.
- **The arguments after `--` are the program's**, `--help` and `--max-memory` included (`0.4.15`).
- **The replay of a record** takes time in proportion to it, and little memory (`0.4.16`, `0.4.17`): 20,000 entries of
  `examples/soak.kl1` in 4 s and 18 MiB instead of two minutes and 3.7 GiB (one run each on a shared Apple M3 Ultra, not a timed
  run).
- **`streamlog ref explore` tells what led to a deadlock** in words (`0.4.21`): what each task did, which remain, and what each
  waits for. `--moves` prints every move.
- Plainer messages for what newcomers stumble over, and for a run that did not halt (`0.4.19`, `0.4.21`).

### Added

- **First steps, a guide for newcomers** (`0.4.19`; `docs/guides/first-steps.md` and three further parts), for programmers who know no
  logic programming: from a first line to a server on TCP. The tests run its programs and compare what they print. The guides for
  people who know Prolog, KL1, Datalog or actors show what came with 0.3 and 0.4.
- **A compatibility corpus** (`0.4.20`; `corpus/`): 582 accepted programs with the traces they may show. A test holds the checker, both
  machines and `streamlog run` to it. This is a trial recording; the one that counts is made at Beta.
- **Proofs: Theorem 4 and Corollary 1.1 for the calculus of v0.13** (`0.4.15`), with ends, capabilities in messages and groups.
- **`Machine::offer_if_receiving`** for a host in Rust (`0.4.16`).
- **Tests**: the lost wake-up and the strict rule for failed groups, model-checked with loom (`0.4.11`, `0.4.16`); every string that is
  written is read back (`0.4.15`); edits of programs over random data types (`0.4.14`); the public names of the library against its document
  (`0.4.13`).

### Verified

- `0.4.21`, whose code this is: on an Apple M4 Max (macOS) all tests and the conformance cases on the parallel runtime, `metal`, `xpu`
  and the reference machine; on an Apple M3 Ultra (macOS) 24,000 edits of programs, 5,550 of them accepted and run; on Linux with an
  RTX 4090 538 tests, the conformance cases and device checks on every device, `cuda` and `opencl` included. Continuous
  integration on Linux, macOS and Windows.
- `0.4.20` under Windows 11 with two RTX 5090: the device checks of `opencl`, `cuda`, `cuda:1` and `xpu`, and the conformance cases on
  each. No code of a device has changed since. It is the first run on these cards since `0.3.26`.
- Two tests asked for an order that nothing promises, and failed once on a busy machine: the place of a `caught(…)` among the
  lines of a run, and a connection refused at once after the listener was let go of. They ask for what is promised now.
- The verification of this release itself is in its release notes on GitHub.

## [0.4.10] - 2026-12-23

A repair within 0.4. The language, the library, the command line and the formats are those of
`0.4.7`, and every program for `0.4.7` runs unchanged.

Implements StreamLog Formal Specification v0.13.3. As of `0.4.10`: 448 tests; 367 conformance
cases on the parallel runtime, 357 on the reference machine; the Lean build 158 jobs and 7,296
constants (3,504 theorems), on the three standard axioms only.

**If a predicate of a program takes a set of lists or of trees, take this version**: the releases
`0.3.0`, `0.4.0` and `0.4.7` crash on such a program (*Fixed*, first item).

It brings together the pushes `0.4.8` and `0.4.9` of 2026-12-22, compressed below, and one test. In
full they are in the commits and in the changelog of `0.4.9`, the last push before the release:
[`c72830c`](https://github.com/bojingler/StreamLog/blob/c72830cdae2731aafbc6f686ec1915ea93e48fa5/CHANGELOG.md).

### Fixed

- **A program with a predicate that takes a set of lists or trees runs** (`0.4.9`). `run` and
  `ref run` ended with a stack overflow before the first step if any predicate of the program had an
  input `+set(τ)` for a type `τ` that holds itself, such as `+set(list(int))`, called or not; `check`
  accepted the program. The question whether a predicate is a relation over flat rows (§3.6) looked
  into the type of the elements without end. With the versions concerned, give such a predicate the
  elements as a list (`set::to_list`).
- **A value that holds one part many times costs what it weighs in memory**, not what it would weigh
  written out (`0.4.9`). `node(t, t)` made two hundred times over is a value of two hundred nodes.
  Before, a query that made one of some twenty-four levels ran out of 2 GiB, and comparing two of them
  took twice the time for every level, with no limit to end it. Printing such a value still needs its
  whole text and ends at the memory limit, with status 5 (`docs/syntax.md`, *Memory*).

### Added

- **Tests that would have found both.** Programs over random data types that hold themselves and
  each other, with sets, lists, options and pairs in them (`streamlog_gen::values_program`,
  `crates/streamlog-pim/tests/values.rs`): both machines send the same values, and `tabled all` and
  `@gpu all` give what `all` gives where the checker takes them. The generators before knew one
  enumeration and flat rows. 3,000 programs agree; with the check of `0.4.7` the test overflows the
  stack. And terms with shared parts against the same terms written out
  (`crates/streamlog-pim/tests/shared.rs`, `0.4.9`); ten injected faults are caught.

### Verified

- `0.4.9` on fresh clones, on an Apple M3 Ultra (macOS) and on Linux with an RTX 4090: all tests, the
  conformance cases and device checks on every device of either machine, `ane` and `cuda` included, and
  loom; on the M3 Ultra also the Lean build with its audit and 2,000 random programs per property.
  Continuous integration on Linux, macOS and Windows. The verification of this release itself is in its
  release notes on GitHub. The GPUs under Windows were not run; `0.3.26` was the last version verified
  there.

## [0.4.7] - 2026-12-22

A release within 0.4: programs that serve over TCP, a repair of the host's library, and a
runtime that no longer slows down with the size of the values it carries. With the two servers
below, every program that 0.4 names runs (ROADMAP).

Implements StreamLog Formal Specification v0.13.3, which corrects erratum E7 in the wording of
Lemma 11; no rule, verdict or trace differs from v0.13.2. A program for `0.4.0` that calls the
procedures of the library needs no change. As of `0.4.7`: 442 tests; 367 conformance cases on
the parallel runtime, 357 on the reference machine; the Lean build 158 jobs and 7,296 constants
(3,504 theorems), on the three standard axioms only.

**If a program uses the module `host` inside groups that can fail, take this version instead of
`0.4.0`** (*Fixed*, first item).

It brings together the pushes `0.4.1` to `0.4.6` of 2026-12-22, compressed below, each item with
the version it came in. In full they are in the commits and in the changelog of `0.4.6`, the last
push before the release:
[`69d00d9`](https://github.com/bojingler/StreamLog/blob/69d00d973c3a5e62619c7417ba96dc37e650f28f/CHANGELOG.md).

### Added

- **TCP** (`0.4.4`; `docs/syntax.md`, *TCP*). The module `host` has `listen`, `connect`, `accept`,
  `receive`, `receive_line`, `send`, `send_line` and `finish`. A listener or a connection closes by
  itself when no task holds it any more, so a worker that ends, fails or is removed with its group
  closes its connection. Every request that can wait has a time limit, after which the reply is
  `host::late` and nothing is lost. Addresses are granted with `--allow-listen` and
  `--allow-connect`; `--max-connections` (256) limits how many are open. A run that uses the
  network can be recorded, and replays without one. Text in UTF-8 only, and no encryption.
- **A key-value server under a supervisor** (`0.4.5`; `examples/kv-server.kl1`). Its test kills 60
  workers at random moments while eight clients work: every `put` that was answered is kept, and
  only the clients of killed workers notice.
- **A program analysis that serves an editor** (`0.4.6`; `examples/knowledge/analysis-server.kl1`,
  with `tools/facts.py` in the editor's place): undefined names, unused definitions and the uses of
  a definition, from rules with negation over the facts as they are at that moment. Its test
  changes a project at random and compares every answer with a computation of its own.

### Changed

- **Specification v0.13.3** (`0.4.2`). The proofs have the new regression case R40 and the added
  sentence of Lemma 11. All seven errata found so far are corrected.
- Terms share their arguments (`0.4.5`). A term that holds the same part many times is small in
  memory, while whatever looks at all of it still takes the time of the whole tree
  (`docs/syntax.md`, *Memory*).

### Fixed

- **The host survives its clients** (`0.4.3`). When a group removed a task that was waiting for a
  reply of the host, the module's server failed with it, and every other task lost the clock,
  timers, files and the rest. This concerns `0.3.14` to `0.4.2`, the release `0.4.0` included.
- **Time that grew with the square of the size, or with the length of the run.** No result was
  wrong:
  - a server slowed down with every connection it had served, in programs with channel ends or
    groups (`0.4.4`);
  - a walk down a list that came in a message or from a built-in copied the rest of the list at
    every element (`0.4.5`);
  - a search through a set with `member` copied the set at every element (`0.4.6`);
  - a task that carried a large value paid for its size at every step, in programs with channel
    ends (`0.4.6`).

### Measured

On an M4 Max with other work on it, so the factors are the result and not the times:

| | before | after |
| --- | --- | --- |
| 400 calls of `mapkit::put` on a map of 800 keys | 10.6 s | 0.17 s |
| the facts of one file out of 16,000 | 5.7 s | 0.03 s |
| a set of 10,000 numbers carried through 20,000 rounds | 1.4 s | 0.06 s |

A server that took 8,000 connections one after the other stayed at 46 MiB (`0.4.4`).

### Verified

- Each push on the M4 Max and by continuous integration on Linux, macOS and Windows; `0.4.4`
  failed two tests on Windows and came to `main` only with `0.4.5`, which repairs them. The code of
  the GPU devices has not changed since `0.4.0`. The verification of this release on fresh clones, GPUs
  included, is in its release notes on GitHub and in the entry of `0.4.8`.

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
