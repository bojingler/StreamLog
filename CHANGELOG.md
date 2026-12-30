# Changelog

All notable changes to the StreamLog implementation are recorded here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and the implementation follows
[Semantic Versioning](https://semver.org/spec/v2.0.0.html).

Implementation versions are separate from the version of the specification. Each entry names
the specification version it implements. The specification keeps its own change history in
`spec/foundation_specification.md`.

Only the current release keeps its details here: its own section, and the entries of the
pushes since it under *Unreleased*. Everything before is compressed. At a release the entries of the
pushes that led to it are compressed into its section, and the releases before it shrink to a summary
with a link to the changelog at their tag. Nothing is lost: every detail remains with its commit, in
the commit message and in this file as it stood at that commit.

## [Unreleased]

### `1.0.0-beta.18`

**No recursion over predicates with up to four arguments keeps every way to a row in memory any more.** Nothing changed in the language, and no answer changed.

#### Changed

- **Recursions of any form go by indices.** What was neither a closure nor a chain joined, sorted and compared in every round, and all that a round derived stood in memory at once: a points-to analysis with fields, whose rows are derived
  some hundred times each, took 13 GB for two million rows. Now each rule goes through the new rows of one of its atoms and looks the others up, in an order that follows the sizes of the relations, and a derived row
  that is there already is dropped at once. New rows that differ only in a value which the rule passes on to its head share one search. The rows, the rounds and the inferences are the same as before, on every device. `streamlog plan` says `by indices` ([`docs/syntax.md`](docs/syntax.md), [`docs/device-abi.md`](docs/device-abi.md), *Recursions of any
  form*). Rules with an aggregate or a computed value in the recursion keep the joins. So does a recursion for which they are the faster way: one that finds few rows twice, on a graphics card above all, or a small one over a large table.
- **A round that is too large for the joins is no error any more** in such a recursion either. It begins again by indices.
- In the crate `streamlog-delta` a component says whether it went this way (`ComponentReport::by_index`), and tests may ask for it (`Dense::Lookups`).

#### Measured

On the M4 Max, which did nothing else, 2026-12-31, with `cores`; medians of five, from start to exit. The analysis is `examples/knowledge/points-to.kl1` after Andersen, with fields, over made-up programs.

| Variables | Rows | `1.0.0-beta.17` | now |
| --- | ---: | ---: | ---: |
| 2,000 that share much | 2.1 million | 2.07 s, 12,928 MiB | 0.13 s, 173 MiB |
| 100,000 with many loads and stores | 0.7 million | 0.39 s, 265 MiB | 0.14 s, 212 MiB |
| 200,000 | 0.2 million | 0.10 s, 116 MiB | 0.08 s, 161 MiB |
| 1,000,000 | 1.4 million | 0.52 s, 722 MiB | 0.36 s, 906 MiB |
| 4,000,000 | 5.7 million | 2.07 s, 2,862 MiB | 1.45 s, 3,757 MiB |

Where rows are rarely found twice the indices take somewhat more memory than the joins did.

#### Verified

On an Apple M3 Ultra and on Linux with an RTX 4090. The machine with Windows and two RTX 5090 has not seen this version yet.

- 862 tests, those of the core, the runtime and the bulk engine once more with sets and thresholds cut small (`--cfg small_pieces`), the 385 conformance cases on every device, and every device check.
- 15,000 random components over predicates with one to four arguments have the rows, the rounds and the inferences of the definition, and 26,766 recursions in 40,000 random programs those of the joins.
- Of 37 faults that were put into the new code on purpose, the tests find all.

## [1.0.0-beta.17] - 2026-12-31

The eleventh published beta. **Recursions of several predicates that call each other are evaluated without joins, and a program may walk through a long text character by character.** Nothing changed in the language, and no answer changed.

### Changed

- **Predicates with two arguments that call each other go row by row.** The rules of a points-to analysis, `va(X, Y) :- vf(Z, X), ma(Z, W), vf(W, Y)` and others like it, are chains: each atom leads to the next by one variable. Until now
  such a component joined, sorted and compared in every round. Now each first argument belongs to one thread, which marks what is there and follows the chain from what is new. The rows, the rounds and the
  inferences are the same as before, on every device. Such a component begins with joins, and leaves them when they take too long for the new rows that they find.
  So a recursion that finds few rows twice still ends with joins, above all on a graphics card, and so does a small one over a large table. `streamlog plan` says `row by row` ([`docs/syntax.md`](docs/syntax.md), [`docs/device-abi.md`](docs/device-abi.md), *Predicates that call each other*).
- A closure by squares, `p(X, Z) :- p(X, Y), p(Y, Z)`, and the same generation go this way too, until a round is large enough for the bit matrices.
- **A round that is too large for the joins is no error any more** in such a component. It begins again row by row, which needs memory for the rows and not for each way to find them.
- **A character of a long text is found at once.** `string::code`, `string::slice` and `string::length` counted from the front at each call, so a walk through a text of 1.3 million characters took 12 s. A string of more than 256 bytes now
  notes where its characters begin when somebody first asks for one. In the crate `streamlog-core` the strings of terms have a type of their own for that, `Text`, which is made from a `&str`, a `String` or an `Arc<str>` as before and reads as a `str`.
- The task of a `host::alarm` may begin after the work that it bounds is done, on a machine with much to do; a `cancel` finds nothing then, and the alarm stands. That was always so, and [`docs/syntax.md`](docs/syntax.md) says it now.
- When a graphics card has no memory for a buffer, the message says so (`a buffer of 13312 MiB is too large for the device`) instead of the number of an error.
- In the crate `streamlog-delta` a component says whether it went this way (`ComponentReport::by_rows`), and tests may ask for it (`Dense::Chains`) or for joins until the matrices pay (`Dense::Joined`).

### Measured

On the M4 Max, which did nothing else, 2026-12-31, with `cores`; medians of five, from start to exit. The points-to analysis has three predicates over the assignments and dereferences of a made-up program.

| Program | `1.0.0-beta.16` | now |
| --- | ---: | ---: |
| points-to, 8,000 variables, 1.9 million inferences | 0.04 s, 82 MiB | 0.02 s, 36 MiB |
| 30,000 variables, 7.2 million | 0.10 s, 275 MiB | 0.04 s, 99 MiB |
| 200,000 variables | 0.51 s, 1,956 MiB | 0.20 s, 544 MiB |
| 30,000 variables that share more | 1.70 s, 15,725 MiB | 0.15 s, 337 MiB |
| the same generation, 100,000 nodes, 90,000 links | 0.05 s, 63 MiB | 0.04 s, 69 MiB |
| a closure by squares of that graph | 0.06 s, 161 MiB | 0.06 s, 169 MiB |
| of 20,000 nodes and 30,000 links, 28 million pairs, by matrices in the end | 0.63 s, 1,100 MiB | 0.63 s, 1,101 MiB |
| of 4 million nodes and 2.8 million links, 8.4 million pairs that mostly come once | 0.80 s, 2,109 MiB | 0.87 s, 2,421 MiB |
| the same with `metal` | 0.55 s, 1,573 MiB | 0.54 s, 1,579 MiB |
| a small recursion over a table of two million rows, three programs | 0.45, 0.49 and 0.41 s | 0.44, 0.61 and 0.41 s |
| a walk with `string::code` through 1.3 million characters | 12.5 s (once) | 0.10 s |

So a recursion may take somewhat longer than before, if it ends soon after the joins were left. On Linux with an RTX 4090, which was not reserved for this, so only roughly: the closure by squares of 2.8 million links takes 0.09 s of the engine's time with `cuda`, as before, since it ends with joins, and a points-to analysis with
a million variables 0.8 s instead of 2.4 with `cores`.

### Verified

On an Apple M3 Ultra and on Linux with an RTX 4090. What ran under Windows, with two RTX 5090, is in the notes of the release.

- 855 tests, those of the core, the runtime and the bulk engine once more with sets and thresholds cut small (`--cfg small_pieces`), the 385 conformance cases on every device, and every device check.
- 30,000 random programs whose predicates call each other, some of them with a flaw that keeps the joins, have the rows, the rounds and the inferences of the joins, and the small ones the rows of the definition.
- Of 37 faults that were put into the new code on purpose, the tests find all.

## [1.0.0-beta.16] - 2026-12-31

The tenth published beta, with the pushes `1.0.0-beta.15` and `1.0.0-beta.16`. **Knowledge that changes a little costs what the change costs.** Nothing changed in the language, and no answer changed.

In short: a changed set shares all but a small part with the last one, also if another task, a message or the bulk engine still holds that. A large answer is made from the last one: with 10,000 links and one changed in every
round, a question about all that a node reaches took 0.080 ms a round instead of 0.37 on the M4 Max. A question about any of many values, `exposed(X) :- reach(X, Y), sensitive(Y)`, is one search. A clause with a constant or a repeated variable in its head may have an aggregate again, which
had been refused since `0.2.23`.

It passed with 844 tests on macOS, 842 on Linux and 831 under Windows, and 385 conformance cases on the runtime and every
device. The full entry is in the changelog at its tag:
[`v1.0.0-beta.16`](https://github.com/bojingler/StreamLog/blob/v1.0.0-beta.16/CHANGELOG.md).

## [1.0.0-beta.14] - 2026-12-30

The ninth published beta. **It mended bulk queries that could miss rows where a rule names a number beyond 32 bits** as the result of a computation or of a sum, since `0.3.0`, or in the head of a clause of a recursive predicate over a set that the query
asks for, since `1.0.0-beta.13`. `@gpu all` and `tabled all` were concerned, `all` and `--device rows` not. Nothing changed in the language.

In short: relations follow their sets. A program that adds a fact to a set, or takes one out, and asks again gets its answer from the relations of the last set, corrected where the change touches them: with 8,000 hosts a round of `exposure.kl1` took 7.1 ms
instead of 157 on the M4 Max. A set that nobody reads any more becomes the next one instead of being copied. A question to a rule above a recursion computes only what the rule reads of it. A round of joins waits three times for a GPU instead of twenty. The README says what
StreamLog is for, and what not, after an assessment by an agent that knew nothing but the repository; the rest of it went to pages of its own, and [`docs/credits.md`](docs/credits.md) says whose work this rests on.

It passed with 826 tests on macOS and 824 on Linux, and 385 conformance cases on the runtime and every device. The full entry is in the changelog at its tag:
[`v1.0.0-beta.14`](https://github.com/bojingler/StreamLog/blob/v1.0.0-beta.14/CHANGELOG.md).

## [1.0.0-beta.13] - 2026-12-27

The eighth published beta. **A question about a changing relation is answered without computing all of it, and the memory limit is that of the
machine.** Nothing changed in the language. **Bulk queries of this version and of those before can miss rows** where a rule names a number beyond 32 bits, since `0.3.0`: `1.0.0-beta.14` mended it.

In short: if a query names a constant and its relation depends on a set, only what it asks for is computed: a service that adds a link to a graph of 10,000 links in every round and asks what
a node reaches took 0.86 ms a round instead of 21 on the M4 Max. A set is turned into a relation in one pass. The memory limit is four fifths of what the machine or the container has, instead of 8 GiB
everywhere, and counts what the system's allocator takes and the buffers of a GPU that shares the machine's memory; `streamlog mcp` keeps to 2 GiB.

It passed with 792 tests on macOS, 790 on Linux and 779 under Windows, and 385 conformance cases on the runtime and every
device. The full entry is in the changelog at its tag:
[`v1.0.0-beta.13`](https://github.com/bojingler/StreamLog/blob/v1.0.0-beta.13/CHANGELOG.md).

## [1.0.0-beta.12] - 2026-12-26

The seventh published beta. **It mended a fault in the workspace server: `streamlog mcp` read tables from outside its directory**, since `0.3.0`, and
its tool `test` followed include lines out of it, since `0.2.0`. If you use the server on programs of others, use this version or a later one. The
commands of the command line were not affected. Nothing changed in the language, and nothing in how programs run.

In short, besides: `CONTRIBUTING.md` and forms for a new issue say where to report and to ask, a crash says where to report it, and `SECURITY.md`
asks for less in private.

It passed with 774 tests on macOS, 772 on Linux and 761 under Windows, and 385 conformance cases on the runtime and every
device. The full entry is in the changelog at its tag:
[`v1.0.0-beta.12`](https://github.com/bojingler/StreamLog/blob/v1.0.0-beta.12/CHANGELOG.md).

## [1.0.0-beta.11] - 2026-12-26

The sixth published beta. **StreamLog is on crates.io.** Nothing changed in the language, and nothing in how programs run. **If you use
`streamlog mcp`, leave it**: the server read tables from outside its directory. `1.0.0-beta.12` mended it.

In short: a host in Rust names `streamlog-host` in its `Cargo.toml`, and `cargo install streamlog` builds the command line; a clone is needed for
neither. Ten more crates come with them, the inside of StreamLog, which promise nothing. The modules of the standard library moved to
`crates/streamlog-syntax/lib/`.

It passed with 772 tests on macOS, 770 on Linux and 759 under Windows, and 385 conformance cases on the runtime and every
device. The full entry is in the changelog at its tag:
[`v1.0.0-beta.11`](https://github.com/bojingler/StreamLog/blob/v1.0.0-beta.11/CHANGELOG.md).

## [1.0.0-beta.10] - 2026-12-26

The fifth published beta, with the pushes `1.0.0-beta.8` to `1.0.0-beta.10`. Nothing changed in the language.

In short: a program in Rust runs StreamLog through one small crate, `streamlog-host`, with programs, runs, values, queries and the services of
the module `host`, and the command line is such a host itself. The other crates are the inside from then on, and nothing in them is promised.
Recursions over uneven graphs by bit matrices use the threads of a large machine better: over `loc-Brightkite` 0.41 s instead of 0.92 on 128
threads. `streamlog query` computes no relation in advance. With `--trace`, an input stands in the trace where its task took it, also with
`--inputs eager`.

It passed with 771 tests on macOS, 769 on Linux and 758 under Windows, and 385 conformance cases on the runtime and every
device. The full entry is in the changelog at its tag:
[`v1.0.0-beta.10`](https://github.com/bojingler/StreamLog/blob/v1.0.0-beta.10/CHANGELOG.md).

## [1.0.0-beta.7] - 2026-12-25

The fourth published beta, with the pushes `1.0.0-beta.6` and `1.0.0-beta.7`. Nothing changed in the language.

In short: the top-down search is a machine with registers, in the line of Warren's abstract machine of 1983, and waits less for its
data. Timed on three machines against `1.0.0-beta.5`, `once`, `if` and `all` are 2.7 to 5.5 times as fast on one worker and 1.8 to 4.7 times with
every thread at work, and a machine passes a billion logical inferences a second top-down as well: 3.4 to 3.6 billion on the Threadripper, 1.0
on the M4 Max. A step of a search is a call of a predicate or the return to an alternative, which `streamlog query --max-steps` and the
workspace server count; each equation was one as well. `streamlog bench` gives a task ten times as much to do.

It passed with 718 tests on macOS, 716 on Linux and 705 under Windows, and 385 conformance cases on the runtime and every
device. The full entry is in the changelog at its tag:
[`v1.0.0-beta.7`](https://github.com/bojingler/StreamLog/blob/v1.0.0-beta.7/CHANGELOG.md).

## [1.0.0-beta.5] - 2026-12-25

The third published beta, with the pushes `1.0.0-beta.4` and `1.0.0-beta.5`. Nothing changed in the language. **It mended a fault of
`1.0.0-beta.3`**: a run that ended could lose the last of a text sent over TCP.

In short: without `--device` a run evaluates everything on `cores`, every core of the processor. A recursion that keeps an
argument is evaluated for each value of it by itself, with any number of constants, where one machine passes a billion inferences a
second; the same generation, and closures over relations with more columns, go over to bit matrices. A large relation is
there for the first query much sooner and with a fraction of the memory. Under Windows a machine with more than 64 threads is used whole.
Three machines were timed, each alone with the run: against `1.0.0-beta.2` the search was two to seven times as fast, a million
tasks 14 to 19 times, a table of a million facts 25 to 39 times.

It passed with 701 tests on macOS, 699 on Linux and 688 under Windows, and 385 conformance cases on the runtime and every
device. The full entry is in the changelog at its tag:
[`v1.0.0-beta.5`](https://github.com/bojingler/StreamLog/blob/v1.0.0-beta.5/CHANGELOG.md).

## [1.0.0-beta.3] - 2026-12-25

The second published beta, with the pushes `1.0.0-beta.2` and `1.0.0-beta.3`. Nothing changed in the language. **If your
programs use TCP, leave it**: a run that ended could lose the last of what it had sent. `1.0.0-beta.5` mended it.

In short: most of the optimizations of the beta period, for the parallel runtime, the search, the joins on every device,
`xpu`, batches and large tables, and closures that go over from joins to bit matrices; `textkit`, a library module for
text; `check` tells every error of the text and of names at once; `streamlog test` looks for rare deadlocks and can test
programs that use the clock, files or the network; `explain` answers queries with relation arguments; a grant for a single file. What
a program sent arrives also when it has let go of the connection and the reader is slow, a fault since `0.4.4`, and Rust 1.85 is
enough to build StreamLog, as the README had said. In Lean, Theorems 4 and 5 and Corollary 1.1 on the hypotheses of §4 alone.

**What you may notice if you come from `1.0.0-beta.1`:** a worker takes the newest of its tasks next, not the oldest. A program with
more than one possible trace may show another one than before as a rule, and a task that has waited long may wait longer while
its worker is given new ones all the time. Every task still has its turn (§5, F2).

It passed with 684 tests on macOS, 682 on Linux and 671 under Windows, and 385 conformance cases on the runtime and every
device. The full entry is in the changelog at its tag:
[`v1.0.0-beta.3`](https://github.com/bojingler/StreamLog/blob/v1.0.0-beta.3/CHANGELOG.md).

## [1.0.0-beta.1] - 2026-12-24

The first beta. **The language is closed**: a program that this version accepts is accepted by every
later version and keeps its meaning.

Implements StreamLog Formal Specification v0.13.12, at which its author closed the specification on
2026-12-24. As of `1.0.0-beta.1`: 544 tests; 385 conformance cases on the parallel runtime and every
device, 375 on the reference machine; the Lean build 200 jobs and 8,612 constants (4,209 theorems), on the three
standard axioms only.

It has the pushes `0.4.11` to `0.4.21`, which `0.4.22` released, and `0.4.23`
([`3e815c2`](https://github.com/bojingler/StreamLog/blob/3e815c2e41f6379534b3e45dcecafca191d3fe4c/CHANGELOG.md)).

### What Beta promises

Two sentences in `docs/syntax.md` (*What is normative, and what is promised*) say it, with a table of
where each part is defined:

- *Promised*: which programs are accepted and what they mean, the written form of values, the traces, the
  exit status with its diagnostic, and `streamlog run <file>` with `--trace`. So are both grammars, the
  published names and answers of the library, JSON and TSV as written and read, and that limits only rise.
- *Not promised*: the other options of the commands, the layout of `query`, what `explain` and `plan`
  print, the workspace server's protocol, the test equipment; the wording of messages; which of several
  admissible traces a run shows; speed, memory use and the device that computes a query. The interface
  for hosts in Rust is frozen with `1.0.0`.

After this only conservative extensions come. There is one exception: if the checker accepts a program that the
specification refuses, a repair may refuse it, and this file will say so.

### If you come from an alpha version

**From `0.4.22`** no program has to change, and none shows another trace. **From `0.4.10` or before**, `streamlog check`
names each place that has to change and says what to write; `streamlog test` does so for test lines:

- **Numbers**: no leading zero, in a program and in an input line (`7`, not `007`); no letter directly
  after a number (`1then`); no `1.0` in the formal syntax, which was read as `1 . 0`.
- **The library**: only the public names of a module, in a program that includes it. No longer callable are
  `listkit::reverse_onto`, `deal`, `merge`, `max_from` and `min_from`; `mapkit::with_key`, `firsts` and
  `seconds`; `numkit::gcd_nat` and `isqrt_from`; `host::ask`, `host::request` and `host::opened`; the
  constructors of `host::message` and `host::order`; and the channels `host_out` and `host_in`. A program
  declares nothing in the module's namespace.
- **`host::reply` is an open type**: a clause set over it ends with a clause that takes every further case.
- **Forms that were read by accident**: `rows` with no row after it, a comma after the last row, `c((x))` for
  a receive, a data type named like a type parameter, an aggregate over a name in small letters in the KL1
  syntax, a JSON object that has a member twice.
- **Test files**: an expectation that would not be read, because it is misspelt, empty, indented or after code,
  fails the file. A run that shows no event is expected with `% events: none`.

**If a program has groups that can fail, leave `0.4.0`, `0.4.7` and `0.4.10`**: they can end a run with a
deadlock that the program does not have.

### In short

Every value has one written form, its constructor term, also in `explain`, `plan` and the workspace server; `docs/syntax.md`
is normative; the compatibility corpus is sealed, and later versions are held to it; the skills were evaluated on five
new tasks. In Lean, Theorems 1, 2 and 3 of v0.13 are proved under the standing hypotheses of §4 alone, and with them we
corrected a claim: the theorem as released since `0.4.0` did not cover programs that have a procedure, although we said it
did. The full entry is in the changelog at its tag:
[`v1.0.0-beta.1`](https://github.com/bojingler/StreamLog/blob/v1.0.0-beta.1/CHANGELOG.md).

## [0.4.22] - 2026-12-23

A correction release within 0.4. It repairs a false deadlock in programs with groups that fail, which `0.4.0`,
`0.4.7` and `0.4.10` can report, and replies of the host that were lost; it refuses the forms that a closed
language should not have (listed above, *If you come from an alpha version*).

Implements StreamLog Formal Specification v0.13.11. In short: `docs/syntax.md` complete, with what Beta promises;
*First steps*, a guide for newcomers in four parts; the compatibility corpus in a trial recording;
`ref explore` complete also where a program comes back to a state, with what led to each deadlock in words; the
replay of a record in linear time; in Lean, Theorem 4 and Corollary 1.1 for the calculus of v0.13, whose proof
found the errata E8 and E9. It passed with 541 tests and 385 conformance cases. The full entry, with the pushes
`0.4.11` to `0.4.21`, is in the changelog at its tag: [`v0.4.22`](https://github.com/bojingler/StreamLog/blob/v0.4.22/CHANGELOG.md).

## [0.4.10] - 2026-12-23

A repair within 0.4: a program with a predicate that takes a set of lists or trees runs, where `0.3.0`, `0.4.0` and
`0.4.7` crash; and a value that holds one part many times costs what it weighs in memory and not what it would
weigh written out. Implements v0.13.3. It passed with 448 tests and 367 conformance cases. The full entry is in the
changelog at its tag: [`v0.4.10`](https://github.com/bojingler/StreamLog/blob/v0.4.10/CHANGELOG.md).

## [0.4.7] - 2026-12-22

A release within 0.4: programs that serve and call over TCP (`docs/syntax.md`, *TCP*), with a key-value server
under a supervisor and a program analysis that serves an editor in `examples/`; and a host that survives the
clients that a group removes, where `0.4.0` could lose its clock, timers and files.

Implements v0.13.3, which corrects erratum E7 in the wording of Lemma 11. A server no longer slows down with the
connections it has served, nor a task with the size of the values it carries. It passed with 442 tests and 367
conformance cases. The full entry, with the pushes `0.4.1` to `0.4.6`, is in the changelog at its tag:
[`v0.4.7`](https://github.com/bojingler/StreamLog/blob/v0.4.7/CHANGELOG.md).

## [0.4.0] - 2026-12-22

The fourth alpha release, *Systems that stay up*: channels that close, promises carried by
messages, and groups of tasks that report one outcome; a host that gives programs time,
files and chance; runs that can be recorded, replayed, inspected, counted and stopped; and a
runtime whose memory stays bounded, shown by a run of 72 hours. The process layer is proved
in Lean, for the language of v0.12 and again for that of v0.13.

Implements StreamLog Formal Specification v0.13.2; `0.3.0` implemented v0.12.1. v0.13 adds channel ends,
closing and abandonment, capabilities in messages, `on`, and groups; v0.13.1 and v0.13.2 correct the errata E5 and
E6.

In short: the module `host` with the clock, cancellable timers, random numbers, arguments, environment variables
and files, each granted on the command line; JSON at the boundary; `--record` and `streamlog replay`,
`--counters`, `--inspect`, and runs that SIGTERM stops with their reports; names that nothing reaches any more
are reclaimed; dense relations as bit matrices on the cores, the GPUs and the Apple Neural Engine; the instances of
relation arguments computed on the device; the programs of 0.4 in `examples/`, one of which kept a GPU at work for
69 hours; in Lean, Lemma 11, Theorems 1 to 3 and Corollary 1.1. It passed with 419 tests and 367 conformance cases
on the parallel runtime and every device. The full entry, with the measurements and the pushes `0.3.1` to `0.3.42`,
is in the changelog at its tag: [`v0.4.0`](https://github.com/bojingler/StreamLog/blob/v0.4.0/CHANGELOG.md).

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
