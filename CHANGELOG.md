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

### Added

- **`streamlog-host`, the crate for hosts in Rust.** Until now a host worked with five crates that show the inside of StreamLog and change
  with every optimization. Now there is one crate with a small interface: `Program` reads and checks a program from a file or a text, `start`
  runs it, `Run` gives its events and takes its inputs, and `ask` gives the answers to a query. Values are made from Rust's own
  types and turned into them, and are read and written as text and as JSON. `docs/syntax.md`, *Embedding*, has the table and the rules, and the
  pages of the crate an example for every step.
  - *The module `host` works in an embedded program*: `Options::serve` grants the clock, random numbers, arguments, environment
    variables, files and addresses, each by name. What is not granted is answered with `"not allowed"`.
  - *Any way of waiting*: a loop over the events, a wait with a limit, or a function that the run calls when there is something to read, for a host
    with a loop of its own. Threads may share a run.
  - *A query reads no file*: the program is asked as it was read, and its tables are shared and not read again. A file with facts and
    rules alone, without an initial process, can be asked, and not started.
  - From `1.0.0` on this crate follows semantic versioning; in the beta it may still change. `crates/streamlog-host/interface.txt` lists
    all of it, and a test compares.

### Changed

- **The command line is such a host itself** (`1.0.0-beta.9`). `streamlog run` reads the events of a `Run` and offers its inputs to it, `streamlog
  test` does the same with the host that a test describes, and `streamlog query` takes its answers from `Answers`. So the interface is used
  by a real host from the start, and there is one loop that serves clock, files and network instead of two. Beyond the interface it takes what its
  reports on standard error need (`--counters`, `--batches`, `--record`, `--inspect`, `--bulk-report`).
  - With `--trace`, an input stands in the trace where its task took it, also with `--inputs eager`; before, it was written when the offer had
    returned.
  - A host is told the seed of the random numbers, and what a device that it named could not do, as an `Event::Note`.
- **For hosts in Rust that use `streamlog-pim` and its neighbours**: these crates are the inside from now on, and nothing in them is
  promised. The skill `streamlog-embedding` shows the new way, and a host that stays with the old one still compiles.

### Faster

- **Recursions over uneven graphs, by bit matrices** (`1.0.0-beta.10`). Some steps gave each thread as many rows as the others, although a few rows
  may hold most of the pairs; then most threads waited for one. Now they are cut into many small parts. Timed on the Linux machine with 128
  threads (2026-12-26, medians of five, old and new in turn), the same generation over `brightkite-down` takes 0.41 s instead of 0.92, over
  `fe_sphere` 0.23 instead of 0.29; four other questions take about the same time as before.
- **`streamlog query` computes no relation in advance.** Only the bulk queries of processes read `ext(p)`, and a query has none, but the
  program was compiled as if it had. Now it does not wait for them.

## [1.0.0-beta.7] - 2026-12-25

The fourth published beta, with the pushes `1.0.0-beta.6` and `1.0.0-beta.7`. **Nothing changes in the language**: every program
means what it meant, and gives its answers in the same order.
**The search of `once`, `if` and `all` is much faster**, 2.7 to 5.5 times on one worker and 1.8 to 4.7 times with every thread at
work, and a machine passes a billion logical inferences a second top-down as well: the M4 Max just reaches it, the Threadripper makes 3.4 to 3.6 billion.

### Changed

- **A step of a search is a call of a predicate or the return to an alternative.** Each equation was one as well. So
  `streamlog query --max-steps`, the step limits of the workspace server and `Answers::next` let a search get further with the
  same number, and a turn of a task holds more of it.
- **A comparison that rules a clause out does so before the clause is tried** (*Faster*, below). `streamlog query` says more
  often that an answer is the last one, because no alternative is left behind, and an or-parallel search hands over fewer parts that
  fail at once.
- **`streamlog bench` gives a task ten times as much to do** by default (`--rounds`, 3,000 instead of 300): a task had become so short that
  starting the workers counted in the rates. The arithmetic makes a tenth as many sums as there are rounds, so as many as before.

### Faster

**The top-down search is a machine with registers** now, in the line of Warren's abstract machine of 1983. Before, it walked over
the goals of a clause, and each variable had a cell of sixteen bytes in the frame of its call.

| Silent machines, medians; `1.0.0-beta.5` → `1.0.0-beta.7` | M4 Max | Linux | Windows |
| --- | ---: | ---: | ---: |
| Naive reverse, one worker, million inferences a second | 22.9 → 92.5 | 13.1 → 65.3 | 15.8 → 87.3 |
| the same, every thread with a task of its own | 264 → 1,043 on 16 | 767 → 3,385 on 128 | 773 → 3,632 on 128 |
| One `all` over a tree of reversals, 16 workers, seconds | 0.053 → 0.013 | 0.077 → 0.016 | 0.073 → 0.014 |
| All boards of twelve queens, one worker, seconds | 3.27 → 1.22 | 4.61 → 1.60 | 4.45 → 1.30 |
| the same, the best number of workers | 0.295 → 0.118 | 0.143 → 0.078 | 0.178 → 0.094 |
| Sums of small integers, million numbers a second | 16.6 → 67.4 | 9.8 → 47.8 | 11.5 → 55.3 |
| Sums of integers of 31 digits | 3.6 → 4.4 | 1.8 → 2.6 | 1.9 → 2.7 |
| A tree of a million tasks, one worker, seconds | 0.466 → 0.331 | 0.857 → 0.641 | 0.738 → 0.531 |
| the same, 16 workers | 0.120 → 0.111 | 0.237 → 0.226 | 0.192 → 0.184 |
| A ring of 10,000 tasks, a million passes, one worker | 0.323 → 0.269 | 0.541 → 0.451 | 0.530 → 0.432 |

What `1.0.0-beta.6` changed:

- **Clauses are compiled to operations**, and the arguments of a call are passed in registers. A variable has a cell only if a term names
  it, a call is to bind it, or it is read after the next call. The modes, which the checker has proved, say where a term is ground
  and needs no occurs check.
- **A cell has eight bytes** instead of sixteen and no pointer that must be counted. Integers of up to 61 bits stand in it; what
  arrives in a message, strings, sets and larger integers stand in a table of the task.
- **A clause that cannot match is not tried**: neither where the constructor of an argument excludes it, nor where a
  comparison before the first call does, such as `N > 0` beside a clause for `0`. Then no choice point is left behind either.
- **More last calls.** An equation that has held is not looked at again, and one that only builds an output after the last call is made
  before it, where the call cannot see the variable. So `append` keeps nothing for each element, in either syntax, whatever the
  length of the list.
- **`if` and `once` with a single comparison or built-in** are answered at once, without a search.

**The search waits less for its data** (`1.0.0-beta.7`). On a list, where the next element stands is only known once this one has been
loaded. `1.0.0-beta.6` then looked up in tables which clause fits and where its operations are, and all of that waited for the element.

- **The constructor is compared and not looked up**, where one clause alone may match it. The processor predicts the branch and goes on
  with the clause while the element is still being loaded. On the M4 Max this alone took a third off an inference on lists of up
  to a hundred elements.
- **Arguments stay where they are.** There is one set of registers instead of two. A variable that the next call gets goes to its
  place there at once, and only what is not in its place is moved: in `append` one argument of three.
- **The arguments of a small term stand beside its constructor**, one load less from element to element.
- **The registers are on the stack of the worker**, so that no two workers write in one line of the cache. On 128 threads that alone
  made the difference between 2.0 and 3.6 billion inferences a second.

Bulk queries take the same time as before. The naive reverse was timed twice with `1.0.0-beta.7`: 1,043 and 999 M on the M4 Max, 3,385 and
3,494 M under Linux, 3,632 and 3,679 M under Windows.

### Verified

- On an Apple M4 Max: 718 tests, 385 conformance cases on the runtime and on `cpu`, `rows`, `host`, `cores`, `metal`,
  `opencl`, `ane` and `xpu`, 375 on the reference machine, every device check, the Lean build and loom. On Linux with an
  RTX 4090: 716 tests, the cases and the device checks, `cuda` and `opencl` included, and loom. Under Windows with two
  RTX 5090: 705 tests, the cases and the device checks, `opencl`, `cuda` and `cuda:1` included, and loom.
- The search is compared with the reference machine: on Linux 73,002 runs of 2,000 random programs gave its traces, with more than
  8,500 parts of searches handed from one worker to another. 45 faults were put into the search on purpose; the tests find all
  but two, which cost work and change nothing else.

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
