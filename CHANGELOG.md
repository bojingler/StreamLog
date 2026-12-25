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

The pushes `1.0.0-beta.6` and `1.0.0-beta.7` (2026-12-25) change nothing in the language: every program means what it meant.
**The search of `once`, `if` and `all` is two and a half to five times as fast**, and a machine passes a billion logical inferences a second
top-down as well: the M4 Max just reaches it, the Threadripper makes 3.4 to 3.6 billion.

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

## [1.0.0-beta.5] - 2026-12-25

The third published beta, with the pushes `1.0.0-beta.4` and `1.0.0-beta.5`. **Nothing changes in the language**: every program
means what it meant. It mends a fault of `1.0.0-beta.3` that could lose the end of a text sent over TCP. Large relations take
much less time and memory: more recursions go over to bit matrices, and others are evaluated for each value of an argument by
itself, where one machine passes a billion inferences a second. A run uses every core without being asked, under Windows on a
machine with more than 64 threads too. The numbers are from timed runs on three machines now.

Implements StreamLog Formal Specification v0.13.12, as every beta does.

### Fixed

- **The last lines of a run are shown when it ends**, not when its connections are empty. Since `1.0.0-beta.3` lines that
  come close together are written together, and shown once the run waits. If a run ended at that very moment, its last lines
  stayed back until every connection had taken what was sent to it. Where the other side waited for such a line before it
  read, the rest of its text was given up after five seconds: a small server under `1.0.0-beta.3` lost text in 10 of 150 runs,
  under `1.0.0-beta.2` and now in none.

### Added

- **`streamlog bench --dense … --joins`** times the joins on the GPUs too, not on `cores` alone: what a device derives a
  second, one row after another, where the products of bit matrices would hide it.

### Changed

- **Without `--device` a run evaluates everything on `cores`**, every core of the processor. The relations of the load
  were computed there already; the batches of `@gpu all` went to `cpu`, the reference device on one thread, and the relations
  with sets as arguments to an evaluator without an index for them. No answer changes. The same holds for `streamlog test`, for the
  workspace server and for a host that gives `Config` no engine; `run --batches` names `cores` now. A program with numbers
  outside the 32 bits of a device's columns goes to the CPU without a word, as before; the diagnostic is for a device that was named.

### Timed

Each machine alone with the run, `1.0.0-beta.2` and this version in the same night, medians of five runs. The README has all
the numbers of this version (*Speed*).

| | M4 Max | Threadripper, Linux | Threadripper, Windows |
| --- | ---: | ---: | ---: |
| Naive reverse, one worker, M LIPS | 8.6 → 23.0 | 4.7 → 13.1 | 4.8 → 15.8 |
| Naive reverse, every thread, M LIPS | 76 → 267 | 343 → 767 | 106 → 772 |
| Or-parallel search, every thread, s | 0.220 → 0.054 | 0.200 → 0.022 | 0.214 → 0.047 |
| Sums in a machine word, M numbers/s | 1.4 → 16.4 | 1.0 → 9.8 | 0.8 → 11.9 |
| `queens.kl1`, `size 11`, one worker, s | 6.84 → 0.56 | 7.79 → 0.90 | 11.53 → 0.74 |
| `queens.kl1`, `size 11`, every thread, s | 0.926 → 0.052 | 0.303 → 0.038 | 0.989 → 0.055 |
| `ring.kl1`, a million passes, every thread, s | 2.64 → 0.34 | 3.85 → 0.70 | 10.99 → 0.62 |
| `tree.kl1`, 999,999 tasks, every thread, s | 2.45 → 0.13 | 3.47 → 0.24 | 3.95 → 0.25 |
| `nrev.kl1`, 10 lists of 1,000, s | 0.88 → 0.23 | 1.92 → 0.42 | 1.51 → 0.35 |
| A table of a million facts, s | 5.85 → 0.15 | 9.70 → 0.38 | 9.85 → 0.36 |
| Closure of 5.1 million rows, `cores`, s | 0.363 → 0.005 | 1.444 → 0.008 | 1.198 → 0.007 |
| Its batches, `cores`, s | 0.37 → 0.08 | 0.70 → 0.15 | 1.55 → 0.20 |
| `exposure.kl1`, small, `cores`, s | 0.111 → 0.038 | 0.174 → 0.071 | 0.206 → 0.093 |

### Faster

Numbers that are not in the README's tables come from runs beside other work and are hints.

- **A recursion that keeps an argument is evaluated for each value of it by itself** (`1.0.0-beta.5`). In
  `reach(X, Z) :- reach(X, Y), road(Y, Z)` no row with one `X` depends on a row with another, so each is taken to its end alone:
  a thread marks what it has found, and nothing is sorted or merged. It works with any number of constants, where the bit
  matrices end at 65,536, and below that a sample of 64 values decides between the two. Rows, rounds and inferences are those of
  the joins, and the inferences are made one by one. Timed, the closure of a graph of 100,000 nodes (99 million rows) takes
  0.11 s on an M4 Max, where the joins took 2.1, and on the Threadripper 0.08 s under Linux and 0.11 under Windows, where they
  took 3.2; reachability in the mesh `fe_body` (156 million pairs) 0.15, 0.07 and 0.25 s instead of 0.30, 0.56 and 0.55 by
  matrices; and in the Gnutella network 0.34 and 0.46 s on the Threadripper instead of 0.52 and 0.97: 6.1 and 4.5 billion
  inferences a second.
- **A closure over a relation with more columns goes over to bit matrices too**, such as `reach(X, Z) :- reach(X, Y),
  road(Y, open, _, Z)`: the other atom of the recursive clause may have constants, further columns, and tests on its own
  variables. Before, each of these kept the joins. Its pairs are selected once instead of in every round. The answers,
  the rounds and the inferences are those of the joins. Over 5,000 places and 16,000 roads with a state and a length
  (20 million pairs) the whole program took 0.2 s instead of 1.1 to 1.45 on `cores` of an M4 Max, and 0.25 instead of 1.0
  on `metal`.
- **The same generation goes over to bit matrices as well**: a recursive clause with the predicate between two atoms, as in
  `sg(X, Y) :- up(X, U), sg(U, V), down(V, Y)`, is two products in a row. Over 10,000 constants and 20,000 random pairs (63
  million rows, 255 million inferences) the whole program took 0.8 to 1.0 s instead of 3.8 to 4.0 on `cores` of an M4 Max, and
  5 GiB of memory instead of 13. The clauses may ask that the two ends differ, `X \== Y`, as the same generation mostly
  does: on the Threadripper under Linux the co-authors of high-energy theory on arXiv (9,877 people, 74.6 million pairs) took
  0.09 s instead of 19.
- **A round over a relation with few pairs goes through the matrices once**, row by row, where it went through them eight
  times, one step after the other; and its threads stay from step to step. There the same generation of the mesh `fe_body`
  (44,775 nodes, 408 million pairs, 126 rounds) took 0.7 s instead of 2.5.
- **A large relation is there for the first query much sooner.** Once a closure was computed its rows were copied up to
  seven times on one thread, and a whole second store of them was made for the device that stands in when another one
  fails. Now that store is made when a device does fail, the rows are moved where they can be and copied and checked on
  several threads where they can't, Linux is asked for large pages for all large memory, and a query looks at 32 million rows
  at a time. On the Threadripper under Linux the reachability in the Gnutella network of August 2002 (62,586 hosts, 884 million
  pairs) takes 1.2 s from the start of the program to its answer, timed, where it took 14.5 beside other work before, and 14 GiB of
  memory at most instead of 63. On a GPU of 32 GB
  that query had found no room, and the slow reference device had answered it.
- **An answer that ascends already is not sorted**, on any device: that of `p(k, Y)`, which finds its rows in their order,
  and the first columns of a relation.
- **`xpu` lets several GPUs share a product of bit matrices**, each computing its part of the rows, where that is faster
  than on one of them.
- **A worker keeps the memory of a large search for the next one.** A loop that made such a search in every round took it
  from the system each time, page by page, and under Windows the workers waited for each other there. It is at most 4 MiB
  for each worker. Under Windows the naive reverse on the Threadripper went from 152 to 719 million inferences a second on 128
  workers, timed, and from 11 to 15 on one.
- **Under Windows a machine with more than 64 threads is used whole**: the device `cores` and the default number of
  workers. Such a machine has its threads in groups of 64 at most, and a program saw one group only, although since Windows 11
  it runs on all of them. A process that is bound to some threads of its group takes as many as it is bound to.

### Verified

- On an Apple M4 Max: 701 tests, 385 conformance cases on the runtime and on `cpu`, `rows`, `host`, `cores`, `metal`,
  `opencl`, `ane` and `xpu`, 375 on the reference machine, every device check, the Lean build and loom. On Linux with an
  RTX 4090: 699 tests, the cases and the device checks, `cuda` and `opencl` included, and loom. Under Windows with two
  RTX 5090: 688 tests, the cases and the device checks, `opencl`, `cuda` and `cuda:1` included, and loom. All of this ran on `4059cda`;
  after it only documents and one test changed, which continuous integration checked on the three systems.

## [1.0.0-beta.3] - 2026-12-25

The second published beta, with the pushes `1.0.0-beta.2` and `1.0.0-beta.3`. Nothing changed in the language. **If your
programs use TCP, leave it**: a run that ended could lose the last of what it had sent (above, *Fixed*).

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
