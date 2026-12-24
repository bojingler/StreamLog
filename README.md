# StreamLog

> "Claude and I have decided to make it. The West must decide what to do about it..."
> — after Feigenbaum and McCorduck, *The Fifth Generation* (1983)

StreamLog is a concurrent logic language in the tradition of the Fifth Generation Computer
Systems project: communicating tasks, logic variables, encapsulated search, and bulk queries
that may run on a GPU. It is a modern take on the KL1 line, with a formal specification first
and an implementation that is checked against it.

The language is defined by [`spec/foundation_specification.md`](spec/foundation_specification.md)
(StreamLog Formal Specification v0.13.12), which is normative, and closed since 2026-12-24. For what it
leaves open, how a program is written in a file, the library and the command line's host interface,
[`docs/syntax.md`](docs/syntax.md) is normative. Everything else in this repository implements them,
tests them, or proves things about them. What v0.12 added
(negation, aggregates, a wider bulk fragment with relations as arguments) is checked and
run by both machines, and by the bulk engine on every device. What v0.13 adds (channels
that close, promises carried by messages, groups of tasks that report one outcome) is read,
checked and run by both machines; the bulk engine is not concerned (*Status*).

## A taste

```
data node = a | b | c | d
Ext: report : ch(set(node))

table edge : −node × −node          rows (a,b), (b,c), (c,d)
pred  path : −node × −node
path(x, y) :- edge(x, y) . 0
path(x, y) :- (∃z:node) edge(x, z) . path(z, y) . 0

P₀ = (∃s:set(node)) (∃y:node) (s = @gpu all(y : path(a, y))) . report⟨s⟩ . 0
```

This is Example 2 of the specification (§3.9). Its only trace is `report!{b,c,d} ✓`.
Every symbol has an ASCII spelling (`exists`, `new`, `-node * -node`, `report<s>`, `main =`).

The same program in the KL1-flavoured syntax, which reads into the same core:

```
:- data node = a | b | c | d.
:- ext report : ch(set(node)).

:- table edge(-node, -node) = {(a,b), (b,c), (c,d)}.
:- pred path(-node, -node).
path(X, Y) :- edge(X, Y).
path(X, Y) :- edge(X, Z), path(Z, Y).

main :- S = @gpu all(Y : path(a, Y)), report ! S.
```

Both syntaxes are defined in [`docs/syntax.md`](docs/syntax.md). To learn the language by
writing programs, begin with the [first steps](docs/guides/first-steps.md).

What the language has, each in a line; [`docs/features.md`](docs/features.md) describes them in detail:

- **[Two worlds](docs/features.md#two-worlds).** `pred` is pure and backtracks; `proc` is deterministic
  and has effects; `once`, `if` and `all` are the only doors into a search.
- **[Modes and linear promises](docs/features.md#modes-and-linear-promises).** Inputs `+`, outputs `−`;
  the right to bind a future (`φ!`) is used exactly once.
- **[Tasks, channels, futures](docs/features.md#tasks-channels-futures).** `spawn`, bounded channels, and
  futures that a failing task poisons.
- **[Failure and capabilities](docs/features.md#failure-and-capabilities).** Channel ends that close,
  promises sent in messages, groups of tasks that report how their members ended (v0.13).
- **[Bulk queries](docs/features.md#bulk-queries).** `tabled all` and `@gpu all`: Datalog bottom-up, on
  the cores or a GPU; `@gpu` never changes a result.
- **[Negation, aggregates, relations as values](docs/features.md#negation-aggregates-and-relations-as-values).**
  Stratified `not`, `count`, `sum`, `min`, `max`; knowledge that changes as a set value.
- **[Built-in predicates](docs/features.md#built-in-predicates).** Exact integers, strings, sets, and
  comparison in the canonical order.
- **[Type parameters and the prelude](docs/features.md#type-parameters-and-the-prelude).** `list(α)`,
  `option(α)`, `pair(α, β)`; every instance determined.
- **[Exact rationals](docs/features.md#exact-rationals).** The base type `rat`: `1/2`, and `4/2` is `2`.
- **[Operators and lists](docs/features.md#operators-and-lists).** `x + 1`, `x < y`, `[h | t]`, expanded
  into calls of the built-ins.
- **[Patterns and clause sets](docs/features.md#patterns-and-clause-sets).** Heads that take arguments
  apart, guards, and coverage checked.
- **[Qualified names](docs/features.md#qualified-names).** `geo::area`: a namespace that is spelling only.
- **[Included files and a standard library](docs/features.md#included-files-and-a-standard-library).**
  `listkit`, `mapkit`, `numkit`, `textkit`, and `host` for the clock, timers, files and TCP.
- **[Tables from files, results to files](docs/features.md#tables-from-files-results-to-files).** TSV,
  JSON and JSON Lines, read and written exactly; programs on public data.
- **[Talking to other programs](docs/features.md#talking-to-other-programs).** One event per line, as text
  or JSON; host services granted on the command line.
- **[Queries and explanations](docs/features.md#queries-and-explanations).** `streamlog query`, `explain`
  and `plan`.
- **[Tests in the program file](docs/features.md#tests-in-the-program-file).** Expected traces, rare
  deadlocks found by exploring, and a clock, files and clients of the test's own.
- **[Runs you can check](docs/features.md#runs-you-can-check).** Record and replay on the reference
  machine, counters, batches, and an inspector.
- **[A workspace for an assistant](docs/features.md#a-workspace-for-an-assistant).** `streamlog mcp`, over
  the Model Context Protocol.

## Status

Version `1.0.0-beta.2`, a beta. **The language is closed**: the specification was closed at
v0.13.12 on 2026-12-24, and a program that this version accepts is accepted by every later one and
keeps its meaning. What is promised, and what is not, is written down
([`docs/syntax.md`](docs/syntax.md#what-is-normative-and-what-is-promised)), and a test holds every
version to it with the 588 programs of the [compatibility corpus](corpus/README.md). All of v0.13.12
is implemented, by the checker, the reference machine and the parallel runtime; `explain` covers the pure
rules, and `@gpu all` those of them that are eligible (§3.6), on every device. Theorems 1 to 5 of the
specification are proved in Lean for v0.13, under the standing hypotheses of §4 alone;
[`proofs/README.md`](proofs/README.md) says what each proof assumes.

A beta is not tuned and not meant for production use. `1.0.0` follows when a beta has gone through
its period without an erratum and without a change of meaning ([`ROADMAP.md`](ROADMAP.md)). If you
come from an alpha version, [`CHANGELOG.md`](CHANGELOG.md) lists what a program may have to change.

| Part | State |
| --- | --- |
| Front ends: the formal and the KL1-flavoured syntax, operator and list notation, patterns and clause sets, included files, the standard library | work; each syntax prints the other and reads back |
| Checker: types, modes, linearity, determined instances, GPU eligibility | works; N1–N70 of §2.6 and the notation cases O1–O43 pass, with negated calls, aggregates, stratification and the flat fragment of v0.12, and the channel ends, capabilities in messages, `on` and groups of v0.13 |
| **PSI**, the reference machine: the rules of §3 executed literally | works; every normative case passes, those of v0.12 (B28–B34, G22–G33) and of v0.13 (B35–B46, under every interleaving: channels that close, failure marks, promises in messages, groups and `caught(e)`, and both steps of a send on a channel abandoned but not plainly so, R39) included, with the typing of the state checked after every transition |
| **PIM**, the parallel runtime, with or-parallel `all`, `once` and `if` | works for v0.13.12: it runs the negated calls and aggregates of v0.12, `tabled all` over the predicates that only v0.12 makes eligible, and `@gpu all` over all of them. It runs all of v0.13: channel ends that close and are abandoned, capabilities in messages, `on`, groups (B35–B46 pass). Every normative case of v0.12.1 passes on 1 to 16 workers, those of v0.12 included (B28–B34, G22–G33); every run of the generated programs, with negated calls, aggregates, channel ends, promises in messages and groups among them, is an execution of the reference machine, and the wake protocol is model-checked. Futures and channels that nothing reaches any more are reclaimed at safe points, so a run that makes them for ever stays in bounded memory; over 72 hours and 473 million rounds of the soak its memory rose from 47 to 68 MiB in the first three hours and stayed flat in the 69 after |
| **Delta**, the bulk engine, and its devices | works for v0.11, and evaluates the negated calls of v0.12 as anti-joins of its primitives, and its aggregates and integer built-ins with the primitives `reduce` and `arith` over columns that hold numbers; the predicates that make rationals, strings or sets are computed on the CPU at load and read as tables; the instance of a predicate with relation arguments is computed when a request first names it, on the device the run names (`--device`, since `0.3.37`; its closure by the dense plan where it fits) or else on the CPU, and kept with a dictionary of its own; `cpu`, `cores`, `metal`, `opencl`, `cuda` (one device per NVIDIA GPU) and `xpu` are conforming on real hardware: an Apple M4 Max, an RTX 4090 under Linux, two RTX 5090 under Windows. A recursion over a dense binary relation runs its rounds as products of bit matrices, on the Apple Neural Engine too (`ane`, through Core ML) |
| Command line, queries, the workspace server `streamlog mcp`, the page in the browser | work; since 0.4 with JSON at the boundary, eager inputs, the library module `host` (the clock, cancellable timers, random numbers, arguments, environment variables, files and, since `0.4.4`, TCP, each granted on the command line), counters, the view of the batches, record and replay (of every program, those that use the host included, and of a run that was stopped), runs that SIGTERM or Ctrl-C stops and that still report, and an inspector in the workspace server |
| The fourteen programs of 0.2 (`examples/`) | show their traces on both machines |
| The seven programs of 0.3 (`examples/knowledge/`, `public-data/`) | show their traces on both machines; three of them also run on public data |
| The programs of 0.4: a pipeline, a workflow with a deadline, a publish and subscribe hub, a logic circuit, an authorization service whose memberships change, the agent of the *Outlook* with a stand-in model, a key-value server and a program analysis for an editor, both on TCP, the hub round after round for a run of days, and a network exposure service that keeps a GPU or the Neural Engine at work | show their traces on both machines; the workflow and the two servers run with the host, the key-value server with workers killed at random moments and no answered `put` lost, the analysis against an editor that changes a project at random; the recorded runs of the hub, the workflow and the agent replay on the reference machine; the rounds of the hub ran for 72 hours, the exposure service for 69 hours on a GPU and 33 on the Neural Engine |
| Lean 4 proofs (`proofs/`) | every fact, lemma and theorem of §4 in the scope of the proof track, Theorem 1 among them, and of the bulk layer Lemma 7 (`ext(p)` is the least model), Theorem 5 (the search is sound and complete for that model, yields the leaves to the left of the leftmost infinite branch when it does not end, is consumed step by step by the query forms, and depends neither on the scheduling nor on the world) and Theorem 4 (`@gpu` changes no transition; a terminating `all` collects what `tabled all` computes and has the same traces; a divergent one never halts and has only traces of `tabled all`); for specification v0.12 negated calls and aggregates in the goals, the search and the typing, the perfect model, Theorem 5(a)(b) for it, up to divergent nodes, with the outcomes of the sub-searches built level by level from their traversals, its world independence (5(f)), Lemma 7(b): the extensions of `@gpu all` agree with it, and Theorem 4(b) for it: a terminating `all` and `tabled all` or `@gpu all` have the same traces; of the process layer Theorem 2 (a task that is running or searching has a step), Theorem 3 (a future is bound at most once, by its one owner, and a task that waits on it for ever in a fair execution always has a live owner of it) and Corollary 1.1 (a procedure that returns normally has made its outputs values of their types, in every execution); for specification v0.13 the typing of ends, capabilities in messages and groups, with every static lemma, their dynamics, Lemma 11 (closed and abandoned channels stay so), Theorem 1 (a step keeps the state well typed, with tasks, messages and groups as the owners of futures), Theorem 2 (a task that runs or searches has a step, a doomed one R-KILL) and Theorem 3 (an unresolved future has exactly one owner, a task, a queued message or a group with a member, a waiter in a fair execution never waits on an orphan), Theorem 4 (a divergent `all` never answers, and ends only with its group) and Corollary 1.1. Theorems 1 to 3 of v0.13 need only the standing hypotheses of §4, and Lemma 7(a), that an extension is finite, is proved; the others hold under hypotheses that [`proofs/README.md`](proofs/README.md) states; no `sorry` and no axiom of its own |
| Platforms | macOS on Apple silicon, Linux and Windows 11 on x86-64: the whole verification passes on each, with every GPU device the machine has; the GPU devices ran last with `1.0.0-beta.1`, on all three systems (2026-12-24), and CI runs the rest at every push |

No case disagrees with a verdict that the specification derives by hand. Nine errata have
been found ([`spec/ERRATA.md`](spec/ERRATA.md)), and all are corrected in the
specification: E1, a gap the proofs found in v0.10, in v0.10.1; E2 to E4, found in v0.12
while writing its checker (a premise that (p-agg) left out, the verdict of N18, which §3.6
contradicted, and variables of the cases spelled like constants), in v0.12.1; E5, found in
v0.13 when the reference machine first ran its controls (the fixture of §5.3 declared a
procedure `cons`, a name of the prelude), in v0.13.1; E6, found in v0.13 by the parallel
runtime's books (§3 and §5 disagreed on a send that finds room on an abandoned channel), in
v0.13.2; E7, a gap in the wording of Lemma 11 that its proof found, in v0.13.3; and E8 and
E9, found by the proof of Theorem 4 for v0.13 (a well-typed state was not asked to be settled, and
a divergent `all` in a group was said never to end), in v0.13.8. PSI is built
to be obviously right, PIM and Delta to be right under every
schedule and on every device; none is tuned.
What comes next, release by release, is in [`ROADMAP.md`](ROADMAP.md); what changed, and
when, in [`CHANGELOG.md`](CHANGELOG.md).

## Speed

`streamlog bench` and the classics of `examples/`, release builds, on machines given to
StreamLog alone for the run; each number is the median of five runs, three at the largest
size. They measure an untuned implementation and are not claims. Only the latest numbers
of each machine are here; those of earlier builds, and how each change moved them, are in
the changelog at the tags and in the commits.

**The optimizations are still to come.** The engines were made correct and complete first. They
are made fast within the beta period, after timed runs on each machine (the owner's decision
of 2026-12-24; ROADMAP, *The beta period*, *Engines that scale*). That covers merging new rows instead of sorting a relation again,
`xpu`'s cost model, `cores` on large machines, the hand-over of parts beyond 32 workers,
and fair work stealing. It also covers the measurements that need them: where a GPU
pays, and the gigalips. The numbers below are where that work will start, and the tree
of tasks is one of its benchmarks. One piece came earlier, as a first take in 0.4:
dense relations as bit matrices. Since `0.3.25` a recursion over a binary relation that is dense
enough runs its rounds as products of bit matrices
(`streamlog plan` says `dense, n = …`), since `1.0.0-beta.3` from the round on where that is less
work than joins. Timed on the M4 Max (2026-12-18,
`streamlog bench --dense`): on `cores` its rounds are 22 to 31 times faster than the joins
at 1,024 and 2,048 constants, and from 2,048 (random) or 4,096 (ring) constants on the joins
no longer fit under the engine's row limit while the dense plan finishes in seconds; the
GPU is the fastest device from 4,096 constants on, `cores` below; on the Linux machine (RTX
4090, CUDA) the GPU is level with `cores` up to 512 constants and faster from 1,024 on (3 to
4 times at 4,096 and 8,192). Details in the CHANGELOG (0.3.27, 0.3.28).

| Machine | Processor | GPU | System | Build, date |
| --- | --- | --- | --- | --- |
| M4 Max | Apple M4 Max, 12 performance and 4 efficiency cores | its own, through Metal and OpenCL | macOS (Darwin 27.2) | 0.2.2, 2026-12-13 |
| Linux | AMD Threadripper PRO 9985WX, 64 cores, 128 threads | NVIDIA GeForce RTX 4090 | Ubuntu 26.04 | 0.2.2, 2026-12-13; the classics 0.1.30, the same day (their code has not changed since) |
| Windows | the same processor; a program sees 64 of its threads (one processor group) | two NVIDIA GeForce RTX 5090 | Windows 11 | 0.2.1, 2026-12-13 (0.2.2 changed no code) |

**Top-down**: the pure engine on the benchmark the numbers of the 1980s were given in, the
naive reverse of a list of thirty elements (496 calls). An inference is a call of a pure
predicate; each task does the same work, alone on a worker.

| Machine | 1 worker | Every thread |
| --- | ---: | ---: |
| M4 Max | 9.23 M LIPS | 102.24 M on 16 |
| Linux | 4.39 M | 347.24 M on 128 |
| Windows | 5.34 M | 119.64 M on 64 |

One core of the M4 Max does about twice the work of one of the Threadripper; on that
processor one worker is 1.2 times as fast under Windows as under Linux. For scale: the PSI
machine of 1984 is usually quoted at about 30 K LIPS.

**Or-parallel**: one task and one `all` over a search tree of 1,024 leaves, each leaf thirty
naive reversals (15,271,934 calls); the workers without a task of their own search parts of
the tree. In seconds:

| Machine | 1 worker | Every thread |
| --- | ---: | ---: |
| M4 Max | 1.681 | 0.191 on 16 |
| Linux | 2.823 | 0.192 on 128 |
| Windows | 2.660 | 0.234 on 64 |

A `once` with its answer at the last leaf costs about the same. A single query gains less
from the workers than a program of many tasks: its steps are cheap and handing a part over
is not, so the 128 threads of the Threadripper search it no faster than the 16 of the M4
Max.

**Arithmetic**: one task sums a thousand consecutive integers from a start, 300 times, by a
pure predicate; each number costs a call, two comparisons and two additions, and in the
second column of each machine also the square of the number. An integer is kept in a
machine word while it fits in 64 bits, and otherwise as a sign and as many words as it
needs. In numbers per second, and relative to the machine word:

| Start | Words | M4 Max | squares | Linux | squares | Windows | squares |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 1.63 M (1.00) | 1.31 M (1.00) | 1.19 M (1.00) | 0.94 M (1.00) | 0.88 M (1.00) | 0.71 M (1.00) |
| 10^30 | 2 | 1.38 M (0.85) | 1.08 M (0.82) | 0.89 M (0.75) | 0.70 M (0.74) | 0.73 M (0.82) | 0.57 M (0.81) |
| 10^100 | 6 | 1.34 M (0.82) | 1.02 M (0.78) | 0.88 M (0.74) | 0.67 M (0.71) | 0.72 M (0.82) | 0.55 M (0.78) |
| 10^1000 | 52 | 1.19 M (0.73) | 0.41 M (0.32) | 0.78 M (0.66) | 0.32 M (0.34) | 0.67 M (0.76) | 0.33 M (0.47) |

Leaving the machine word costs a sixth to a quarter; beyond it addition grows slowly with
the length of the numbers, multiplication with its square. Under Windows arithmetic is
slower than under Linux on the same processor, though the naive reverse is faster. On a
device an integer is a code like every other constant, so its size costs nothing there.

**Bottom-up**: `ext(path)`, the transitive closure of a random graph, by semi-naive
iteration on a device. In seconds; every device computed the same relation with the same
counts (2,069,167, 13,206,455 and 52,929,102 inferences, the head rows that the rules
derive).

| Rows of `ext(path)` | Machine | `cpu` | `cores` | `metal` | `opencl` | `cuda` | `cuda:1` | `xpu` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 826,330 (1,000 nodes, 2,500 edges) | M4 Max | 0.553 | 0.068 | 1.001 | 1.329 | | | 0.068 |
| | Linux | 0.912 | 0.207 | | 0.301 | 0.136 | | 0.197 |
| | Windows | 0.966 | 0.226 | | 0.334 | 0.234 | 0.233 | 0.226 |
| 5,100,800 (2,500 nodes, 6,500 edges) | M4 Max | 3.579 | 0.336 | 2.285 | 4.065 | | | 0.345 |
| | Linux | 5.140 | 1.501 | | 1.055 | 0.765 | | 1.470 |
| | Windows | 6.700 | 1.172 | | 0.920 | 0.691 | 0.693 | 1.202 |
| 20,403,599 (5,000 nodes, 13,000 edges) | M4 Max | 15.762 | 1.388 | 8.391 | | | | 1.424 |
| | Linux | 25.837 | 6.451 | | | 4.076 | | 6.417 |
| | Windows | 32.013 | 3.968 | | | 3.418 | 3.554 | 4.533 |

- The 16 cores of the M4 Max are the fastest device of the three machines at every size:
  20.4 M rows in 1.39 s, against 3.42 s on the RTX 5090 and 4.08 s on the RTX 4090. The
  64 cores of the Threadripper take 3.97 s under Windows and 6.45 s under Linux, where
  `cores` runs no faster on 128 threads than on 16 ([ROADMAP](ROADMAP.md), *The beta
  period*, *Engines that scale*).
- On the Threadripper CUDA is the fastest device from five million rows on: the RTX 5090
  took 0.69 s against 1.17 s on `cores`, the RTX 4090 0.77 s against 1.50 s. The RTX 5090 is
  only 10 to 19 % faster than the RTX 4090: the GPU's own work is not most of the time,
  turning the rows back into terms and the host's part of each round are. At 826,330 rows
  CUDA is the fastest device under Linux (0.136 s) and no faster than `cores` under Windows.
- On the M4 Max the GPU loses to the cores at every size, Metal by 6 to 15 times.
- A second GPU does not help a single closure: one relation is one component of the rules,
  evaluated on one device at a time. `xpu` rated its members on a small relation then and
  sent its work to `cores` even where CUDA would be faster: 1.20 s at five million rows
  under Windows against 0.69 s on CUDA alone. It now knows what work costs by its size, and
  a closure moves between its rounds to the device that pays (CHANGELOG, *Unreleased*; to be
  timed).
- `cpu` is the reference device, sequential and plain: "faster than `cpu`" is a low bar.

**Batches**: 64 batches of 256 requests `path(k, y)` against `ext(path)`, four at a time. In
seconds:

| Rows of `ext(path)` | Machine | `cpu` | `cores` | `metal` | `opencl` | `cuda` | `cuda:1` | `xpu` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 826,330 | M4 Max | 0.161 | 0.138 | 1.794 | 2.340 | | | 0.139 |
| | Linux | 0.271 | 0.314 | | 0.500 | 0.341 | | 0.295 |
| | Windows | 0.304 | 0.329 | | 0.643 | 0.441 | 0.446 | 0.331 |
| 5,100,800 | M4 Max | 0.390 | 0.330 | 2.486 | 3.658 | | | 0.334 |
| | Linux | 0.676 | 0.687 | | 0.873 | 0.731 | | 0.668 |
| | Windows | 1.285 | 1.469 | | 1.564 | 1.306 | 1.241 | 1.493 |
| 20,403,599 | M4 Max | 0.811 | 0.650 | 3.583 | | | | 0.634 |
| | Linux | 1.237 | 1.258 | | | 1.271 | | 1.331 |
| | Windows | 8.209 | 8.323 | | | 7.473 | 7.352 | 8.306 |

Batches gain little from any device: the requests are small next to the relation. Under
Windows they take twice as long as under Linux at five million rows and six times as long
at twenty million, on the same processor with the same code; why is not known yet.

**The classics** (`examples/`): `streamlog run <file> --workers n` with the input given, the
wall time of the whole command from its start to its exit, reading and checking the program
included. In seconds, by the number of workers:

| Program and input | Machine | 1 | 2 | 4 | 8 | 16 | 32 | 64 | 128 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `queens.kl1`, `size 11` (2,680 solutions) | M4 Max | 6.277 | 3.206 | 1.657 | 1.027 | 0.927 | | | |
| | Linux | 7.157 | 3.700 | 1.979 | 0.946 | 0.646 | 0.482 | 0.359 | 0.289 |
| | Windows | 11.072 | 5.922 | 3.017 | 1.550 | 0.995 | 0.615 | 0.611 | 0.963 |
| `queens.kl1`, `size 12` (14,200 solutions) | M4 Max | 37.980 | 19.432 | 10.052 | 6.439 | 5.455 | | | |
| | Linux | 40.744 | 20.373 | 10.459 | 5.389 | 3.536 | 2.687 | 2.068 | 1.566 |
| | Windows | 67.057 | 35.894 | 17.899 | 9.317 | 5.993 | 3.508 | 2.600 | 5.467 |
| `ring.kl1`, `size 10000`, `rounds 100` (a million passes) | M4 Max | 0.655 | 1.113 | 1.983 | 2.537 | 2.565 | | | |
| | Linux | 1.094 | 1.457 | 1.653 | 1.749 | 2.183 | 3.498 | 3.685 | 3.633 |
| | Windows | 1.195 | 1.705 | 2.198 | 2.929 | 3.770 | 4.893 | 7.128 | 10.676 |
| `tree.kl1`, `leaves 500000` (999,999 tasks) | M4 Max | 1.493 | 1.142 | 0.889 | 1.658 | 2.265 | | | |
| | Linux | 2.998 | 2.102 | 1.517 | 1.368 | 2.169 | 2.750 | 2.996 | 3.172 |
| | Windows | 3.382 | 1.963 | 1.166 | 0.921 | 2.511 | 2.919 | 3.118 | 3.178 |

The naive reverse of `nrev.kl1` is one task, so one worker: 20,000 lists of thirty
elements, one per line, took 2.831 s on the M4 Max (3.5 M LIPS, counting the 496 calls of
each reversal), 4.703 s under Linux and 4.735 s under Windows (2.1 M LIPS); ten lists of a
thousand elements 1.051, 2.087 and 2.047 s (4.8 M and 2.4 M LIPS, 501,501 calls each).

- **The queens** are one `all` over the whole search, which the workers without a task
  share: the board of twelve ran 11.5 times as fast on sixteen workers as on one and 26
  times on 128 under Linux, 7 times on the sixteen cores of the M4 Max. The CPU time grows
  from 40.7 s on one worker to 188.7 s on 128 under Linux: what the hand-over of parts
  costs. One worker of the M4 Max, twice as fast as one of the Threadripper in the naive
  reverse, is only 7 % faster than it under Linux for the queens; under Windows a worker
  takes 1.6 times as long as under Linux, while the naive reverse runs as fast. The queens
  build lists and sets at every step, and the memory allocator is the first suspect. Beyond
  64 workers Windows runs more workers than the threads it gives the program, and the time
  grows.
- **The ring** has one token, so one task can run at a time. A pass is cheapest on one
  worker, 1.5 M passes a second on the M4 Max and 0.9 M on the Threadripper; with more
  workers each pass wakes another thread, which costs most under Windows (10.7 s on 128).
- **The tree** gains up to four or eight workers, 1.7 times as fast as one on the M4 Max,
  2.2 times under Linux and 3.7 times under Windows, and loses beyond: on 128 workers under
  Linux its CPU time was 355 s against 3.0 s on one. Each task is short, and every spawn,
  wait and resolved future went through one shared run queue. Each worker has had its own since
  and works a tree off branch by branch (CHANGELOG, *Unreleased*); the new times will follow with the
  next timed runs. A million tasks took about 1 GB at their peak, and take about 40 MB now.
- **The naive reverse** of `nrev.kl1` runs at about half the rate of `streamlog bench`: its
  clauses take their lists apart with patterns, whose output equations are repeated at the
  end of each body (`docs/syntax.md`), and each list comes in and goes out through the
  channels. A search gives back the frames it can no longer reach: the reversal of 4,000
  elements (8 M calls) holds 18 MiB, and held 1.7 GB in `0.2.2` (untimed runs).

## Building and testing

Requires Rust 1.85 or later. Nothing else: the GPU APIs are reached without an SDK, and a
machine without a device says so.

**Platforms.** StreamLog is verified on macOS on Apple silicon (an M4 Max), on Linux on
x86-64 (Ubuntu 26.04) and on Windows 11 on x86-64: on each, the whole verification passes,
the Lean proofs included, with every GPU device the machine has: Metal and OpenCL on the
Mac, OpenCL and CUDA on Linux and on Windows (since 0.2.1; CUDA there needs the toolkit for
its run-time compiler). Other systems, Linux on arm64 among them, are untested.

**Continuous integration.** Every push to `next` and every pull request runs on
GitHub's runners for Linux, macOS and Windows (`.github/workflows/ci.yml`): the format
check, the lints, every test, the conformance cases on both machines and on the devices
without a GPU (`cpu`, `rows`, `host`, `cores`), and the device checks of `host` and
`cores`; on Linux also the Lean proofs, with the scan for `sorry`, the loom model check
below, and the browser page built for WebAssembly and tested under Node. The runners have no GPU, so the GPU devices are verified on machines that have one.
Since `0.1.5` the five jobs are required: a push to `main` lands only when all of them have
passed on its commit. A change therefore goes to the branch `next` first, and `main` moves
to the same commit, as a fast-forward, once they are green there; since `0.1.16` that move
does not run them again, since the checks belong to the commit.

```
cargo build --release             # target/release/streamlog
cargo test                        # everything
cargo test -p streamlog-check     # the type-checking cases N1–N56 and the fixtures
cargo test -p streamlog-psi       # examples, B, G and S cases, validator, theorems as properties
cargo test -p streamlog-pim       # the same cases on the parallel runtime; batching; generated programs against PSI
cargo test -p streamlog-delta     # the batcher, the device contract, ext(p) on a device, injected device faults
cargo test -p streamlog-devices   # the GPU devices of this machine; generated programs on each
cargo test -p streamlog           # the command line and its exit statuses; the programs of the Claude Code skills
```

The property tests generate 150 programs each by default. `STREAMLOG_PROPERTY_RUNS=2000`
sets another number; 2000 takes about two minutes. `STREAMLOG_PROPERTY_FIRST` sets the first
seed, so that parts of a long run can go at the same time. The parallel runtime schedules by
itself, so its suites repeat every case with 1 to 16 workers and with turns of varied
length; `STREAMLOG_PIM_REPEATS` sets the number of random configurations per worker count
(default 4). `STREAMLOG_DEVICE_RUNS` sets the number of generated programs per device
(default 40).

`cargo test -p streamlog-pim --test fuzz` edits the conformance programs and generated programs
over random data types, four edits per property run (600 by default): each edit must be refused
with a diagnostic or accepted, and an accepted one runs on both machines. `--test deep` builds,
sends and prints terms of a million levels, and runs programs as deep as the parsers allow.

The device tests run on every device the machine has and name the ones it has not. On
Apple silicon a missing Metal device is a failure, not a skip, except on GitHub's runners,
whose Macs are virtual machines.

**Release binaries.** `.github/workflows/release.yml` builds the `streamlog` command line
for Linux on x86-64 and on ARM, macOS on Apple silicon and Windows on x86-64, runs it on an
example, and packs it with `LICENSE`, `README.md` and `THIRD-PARTY-NOTICES.txt` and a
SHA-256 checksum, and packs the browser page with its WebAssembly module (*In the
browser*). It runs when a tag `v*` is pushed, and by hand from the Actions page; the
packages are the artifacts of the run. It publishes nothing: a GitHub release, with the
packages attached, is made by whoever publishes it. The
[releases on GitHub](https://github.com/bojingler/StreamLog/releases) from `v0.2.0` on have
their five packages and checksums attached.

The wake protocol of the runtime is model-checked with [loom](https://github.com/tokio-rs/loom),
the only external crate, and one that is fetched and built only for this check:

```
RUSTFLAGS="--cfg loom" cargo test -p streamlog-pim --lib model
```

Four crates contain `unsafe` code: `streamlog-web`, whose WebAssembly exports read and
write the buffers the page hands them (only `src/wasm.rs`, which is built for WebAssembly
alone), `streamlog-devices`, for the calls into Metal, OpenCL
and CUDA and for the pool of threads of `cores`, which lends the data of a step to threads
that outlive it, `streamlog-memory`, whose allocator counts the bytes in use for
`--max-memory` and passes every call on to the system allocator (the allocator interface
of Rust is an unsafe trait), and `streamlog-signal`, which hands the system a handler that
notes SIGTERM and Ctrl-C, and on Windows ends calls that are blocked on a closed connection. Every other crate forbids it.

## Running a program

```
cargo run -p streamlog -- check conformance/examples/ex3.kl1
cargo run -p streamlog -- run conformance/examples/ex1.sl          # prints out!pair(42,done)
cargo run -p streamlog -- ref run conformance/examples/ex1.sl      # the same on the reference machine
cargo run -p streamlog -- fmt conformance/examples/ex2.sl --kl1    # the program in the other syntax
cargo run -p streamlog -- fmt conformance/notation/O4.sl --expand   # what its operators expand to
cargo run -p streamlog -- run conformance/examples/ex2.sl --device metal   # the bulk query on the GPU
cargo run -p streamlog -- conform --machine pim                    # every case of the specification, and O1–O43
cargo run -p streamlog -- test examples --no-validate              # the classics, held to their traces on both machines
cargo run -p streamlog -- test lib/tests                           # the standard library, held to its tests
cargo run -p streamlog -- ref explore conformance/examples/ex1.sl  # every interleaving: traces, deadlocks, endless runs
cargo run -p streamlog -- query examples/queens.kl1 'place(8, 8, [], Qs)' --answers 2   # the first two placements
cargo run -p streamlog -- mcp --root examples           # the workspace server, on standard input and output
```

`run` executes a program on the parallel runtime and `ref run` on the reference machine.
Both print each event on a channel of the environment, read inputs from standard input
when the program waits for one, and end with the exit status of §5: 0 completed, 1
completed with an error, 2 deadlocked, 3 deadlocked after an error, 4 stopped while waiting
for input, 5 stopped at a resource limit (live tasks for `run`, steps for `ref run`).
A deadlock is reported with every remaining task, what it waits for and who owns it:

```
streamlog: deadlock: 1 task remains, and none can move
  task 0: waitf(φ#0) at a `wait` in the initial process
    `φ#0` is unresolved; this task itself owns `φ#0!`
  cycle: task 0 → task 0
```

`conform` runs the normative cases of the specification from `conformance/` on a machine
(`--machine pim` or `--machine psi`), with this implementation's contract cases C1–C13 and
notation cases O1–O43, and prints one line per case. Its exit status is 0 if every case
passed.

`test` holds program files to the `% events:` lines written in them, on both machines and
under several schedules, and `ref explore` runs a small program under every schedule on
the reference machine and prints the traces of all its runs, for each deadlock what led to it, and a fair run that never ends if there is one (§3.7), with its states taken up
to renaming (`docs/syntax.md`, *Tests* and *Every interleaving*). `query` asks a program pure queries, from the command line or at a prompt,
and prints their answers (*Queries*). [`examples/`](examples/README.md) holds the classic programs, each with its
trace.

### In the browser

[`web/`](web/) is a page that checks a program, runs it on the reference machine and
explores its interleavings with nothing installed: the front end, the checker and the
reference machine built for WebAssembly (`crates/streamlog-web`). It shows the text and the
exit status that `check`, `ref run` and `ref explore` would, reads input lines as `run`
does, and comes with a few examples. It runs in a worker, so a long run does not freeze
the page, and *Stop* ends it. The parallel runtime and the devices are not in it, since
they need threads and a GPU; a program may include the standard library but no other
file. A browser's stack is smaller than the command line's, so a program nested more
than about a thousand levels deep is refused there (status 70) and not on the command
line.

```
rustup target add wasm32-unknown-unknown
sh web/build.sh                              # web/streamlog.wasm, about 2 MB
python3 -m http.server --directory web 8000  # then open http://localhost:8000
```

The page needs a server, even a local one: a browser starts no worker from a file.
`node web/test.js` (or `jsc test.js` in `web/` on macOS) tests the module, and
`sh web/selftest.sh` tests the page in a headless Chrome. CI builds and tests it on Linux,
and the release workflow packs it. **It is online** at <https://bojingler.github.io/StreamLog/>,
so the first hour needs no installation at all: `.github/workflows/pages.yml` publishes the
web package of a release, checked against its `.sha256`, on GitHub Pages. It is the page of the
latest release.

### Devices

`run` collects the queries of `@gpu all` into batches and evaluates them on a device:
`cpu` unless `--device` names another. `ext(p)` is computed when the program is loaded, on
`cores` (every core of the machine) unless `--device` names another device. `--batch` and
`--flush` set when a batch is sent. None of the three can change what a program does.

```
cargo run -p streamlog -- devices                 # the devices, and which of them this machine has
cargo run -p streamlog -- device check metal      # every primitive, batch and ext(p) against the reference
cargo run -p streamlog -- conform --device metal  # every case of the specification, bulk queries on the device
```

A device is conforming on a machine when the last two pass there. A device that the
machine does not have ends a command with status 69 before anything runs; a device that
fails during a run is made up for on the CPU, with a diagnostic, and the result is the
same.

| Device | What it is |
| --- | --- |
| `cpu` | The reference device, sequential, and the oracle for the others |
| `cores` | The same primitives on every core of the machine, with algorithms suited to a CPU |
| `metal` | The kernels on an Apple GPU |
| `opencl` | The kernels through the system's OpenCL, where there is one |
| `cuda` | The kernels on an NVIDIA GPU, through its driver and its run-time compiler (NVRTC); `cuda:1`, `cuda:2`, … on further GPUs |
| `ane` | On a Mac with Apple silicon: the products of the dense plan on the Neural Engine, through Core ML; everything else as on `cores` |
| `xpu` | Every conforming device at once: each batch, whole, on the member that would finish it first, and a large `ext(p)` on a GPU for the rounds where that pays; what work costs on each member is measured once there is enough of it for a GPU. Not the default: the best single device can still be somewhat faster |
| `host` | The GPU kernels in Rust on the calling thread: a test vehicle |
| `rows` | No device: the definition of an answer, as a reference |

The proofs need Lean 4 (the version is pinned in `proofs/lean-toolchain`):

```
cd proofs && lake build
```

## Guides and editors

New to logic programming? [First steps](docs/guides/first-steps.md) leads from a first program
to a small server on TCP, in four parts, and to the programs of `examples/`.

[`docs/guides/`](docs/guides/README.md) also takes programmers from a language they know to
StreamLog: [Prolog](docs/guides/from-prolog.md), [KL1 and GHC](docs/guides/from-kl1.md),
[actors](docs/guides/from-actors.md) and [Datalog](docs/guides/from-datalog.md). Each
gives the idioms of that language with their StreamLog form, or the reason why there is
none, and every program in them passes the test suite on both machines.

[`editors/vscode/`](editors/vscode/README.md) colours `.sl` and `.kl1` files in Visual
Studio Code, linked into its extensions directory; its TextMate grammars also serve other
editors.

## Claude Code

The repository carries [Claude Code](https://code.claude.com) skills for people who write
StreamLog programs, in `.claude/skills/`:

| Skill | What it teaches |
| --- | --- |
| `streamlog-programming` | The language in both syntaxes, with its operators, tested idioms, and why the checker rejects a program |
| `streamlog-run-and-test` | The command line, exit statuses and diagnostics, debugging, and tests with `% events:` through `streamlog test` |
| `streamlog-bulk-queries` | `all`, `tabled all` and `@gpu all`, GPU eligibility, devices and batching |
| `streamlog-embedding` | Running programs from a Rust host, or from any program over pipes |

The plugin also declares the workspace server, `streamlog mcp` (*docs/syntax.md*, *The
workspace server*), with the project as its directory: its tools appear in Claude Code as
`mcp__plugin_streamlog_streamlog__check` and so on, and `/mcp` lists it. It needs
`streamlog` on the `PATH` (`cargo install --path crates/streamlog`); without it, `/mcp`
shows the server as failed and the skills go on working through the command line. Its writes
(`define`, `remove`) bypass Claude Code's own edit permissions and change tracking, so keep
the project under version control. Watch what it does with `tail -f
.streamlog/transcript.log`.

Each release evaluates them: assistants that have only the skills and the binary write the
programs the release names. For 0.2.0 they wrote all fourteen classics, each with the right
answer and without a rejection for types, modes or linearity, and what they had to guess
went into the skills ([`docs/evaluations/0.2.md`](docs/evaluations/0.2.md)). For 0.3.0 they
wrote all seven programs of knowledge at scale, from files, each right at its first attempt
and without a diagnostic; the grammar of aggregates and what one gives for an empty group,
which they had to guess, are in the skills now
([`docs/evaluations/0.3.md`](docs/evaluations/0.3.md)). For 0.4.0 they wrote nine programs of
streams, failures, time and JSON, all right; one of them showed that a run lost input lines
while a timer was pending, which is fixed
([`docs/evaluations/0.4.md`](docs/evaluations/0.4.md)). For Beta they repaired a program of an alpha
version, found and cured a deadlock, and wrote a search tree, a query on a GPU and a server on TCP, all right; the
skills now also say what a passing test does not show
([`docs/evaluations/1.0-beta.md`](docs/evaluations/1.0-beta.md)).

Claude Code finds them by itself in a clone of this repository. To use them in a project of
your own, add the repository as a plugin marketplace and install the plugin `streamlog`:

```
claude plugin marketplace add bojingler/StreamLog   # from GitHub; or ./StreamLog, a local clone
claude plugin install streamlog@streamlog
```

The skills are held to the implementation. Every program in them passes the checker and
shows its stated trace on both machines (`cargo test -p streamlog --test skills`), and the
host program of the embedding skill is built and linted with the workspace. They change in
the same commit as what they describe.

## Layout

| Path | Contents |
| --- | --- |
| `spec/` | The specification. Normative; not edited by implementation work |
| `crates/streamlog-core` | Syntax trees, types, values, the canonical order `≺`, mgu, substitution |
| `crates/streamlog-memory` | The memory limit: an allocator that counts the bytes in use |
| `crates/streamlog-signal` | Two calls of the system: SIGTERM and Ctrl-C noted, so that a run ends by itself, and the end of a read or write that is blocked on a closed connection (Windows) |
| `crates/streamlog-syntax` | Parsers and printers of both syntaxes, operator and list notation included; the translation of patterns and clause sets, with the proof that a clause set covers every value; the loader of included files |
| `crates/streamlog-check` | Well-formedness and the static semantics of §2; the elaboration of operator notation into the program that runs |
| `crates/streamlog-psi` | The reference machine, its validator, exhaustive exploration, test mode |
| `crates/streamlog-harness` | The controlled and the uncontrolled harness of §5, independent of the machine |
| `crates/streamlog-gen` | Generators of well-typed programs |
| `crates/streamlog-pim` | The parallel runtime: compiled programs, tasks, scheduler, wake protocol, test mode |
| `crates/streamlog-delta` | The bulk engine: batcher, device contract, the `cpu` and `cores` devices, kernels, `ext(p)` on a device, device conformance tests |
| `crates/streamlog-devices` | The GPU devices (Metal, OpenCL, CUDA), `xpu`, and the pool of threads of `cores` |
| `crates/streamlog` | The command line |
| `crates/streamlog-web` | The checker and the reference machine for the browser, as `check`, `ref run` and `ref explore` give them |
| `conformance/` | Every normative example and case of the specification as a file, with this implementation's contract and notation cases; see its README |
| `corpus/` | The compatibility corpus: accepted programs with the traces they may show, to which every version from Beta on is held; see its README |
| `examples/` | The classic programs that release 0.2 names, and in `knowledge/` the programs of 0.3 with their data, each with its trace; see its README |
| `public-data/` | Three programs of 0.3 on public data sets at pinned releases, and the script that fetches those whose licences keep them out of the repository |
| `lib/` | The standard library, `listkit`, `mapkit`, `numkit`, `textkit` and `host`, built into the binary; `lib/tests` holds it to its answers |
| `proofs/` | The Lean 4 development; its README maps §4 of the specification to the proofs |
| `docs/` | What the language and its tools have, in detail (`features.md`); what the specification leaves open: concrete syntax, operator notation and host I/O (`syntax.md`), and the device contract (`device-abi.md`); `docs/guides/`, the first steps and the guides for programmers who come from Prolog, KL1, actors and Datalog; `docs/evaluations/`, the evaluation of the skills at each release |
| `web/` | The browser page, its worker and the glue to the WebAssembly module; `build.sh` builds the module, `test.js` and `selftest.sh` test it |
| `editors/` | Syntax highlighting: TextMate grammars of both syntaxes, as an extension that Visual Studio Code loads from the directory |
| `.claude/skills/` | Claude Code skills for developers of StreamLog applications; `.claude/.claude-plugin/` makes them the plugin `streamlog` |
| `.claude-plugin/` | The plugin marketplace of this repository |
| `.github/workflows/` | Continuous integration on Linux, macOS and Windows, and the build of release binaries |
| `SECURITY.md` | How to report a security problem, and what counts as one |
| `THIRD-PARTY-NOTICES.txt` | The software of others that StreamLog uses, and what of it is in a build |

## Lineage

The names are borrowed with respect. ICOT's project ran in three stages, and so does this one.
**PSI** was the Personal Sequential Inference machine of the initial stage; here it is the
sequential reference machine. **PIM** was the Parallel Inference Machine; here it is the
parallel runtime. **Delta** was ICOT's relational database machine; here it is the engine
that evaluates bulk queries on a device. Speed is reported in LIPS, logical inferences
per second, as it was then.

## License

MIT. See [`LICENSE`](LICENSE).
