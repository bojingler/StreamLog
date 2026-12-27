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

Version `1.0.0-beta.13`, a beta. **The language is closed**: the specification was closed at
v0.13.12 on 2026-12-24, and a program that this version accepts is accepted by every later one and
keeps its meaning. What is promised, and what is not, is written down
([`docs/syntax.md`](docs/syntax.md#what-is-normative-and-what-is-promised)), and a test holds every
version to it with the 588 programs of the [compatibility corpus](corpus/README.md). All of v0.13.12
is implemented, by the checker, the reference machine and the parallel runtime; `explain` covers the pure
rules, and `@gpu all` those of them that are eligible (§3.6), on every device. Theorems 1 to 5 of the
specification are proved in Lean for v0.13, under the standing hypotheses of §4 alone;
[`proofs/README.md`](proofs/README.md) says what each proof assumes.

A beta is not meant for production use. `1.0.0` follows when a beta has gone through
its period without an erratum and without a change of meaning ([`ROADMAP.md`](ROADMAP.md)). If you
come from an alpha version, [`CHANGELOG.md`](CHANGELOG.md) lists what a program may have to change.

**Something wrong, missing or unclear?** Please say so: [*Reporting and asking*](#reporting-and-asking).

| Part | State |
| --- | --- |
| Front ends: the formal and the KL1-flavoured syntax, operator and list notation, patterns and clause sets, included files, the standard library | work; each syntax prints the other and reads back |
| Checker: types, modes, linearity, determined instances, GPU eligibility | works; N1–N70 of §2.6 and the notation cases O1–O43 pass, with negated calls, aggregates, stratification and the flat fragment of v0.12, and the channel ends, capabilities in messages, `on` and groups of v0.13 |
| **PSI**, the reference machine: the rules of §3 executed literally | works; every normative case passes, those of v0.12 (B28–B34, G22–G33) and of v0.13 (B35–B46, under every interleaving: channels that close, failure marks, promises in messages, groups and `caught(e)`, and both steps of a send on a channel abandoned but not plainly so, R39) included, with the typing of the state checked after every transition |
| **PIM**, the parallel runtime, with or-parallel `all`, `once` and `if` | works for v0.13.12: it runs the negated calls and aggregates of v0.12, `tabled all` over the predicates that only v0.12 makes eligible, and `@gpu all` over all of them. It runs all of v0.13: channel ends that close and are abandoned, capabilities in messages, `on`, groups (B35–B46 pass). Every normative case of v0.12.1 passes on 1 to 16 workers, those of v0.12 included (B28–B34, G22–G33); every run of the generated programs, with negated calls, aggregates, channel ends, promises in messages and groups among them, is an execution of the reference machine, and the wake protocol is model-checked. Futures and channels that nothing reaches any more are reclaimed at safe points, so a run that makes them for ever stays in bounded memory; over 72 hours and 473 million rounds of the soak its memory rose from 47 to 68 MiB in the first three hours and stayed flat in the 69 after |
| **Delta**, the bulk engine, and its devices | works for v0.11, and evaluates the negated calls of v0.12 as anti-joins of its primitives, and its aggregates and integer built-ins with the primitives `reduce` and `arith` over columns that hold numbers; the predicates that make rationals, strings or sets are computed on the CPU at load and read as tables; the instance of a predicate with relation arguments is computed when a request first names it, or since `1.0.0-beta.13` only its rows with the constants asked for, on the device the run names (`--device`, since `0.3.37`; its closure by the dense plan where it fits) or else on the CPU, and kept with a dictionary of its own; `cpu`, `cores`, `metal`, `opencl`, `cuda` (one device per NVIDIA GPU) and `xpu` are conforming on real hardware: an Apple M4 Max, an RTX 4090 under Linux, two RTX 5090 under Windows. A recursion over a dense binary relation runs its rounds as products of bit matrices, on the Apple Neural Engine too (`ane`, through Core ML) |
| Command line, queries, the workspace server `streamlog mcp`, the page in the browser | work; since 0.4 with JSON at the boundary, eager inputs, the library module `host` (the clock, cancellable timers, random numbers, arguments, environment variables, files and, since `0.4.4`, TCP, each granted on the command line), counters, the view of the batches, record and replay (of every program, those that use the host included, and of a run that was stopped), runs that SIGTERM or Ctrl-C stops and that still report, and an inspector in the workspace server |
| The fourteen programs of 0.2 (`examples/`) | show their traces on both machines |
| The seven programs of 0.3 (`examples/knowledge/`, `public-data/`) | show their traces on both machines; three of them also run on public data |
| The programs of 0.4: a pipeline, a workflow with a deadline, a publish and subscribe hub, a logic circuit, an authorization service whose memberships change, the agent of the *Outlook* with a stand-in model, a key-value server and a program analysis for an editor, both on TCP, the hub round after round for a run of days, and a network exposure service that keeps a GPU or the Neural Engine at work | show their traces on both machines; the workflow and the two servers run with the host, the key-value server with workers killed at random moments and no answered `put` lost, the analysis against an editor that changes a project at random; the recorded runs of the hub, the workflow and the agent replay on the reference machine; the rounds of the hub ran for 72 hours, the exposure service for 69 hours on a GPU and 33 on the Neural Engine |
| Lean 4 proofs (`proofs/`) | every fact, lemma and theorem of §4 in the scope of the proof track, Theorem 1 among them, and of the bulk layer Lemma 7 (`ext(p)` is the least model), Theorem 5 (the search is sound and complete for that model, yields the leaves to the left of the leftmost infinite branch when it does not end, is consumed step by step by the query forms, and depends neither on the scheduling nor on the world) and Theorem 4 (`@gpu` changes no transition; a terminating `all` collects what `tabled all` computes and has the same traces; a divergent one never halts and has only traces of `tabled all`); for specification v0.12 negated calls and aggregates in the goals, the search and the typing, the perfect model, Theorem 5(a)(b) for it, up to divergent nodes, with the outcomes of the sub-searches built level by level from their traversals, its world independence (5(f)), Lemma 7(b): the extensions of `@gpu all` agree with it, and Theorem 4(b) for it: a terminating `all` and `tabled all` or `@gpu all` have the same traces; of the process layer Theorem 2 (a task that is running or searching has a step), Theorem 3 (a future is bound at most once, by its one owner, and a task that waits on it for ever in a fair execution always has a live owner of it) and Corollary 1.1 (a procedure that returns normally has made its outputs values of their types, in every execution); for specification v0.13 the typing of ends, capabilities in messages and groups, with every static lemma, their dynamics, Lemma 11 (closed and abandoned channels stay so), Theorem 1 (a step keeps the state well typed, with tasks, messages and groups as the owners of futures), Theorem 2 (a task that runs or searches has a step, a doomed one R-KILL) and Theorem 3 (an unresolved future has exactly one owner, a task, a queued message or a group with a member, a waiter in a fair execution never waits on an orphan), Theorem 4 (a divergent `all` never answers, and ends only with its group) and Corollary 1.1. Theorems 1 to 3 of v0.13 need only the standing hypotheses of §4, and Lemma 7(a), that an extension is finite, is proved; the others hold under hypotheses that [`proofs/README.md`](proofs/README.md) states; no `sorry` and no axiom of its own |
| Platforms | macOS on Apple silicon, Linux and Windows 11 on x86-64: the whole verification passes on each, with every GPU device the machine has; the GPU devices ran last with `1.0.0-beta.10`, on all three systems (2026-12-26), and CI runs the rest at every push |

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
schedule and on every device.
What comes next, release by release, is in [`ROADMAP.md`](ROADMAP.md); what changed, and
when, in [`CHANGELOG.md`](CHANGELOG.md).

## Speed

`streamlog bench`, the classics of `examples/` and six public graphs, release builds, on machines given to
StreamLog alone for the run. Each number is the median of five runs, of three for the graphs and the largest
sizes. Only the latest numbers of each machine are here; what each change gained is in
[`CHANGELOG.md`](CHANGELOG.md). Bulk queries were timed with `1.0.0-beta.5` (`4059cda`), and what searches top-down with
`1.0.0-beta.7` (`b57e2b5`), which changed nothing in the bulk engine: all on 2026-12-25.

| Machine | Processor | GPU | System |
| --- | --- | --- | --- |
| M4 Max | Apple M4 Max, 12 performance and 4 efficiency cores | its own, through Metal and OpenCL | macOS (Darwin 27.3) |
| Linux | AMD Threadripper PRO 9985WX, 64 cores, 128 threads | NVIDIA GeForce RTX 4090 | Ubuntu 26.04 |
| Windows | the same processor | two NVIDIA GeForce RTX 5090 | Windows 11 |

**Public graphs.** Two questions that papers on Datalog engines ask: which node reaches which, and which two nodes are of
the same generation. Each cell gives the seconds of the evaluation and, after the stroke, of the whole program from its
start to its answer, reading the file included, on `cores`; a GPU took about as long for the evaluation and longer for the
whole. Since `1.0.0-beta.10` uneven graphs take less time on many threads than the table says. Under Linux, timed again on
2026-12-26, `loc-Brightkite` took 0.41 / 0.58, and the evaluation of `fe_sphere` 0.23.

| Question and graph | Rows | M4 Max | Linux | Windows | GPUlog, H100 | Soufflé, 32 cores |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Reachability, `p2p-Gnutella31` | 884,179,859 | 0.53 / 1.74 | 0.34 / 1.18 | 0.46 / 1.43 | 5.58 | 96.82 |
| Reachability, `fe_body` | 156,120,489 | 0.15 / 0.40 | 0.07 / 0.29 | 0.25 / 0.53 | 3.76 | 23.40 |
| Same generation, `fe_body` | 408,399,724 | 0.82 / 1.40 | 0.68 / 1.12 | 0.58 / 1.14 | 5.05 | 74.26 |
| Same generation, `fe_sphere` | 205,797,714 | 0.31 / 0.68 | 0.29 / 0.54 | 0.23 / 0.53 | 2.36 | 48.12 |
| Same generation, `loc-Brightkite` | 92,386,346 | 1.15 / 1.35 | 0.93 / 1.11 | 0.91 / 1.21 | 3.42 | 48.18 |
| Same generation, `CA-HepTh` | 74,609,340 | 0.04 / 0.19 | 0.09 / 0.21 | 0.07 / 0.23 | 2.79 | 20.12 |
| Same generation, `ego-Facebook` | 15,015,116 | 0.11 / 0.14 | 0.12 / 0.17 | 0.14 / 0.21 | 1.23 | 17.01 |

The two columns on the right are not ours: they are what the paper on
[GPUlog](https://arxiv.org/abs/2311.02206) reports for itself on an NVIDIA H100 and for Soufflé on a server with an AMD EPYC
7543P. The numbers of rows agree with the paper's. **It is no race on equal terms**: the machines differ, we did not run the
other engines, and we found no word in the paper on whether its times include loading the graph. Above all the method
differs. Those engines join tables, sort and merge them; here the same generation is computed as products of bit matrices, and
reachability so or for each start by itself (both below). These graphs were chosen because their constants, at most 65,536, fit
the matrices.

**Closures as bit matrices.** A recursion over a binary relation of 64 to 65,536 constants goes over from joins to
products of bit matrices as soon as that is less work (`streamlog plan` says `dense, n = …`, and after which round). For the
closure of a ring of 4,096 constants, 16.8 million rows, the joins took 12.8 s on the cores of the M4 Max and 11.1 and
10.9 s on those of the Threadripper, the products 0.05 to 0.07 s. A product counts the inferences of the joins it
replaces and does not make them one by one: such a rate is no LIPS to compare with, and `streamlog bench` says so.

**Closures for each value.** A recursion whose clauses all pass the same argument on, as
`path(X, Z) :- edge(X, Y), path(Y, Z)` does with `Z`, is evaluated since `1.0.0-beta.5` for each value of this argument by
itself, on all threads, without sorting or merging anything: always with more than 65,536 constants, and below where a
sample says that it takes less time than the matrices. Here every inference is made by itself, as in the joins.

**Bottom-up**: `ext(path)`, the transitive closure of a random graph, in seconds. The first three sizes go over to bit
matrices; the last, a graph of 100,000 nodes and 105,000 edges, has too many constants for that and is evaluated for each
value, on the host whatever the device (105,207,411 inferences: the head rows that the rules derive).

| Rows of `ext(path)` | Machine | `cpu` | `cores` | `metal` | `opencl` | `cuda` | `cuda:1` | `ane` | `xpu` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 826,330 | M4 Max | 0.001 | 0.001 | 0.008 | 0.009 | | | 0.001 | 0.002 |
| | Linux | 0.003 | 0.003 | | 0.005 | 0.004 | | | 0.004 |
| | Windows | 0.003 | 0.003 | | 0.005 | 0.005 | 0.005 | | 0.004 |
| 5,100,800 | M4 Max | 0.006 | 0.005 | 0.013 | 0.015 | | | 0.005 | 0.006 |
| | Linux | 0.008 | 0.008 | | 0.011 | 0.011 | | | 0.010 |
| | Windows | 0.008 | 0.007 | | 0.010 | 0.010 | 0.010 | | 0.010 |
| 20,403,599 | M4 Max | 0.014 | 0.009 | 0.020 | | | | | 0.014 |
| | Linux | 0.015 | 0.021 | | | 0.018 | | | 0.022 |
| | Windows | 0.015 | 0.015 | | | 0.019 | 0.019 | | 0.021 |
| 99,420,876 | M4 Max | | 0.114 | 0.125 | | | | | 0.111 |
| | Linux | | 0.080 | | | 0.080 | | | 0.074 |
| | Windows | | 0.112 | | | 0.114 | 0.113 | | 0.109 |

**Batches**: 64 batches of 256 requests `path(k, y)` against `ext(path)`, four at a time, in seconds.

| Rows of `ext(path)` | Machine | `cpu` | `cores` | `metal` | `opencl` | `cuda` | `cuda:1` | `ane` | `xpu` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 826,330 | M4 Max | 0.065 | 0.037 | 0.080 | 0.105 | | | 0.037 | 0.038 |
| | Linux | 0.077 | 0.069 | | 0.079 | 0.060 | | | 0.063 |
| | Windows | 0.072 | 0.081 | | 0.088 | 0.074 | 0.067 | | 0.068 |
| 5,100,800 | M4 Max | 0.167 | 0.083 | 0.110 | 0.149 | | | 0.083 | 0.083 |
| | Linux | 0.186 | 0.146 | | 0.137 | 0.126 | | | 0.130 |
| | Windows | 0.183 | 0.202 | | 0.163 | 0.147 | 0.131 | | 0.135 |
| 20,403,599 | M4 Max | 0.321 | 0.149 | 0.163 | | | | | 0.148 |
| | Linux | 0.375 | 0.285 | | | 0.246 | | | 0.259 |
| | Windows | 0.360 | 0.335 | | | 0.230 | 0.229 | | 0.229 |
| 99,420,876 | M4 Max | | 0.049 | 0.087 | | | | | 0.051 |
| | Linux | | 0.083 | | | 0.081 | | | 0.086 |
| | Windows | | 0.096 | | | 0.097 | 0.092 | | 0.104 |

**Where a GPU pays.** Seldom, on these machines. At these closures no GPU was ahead of the processor beside it by more than
three thousandths of a second. One was ahead in three cases: at one public graph, `ego-Facebook`, by 4 to 30 %; at the batches
against 5 and 20 million rows, by 14 to 35 % on the NVIDIA cards; and at joins over a dense relation, where the RTX 5090 was 1.3 to 2.4 times as fast as the cores, but there
the products of bit matrices are 20 to 170 times as fast as the joins of either. So the default, `cores`, is a good choice
everywhere, and `xpu`, which places each step by what it cost so far, stays close to it.

**Top-down**: the pure engine on the benchmark the numbers of the 1980s were given in, the naive reverse of a list of
thirty elements (496 calls). An inference is a call of a pure predicate; each task does the same work, alone on a worker.
In millions of inferences a second (M LIPS):

| Machine | 1 worker | Every thread |
| --- | ---: | ---: |
| M4 Max | 92.49 | 1043.08 on 16 |
| Linux | 65.30 | 3385.04 on 128 |
| Windows | 87.32 | 3632.16 on 128 |

A second run made 999, 3,494 and 3,679 M on every thread. For scale: the PSI machine of 1984 is usually quoted at about 30 K LIPS.

**The gigalips.** The plan of 1981 asked for 100 million to a billion logical inferences a second. One machine passes
the billion bottom-up since `1.0.0-beta.5`, and top-down since `1.0.0-beta.7` (above). Bottom-up an inference is a head row that a
rule derives, before those known already are left out, and each is made by itself:

| Closure, for each value; inferences a second | Inferences | M4 Max, 16 threads | Linux, 128 threads | Windows, 128 threads |
| --- | ---: | ---: | ---: | ---: |
| `p2p-Gnutella31` | 2,089,935,579 | (matrices) | 6.1 billion | 4.5 billion |
| `fe_body` | 549,031,288 | 3.5 billion | 7.4 billion | 2.2 billion |
| the sparse graph above | 105,207,411 | 0.9 billion | 1.3 billion | 0.9 billion |
| a ring of 4,096 constants, the plan forced (`streamlog bench --dense 4096`) | 4,296,015,872 | 25 billion | 58 billion | 43 billion |

Top-down, where an inference is a call in a search, as the 1980s counted, one machine comes to 3.6 billion, all threads
together, each with a task of its own; the M4 Max just reaches the billion. Joins of tables come to 533 million on an RTX 5090 (`--joins`). The products of bit matrices pass
the billion many times over, by a count of inferences that nobody made.

**Or-parallel**: one task and one `all` over a search tree of 1,024 leaves, each leaf thirty naive reversals (15,271,934
calls); the workers without a task of their own search parts of the tree. A `once` with its answer at the last leaf costs
about the same. In seconds:

| Machine | 1 worker | Every thread | Least |
| --- | ---: | ---: | ---: |
| M4 Max | 0.165 | 0.013 on 16 | 0.013 on 16 |
| Linux | 0.237 | 0.007 on 128 | 0.006 on 64 |
| Windows | 0.178 | 0.009 on 128 | 0.007 on 64 |

**The classics** (`examples/`): `streamlog run <file> --workers n` with the input given, the wall time of the whole
command from its start to its exit, reading and checking the program included. In seconds, by the number of workers:

| Program and input | Machine | 1 | 2 | 4 | 8 | 16 | 32 | 64 | 128 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `nrev.kl1`, 20,000 lists of 30 | M4 Max | 0.316 | | | | | | | |
| | Linux | 0.442 | | | | | | | |
| | Windows | 0.395 | | | | | | | |
| `nrev.kl1`, 10 lists of 1,000 | M4 Max | 0.059 | | | | | | | |
| | Linux | 0.085 | | | | | | | |
| | Windows | 0.080 | | | | | | | |
| `queens.kl1`, `size 11` (2,680 solutions) | M4 Max | 0.212 | 0.110 | 0.059 | 0.034 | 0.025 | | | |
| | Linux | 0.274 | 0.141 | 0.074 | 0.042 | 0.026 | 0.019 | 0.020 | 0.027 |
| | Windows | 0.227 | 0.121 | 0.067 | 0.041 | 0.031 | 0.027 | 0.031 | 0.040 |
| `queens.kl1`, `size 12` (14,200 solutions) | M4 Max | 1.222 | 0.626 | 0.330 | 0.180 | 0.118 | | | |
| | Linux | 1.599 | 0.818 | 0.429 | 0.233 | 0.138 | 0.093 | 0.078 | 0.090 |
| | Windows | 1.299 | 0.681 | 0.368 | 0.207 | 0.139 | 0.101 | 0.094 | 0.105 |
| `ring.kl1`, `size 10000`, `rounds 100` (a million passes) | M4 Max | 0.269 | 0.269 | 0.273 | 0.282 | 0.285 | | | |
| | Linux | 0.451 | 0.501 | 0.545 | 0.552 | 0.571 | 0.552 | 0.561 | 0.567 |
| | Windows | 0.432 | 0.433 | 0.436 | 0.450 | 0.462 | 0.473 | 0.474 | 0.494 |
| `tree.kl1`, `leaves 500000` (999,999 tasks) | M4 Max | 0.331 | 0.187 | 0.115 | 0.102 | 0.111 | | | |
| | Linux | 0.641 | 0.400 | 0.355 | 0.253 | 0.226 | 0.229 | 0.223 | 0.251 |
| | Windows | 0.531 | 0.297 | 0.207 | 0.158 | 0.184 | 0.200 | 0.218 | 0.241 |

- **The queens** are one `all` over the whole search, which the workers without a task share. The board of twelve ran 10
  times as fast on the sixteen cores of the M4 Max as on one, 20 times on 64 threads under Linux and 14 times on 64
  under Windows; it takes a tenth of a second there, and more workers don't help.
- **The ring** has one token, so one task can run at a time: 3.7 million passes a second on the M4 Max, 1.8 to 2.3 million on the
  Threadripper. More workers don't help: under Linux 128 of them pass the token a quarter more slowly than one.
- **The tree** gains up to eight or sixteen workers: each task is short, and there is little to do beside spawning. A million tasks
  take about 40 MiB.
- **The naive reverse** of `nrev.kl1` is one task, and each list comes in and goes out through the channels: 31 M LIPS for
  the short lists and 85 M for the long ones on the M4 Max, 22 M and 59 M under Linux.

**Whole programs with bulk queries**: `examples/knowledge/exposure.kl1`, which evaluates a new instance of its rules in every
round, over a network of 512 hosts and one of 4,096; and a program that reads a million rows of strings. Seconds from start to
exit:

| Program and input | Machine | `cpu` | `cores` | `metal` | `opencl` | `cuda` | `cuda:1` | `ane` | `xpu` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `exposure.kl1`, 10 rounds, small | M4 Max | 0.171 | 0.037 | 0.318 | | | | | 0.037 |
| | Linux | 0.170 | 0.066 | | | 0.418 | | | 0.067 |
| | Windows | 0.247 | 0.095 | | | 0.368 | 0.363 | | 0.094 |
| `exposure.kl1`, 5 rounds, large | M4 Max | | 0.415 | 0.670 | | | | | 0.414 |
| | Linux | | 0.879 | | | 1.249 | | | 0.884 |
| | Windows | | 0.993 | | | 1.162 | 1.171 | | 1.003 |
| a table of 1,000,000 facts | M4 Max | 0.151 | 0.147 | | | | | | |
| | Linux | 0.397 | 0.391 | | | | | | |
| | Windows | 0.345 | 0.342 | | | | | | |

**Questions about a relation that changes**: a task holds a graph as a set, adds a link in every round and asks about the new graph,
as `examples/knowledge/reachability.kl1` does. Since `1.0.0-beta.13` only what a question asks for is computed, not the closure of
the whole graph. In milliseconds a round, the new link included, on the M4 Max with `cores` (2026-12-27, medians of three or five runs):

| Asked in every round | 10,000 links, 5,000 nodes | 100,000 links, 100,000 nodes |
| --- | ---: | ---: |
| the direct neighbours of a node | 0.84 | 6.0 |
| every node that it reaches | 0.86 | 5.8 |
| every node that reaches it | 0.86 | 5.4 |
| what a node reaches, for 10 nodes one after the other | 4.7 | 41 |
| the same for 30 nodes | 11.4 | |
| the same for 100 nodes | 44.0 | |

What a node reaches takes about as long as its neighbours: most of a round goes into the set, not into the recursion. With many
questions about the same graph the whole closure is the cheaper way in the end, and the engine goes over to it.

**Arithmetic**: one task sums a thousand consecutive integers from a start, 300 times, by a pure predicate; each number
costs a call, two comparisons and two additions, and in the second column of each machine also the square of the number.
An integer of up to 61 bits stands in the cell of its variable; a larger one is kept apart from it, and beyond 64 bits as a
sign and as many words as it needs. In numbers a second, and relative to the small ones:

| Start | M4 Max | squares | Linux | squares | Windows | squares |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 67.42 M (1.00) | 57.33 M (1.00) | 47.84 M (1.00) | 39.58 M (1.00) | 55.33 M (1.00) | 54.63 M (1.00) |
| 10^30 | 4.36 M (0.06) | 3.13 M (0.05) | 2.62 M (0.05) | 1.80 M (0.05) | 2.72 M (0.05) | 2.02 M (0.04) |
| 10^100 | 4.09 M (0.06) | 2.71 M (0.05) | 2.58 M (0.05) | 1.64 M (0.04) | 2.68 M (0.05) | 1.80 M (0.03) |
| 10^1000 | 2.76 M (0.04) | 0.54 M (0.01) | 1.81 M (0.04) | 0.45 M (0.01) | 2.04 M (0.04) | 0.55 M (0.01) |

Beyond the machine word a number is allocated, and computing with small ones takes a few instructions: the factor between
them is 15 to 27. After that addition grows slowly with the length of the numbers, multiplication with its square. On a device an integer is a code like every other
constant, so its size costs nothing there.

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
cargo install streamlog --version 1.0.0-beta.13   # the command line from crates.io, without a clone
cargo build --release             # target/release/streamlog
cargo test                        # everything
cargo test -p streamlog-check     # the type-checking cases N1–N70 and the fixtures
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
(`--machine pim` or `--machine psi`), with this implementation's contract cases C1–C14 and
notation cases O1–O43, and prints one line per case. Its exit status is 0 if every case
passed.

`test` holds program files to the `% events:` lines written in them, on both machines and
under several schedules, and `ref explore` runs a small program under every schedule on
the reference machine and prints the traces of all its runs, for each deadlock what led to it, and a fair run that never ends if there is one (§3.7), with its states taken up
to renaming (`docs/syntax.md`, *Tests* and *Every interleaving*). `query` asks a program pure queries, from the command line or at a prompt,
and prints their answers (*Queries*). [`examples/`](examples/README.md) holds the classic programs, each with its
trace.

### In a program in Rust

The crate `streamlog-host` runs a program inside another one: it hands over what the program sends, takes the inputs, and gives the
answers to queries. Clock, files and network are open to the program only as far as the host grants them.
[`docs/syntax.md`](docs/syntax.md#embedding) has the overview, and [the pages of the crate](https://docs.rs/streamlog-host) every type with an
example. It is on [crates.io](https://crates.io/crates/streamlog-host):

```toml
[dependencies]
streamlog-host = "=1.0.0-beta.13"
```

The `=` keeps an update from changing the interface under a host while this is a beta. The other crates named `streamlog-…` there are the inside
of this one and of the command line, and promise nothing.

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

`run` collects the queries of `@gpu all` into batches and evaluates them on a device, and
`ext(p)` is computed when the program is loaded: both on `cores`, every core of the machine,
unless `--device` names another device. `--batch` and `--flush` set when a batch is sent.
None of the three can change what a program does.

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
| `cores` | The default: the same primitives on every core of the machine, with algorithms suited to a CPU |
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
`streamlog` on the `PATH` (`cargo install streamlog --version 1.0.0-beta.13`); without it, `/mcp`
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

## Reporting and asking

The beta is there to find out what is wrong or missing, and you need no fix and no analysis to help:

- **A crash, a wrong answer, a mistake in a text**, or something awkward in `streamlog-host`: open an
  [issue](https://github.com/bojingler/StreamLog/issues/new/choose).
- **A question or an idea**: write in the [discussions](https://github.com/bojingler/StreamLog/discussions).
- **A problem that somebody could use against somebody else**: report it in private, as [`SECURITY.md`](SECURITY.md) says.

[`CONTRIBUTING.md`](CONTRIBUTING.md) says what makes a report useful, and what to know before you send code.

## Layout

| Path | Contents |
| --- | --- |
| `spec/` | The specification. Normative; not edited by implementation work |
| `crates/streamlog-core` | Syntax trees, types, values, the canonical order `≺`, mgu, substitution |
| `crates/streamlog-memory` | The memory limit: an allocator that counts the bytes in use |
| `crates/streamlog-signal` | Two calls of the system: SIGTERM and Ctrl-C noted, so that a run ends by itself, and the end of a read or write that is blocked on a closed connection (Windows) |
| `crates/streamlog-syntax` | The standard library (`lib/`: `listkit`, `mapkit`, `numkit`, `textkit` and `host`, built into the binary); parsers and printers of both syntaxes, operator and list notation included; the translation of patterns and clause sets, with the proof that a clause set covers every value; the loader of included files |
| `crates/streamlog-check` | Well-formedness and the static semantics of §2; the elaboration of operator notation into the program that runs |
| `crates/streamlog-psi` | The reference machine, its validator, exhaustive exploration, test mode |
| `crates/streamlog-harness` | The controlled and the uncontrolled harness of §5, independent of the machine |
| `crates/streamlog-gen` | Generators of well-typed programs |
| `crates/streamlog-pim` | The parallel runtime: compiled programs, tasks, scheduler, wake protocol, test mode |
| `crates/streamlog-delta` | The bulk engine: batcher, device contract, the `cpu` and `cores` devices, kernels, `ext(p)` on a device, device conformance tests |
| `crates/streamlog-devices` | The GPU devices (Metal, OpenCL, CUDA), `xpu`, and the pool of threads of `cores` |
| `crates/streamlog-host` | **The interface for hosts in Rust**, the one crate that is meant for others: programs, runs, values, queries, and the services of the module `host` |
| `crates/streamlog` | The command line |
| `crates/streamlog-web` | The checker and the reference machine for the browser, as `check`, `ref run` and `ref explore` give them |
| `conformance/` | Every normative example and case of the specification as a file, with this implementation's contract and notation cases; see its README |
| `corpus/` | The compatibility corpus: accepted programs with the traces they may show, to which every version from Beta on is held; see its README |
| `examples/` | The classic programs that release 0.2 names, and in `knowledge/` the programs of 0.3 with their data, each with its trace; see its README |
| `public-data/` | Three programs of 0.3 on public data sets at pinned releases, and the script that fetches those whose licences keep them out of the repository |
| `lib/tests/` | The tests that hold the standard library to its answers; its modules lie in `crates/streamlog-syntax/lib/` |
| `proofs/` | The Lean 4 development; its README maps §4 of the specification to the proofs |
| `docs/` | What the language and its tools have, in detail (`features.md`); what the specification leaves open: concrete syntax, operator notation and host I/O (`syntax.md`), and the device contract (`device-abi.md`); `docs/guides/`, the first steps and the guides for programmers who come from Prolog, KL1, actors and Datalog; `docs/evaluations/`, the evaluation of the skills at each release |
| `web/` | The browser page, its worker and the glue to the WebAssembly module; `build.sh` builds the module, `test.js` and `selftest.sh` test it |
| `editors/` | Syntax highlighting: TextMate grammars of both syntaxes, as an extension that Visual Studio Code loads from the directory |
| `.claude/skills/` | Claude Code skills for developers of StreamLog applications; `.claude/.claude-plugin/` makes them the plugin `streamlog` |
| `.claude-plugin/` | The plugin marketplace of this repository |
| `.github/workflows/` | Continuous integration on Linux, macOS and Windows, and the build of release binaries |
| `.github/ISSUE_TEMPLATE/` | The forms for a new issue |
| `CONTRIBUTING.md` | Where to report, ask and propose something, and what a change to the code has to keep |
| `SECURITY.md` | What to report in private and how, and what a StreamLog program can do |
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
