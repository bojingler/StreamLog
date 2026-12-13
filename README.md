# StreamLog

> "Claude and I have decided to make it. The West must decide what to do about it..."
> — after Feigenbaum and McCorduck, *The Fifth Generation* (1983)

StreamLog is a concurrent logic language in the tradition of the Fifth Generation Computer
Systems project: communicating tasks, logic variables, encapsulated search, and bulk queries
that may run on a GPU. It is a modern take on the KL1 line, with a formal specification first
and an implementation that is checked against it.

The language is defined by [`spec/foundation_specification.md`](spec/foundation_specification.md)
(StreamLog Formal Specification v0.11). That document is normative. Everything else in this
repository implements it, tests it, or proves things about it.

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

Both syntaxes are defined in [`docs/syntax.md`](docs/syntax.md).

What the language has:

- **Two worlds.** `pred` is pure and backtracks; `proc` is deterministic and has effects.
  Search is encapsulated: `once`, `if … then … else`, and `all` are the only doors.
- **Modes and linear promises.** Parameters are inputs (`+`) or outputs (`−`). The right to
  bind a future (`φ!`) is a linear capability: used exactly once, moved by calls and `spawn`.
- **Tasks, channels, futures.** `spawn` creates tasks; channels are bounded; a failing task
  poisons the futures it still owns.
- **Bulk queries.** `tabled all` and `@gpu all` compute the least fixpoint of a Datalog
  fragment. `@gpu` is a placement annotation and never changes a result.
- **Built-in predicates.** Exact integer arithmetic (`int::add`, `int::sub`, `int::mul`,
  and `int::div` and `int::mod`, which round toward minus infinity), comparison in the
  canonical order (`ord::lt`, `ord::le`, `ord::eq`, `ord::ne`), and operations on strings
  and sets, besides `member` (§1.8). They are pure predicates: a call that has no answer,
  such as a division by zero, fails its branch of the search. Integers have no size limit,
  sets can be written in a program (`{2, 1, 2}` is the set `{1, 2}`), and the order tests
  may be used inside predicates that `@gpu all` evaluates.
- **Type parameters and the prelude.** `data tree(α) = …`, `pred len : +list(α) × −int`:
  a declaration is checked once and used at its instances, and a parameter written `⋄α`
  stands for types without channels and futures, so that it may be compared and put in a
  set. Every program has `list(α)`, `option(α)` and `pair(α, β)`, and `set::to_list` turns
  a set into a list in canonical order, over which a sum or any other fold is written. The
  instances of each clause must be determined; `(nil : list(int))` says which one is
  meant where nothing else does.
- **Exact rationals.** The base type `rat`, with literals `1/2`, nine built-ins
  (`rat::add`, `rat::make`, `rat::floor`, …) and the integers among its values: `4/2` is
  `2`, written `2` in a trace.
- **Operators and lists.** `x + 1`, `n div 2`, `q / 3`, `x < y`, `a == b` and `[h | t]`, in
  both syntaxes. The notation is syntax: the checker expands it into calls of the
  built-ins, `int::` or `rat::` by the types of the operands, and a condition may be a
  sequence such as `if edge(x, y) . y > 3 then …`, which becomes a call of a generated
  predicate. `streamlog fmt --expand` prints what runs.
- **Patterns and clause sets.** Clause heads take their arguments apart,
  `app([H | T], M, [H | U]) :- app(T, M, U).`, and a procedure may have several clauses
  with patterns and guards, `serve(withdraw(N, C), In, B) :- N =< B | …`, the first that
  applies being taken. The front end proves that the clauses cover every value and that
  each can apply. `_` is the anonymous variable, and `streamlog check` warns about a named
  variable used only once.
- **Qualified names.** A program may give its own names a namespace: `geo::area`,
  `lists::len`. The namespace is spelling only and opens no scope, so `lists::len` and
  `len` are two predicates. The namespaces of the built-ins (`int`, `rat`, `string`, `ord`,
  `set`, `std` and six more) are reserved.
- **Included files and a standard library.** `:- include("shapes.kl1").` or
  `include "shapes.sl"` makes a program of several files, in either syntax, each read once;
  every name is declared in one file, with its clauses. `include listkit` brings in a
  module of the standard library, written in StreamLog and built into the binary:
  `listkit` for lists (`listkit::append`, `listkit::msort`, …), `mapkit` for finite maps
  as sets of pairs, `numkit` for numbers (`numkit::gcd`, `numkit::between`, …).
- **Queries at a prompt.** `streamlog query family.kl1 'ancestor(ann, Y)'` prints the
  answers of a pure query, `Y = bob`, `Y = cid`, …, and without a query a `?-` prompt
  gives them one at a time, `;` for the next. The query is checked like a clause, and its
  answers come in the order of the reference machine.
- **A workspace for an assistant.** `streamlog mcp` serves the programs of a directory over
  the Model Context Protocol: check, show, define and remove definitions (a file is written
  only if the whole program still checks), queries and runs that pause at a budget of steps
  and go on, live runs that wait for the inputs offered to them, the reference machine one
  named transition at a time, every interleaving, tests, and a transcript you can watch.

## Status

Version `0.2.0`, the second alpha release (the first was `0.1.0`), implementing
specification v0.11 (`streamlog --version` says which build you have). Alpha versions are `0.x.y`: `0.x.0` is a
release, which promises that what the tools accept is sound as far as we know and that the
build can be named; `y` counts the pushes between releases. Beta, `1.0.0-beta.1` or
similar, will mean that the language is closed and sound: a program that is accepted keeps
its meaning from then on. What comes next is in [`ROADMAP.md`](ROADMAP.md).

The three stages have passed their
gates on the development machine, an Apple M4 Max, and so has a fourth, which puts every
core and device to work: the multicore device `cores`, the composite device `xpu`, and the
search of a single query spread over idle workers. Every normative case of the
specification passes on the reference machine and on the parallel runtime, with bulk
queries evaluated on the CPU, on its cores, on the GPU through Metal and on the GPU
through OpenCL. No case disagrees with a verdict or a trace the specification derives by
hand.

**Three systems.** The whole verification also passes on Linux on x86-64 (Ubuntu 26.04, an
AMD Threadripper PRO 9985WX with an NVIDIA GeForce RTX 4090), where OpenCL and CUDA run on
the NVIDIA GPU, and on Windows 11 on x86-64, where the GPU devices are not built yet and bulk
queries run on the CPU devices. The Lean proofs build on all three.

| Part | State |
| --- | --- |
| Core terms, canonical order, unification, substitution (`streamlog-core`) | works |
| Formal front-end, Unicode and ASCII; KL1-flavoured front-end (`streamlog-syntax`) | works; each prints the other, and every program of the suites reads back from each syntax as the same program. Both read operator and list notation, and print it back |
| Type, mode and linearity checker; GPU eligibility (`streamlog-check`) | works; N1–N42 of §2.6 pass, with the determined instances of §2.7, the rule on recursive groups of §1.9, and the qualified names that a program declares outside the reserved namespaces (§1.1) |
| Elaboration of operator notation (`streamlog-check`), patterns and clause sets (`streamlog-syntax`) | works; the notation cases O1–O41 (71 files, `conformance/notation/`) pass on both machines and in both syntaxes: the expansions, the runs, the rejections, and `fmt` reading back. The core checker accepts every expansion. Since `0.1.19` generated programs with notation are held, under every interleaving, to their meaning written out by the generator without the elaboration, and run on both machines in the differential and property tests; since `0.1.24` with rational expressions, and also printed in the KL1-flavoured syntax and read back. Clause sets are proved exhaustive and free of unreachable clauses before they are translated |
| Included files and the standard library (`streamlog-syntax`, `lib/`) | works; O38–O40 pass: files in both syntaxes, read once each, the rules on where names and clauses stand, and the library. The modules `listkit`, `mapkit` and `numkit` pass their tests in `lib/tests` on both machines |
| **PSI**, the reference machine: the rules of §3 executed literally (`streamlog-psi`) | works; examples §3.8–§3.10, B1–B27, S1–S5 and S7 pass under every interleaving, S6 under the fair scheduler, with configuration typing (§4.1) checked after every transition |
| Both test harnesses and the backend cases G1–G21 (§5.1, §5.2) | works on both machines, for each of `all`, `tabled all` and `@gpu all`. PSI has no batches; the batch shapes and the batch record of §5.1 are tested on PIM |
| Validator mutation tests (§4.1, §4.5) | works; the two excluded search statuses of §4.1, the state of R16, and broken ownership, statuses and mailboxes are rejected; R8 and R21 hold of the traversal witness |
| Property tests of the theorems of §4 over generated programs | works; no violation in any run |
| **PIM**, the parallel runtime: workers over a fair run queue, the wake protocol and halting detection of §5 (`streamlog-pim`) | works; the examples, B1–B27, S1–S7 (S6a and S6b as written) and G1–G21 pass with 1 to 16 workers and turns of varied length; every run of 3000 generated programs is an execution of the reference machine; the wake protocol is model-checked |
| PIM: or-parallel search: workers without a task of their own search parts of the tree of a running `all`, `once` or `if` | works; `all` gives the same set as the reference on every generated query, with parts taken over, and stays open when its tree is infinite; `once` and `if` take the depth-first first answer, the reference's on every generated query, and stay open while the depth-first search would not reach an answer, whatever parts to its right have found; the hand-over and the decision are model-checked. On sixteen workers of the M4 Max one `all` ran 9.2 times as fast as on one and one `once` 8.2 times; on the Linux machine one `all` gains up to 32 workers (see *Speed*) |
| **Delta**, the bulk engine (`streamlog-delta`): the batcher | works; the requests of `@gpu all` are staged, flushed by size, by timeout or when no task can run, and have an effect only at the commit of their task. G12 and G17 pass in a shared batch and in separate batches, with the batch record checked; G19 is delivered by the timeout |
| Delta: the device contract ([`docs/device-abi.md`](docs/device-abi.md)), the reference device `cpu`, and fourteen kernels in one C source for every GPU API | works |
| Delta: `ext(p)` computed on the device by semi-naive iteration, by components of the dependency graph, independent ones at the same time | works; equal to the definition of the least model on generated rules and on every program of the suites. `streamlog run` computes `ext(p)` this way when it loads a program, on `cores` unless `--device` names another device |
| Devices (`streamlog-devices`) | `cpu`, `cores`, `metal`, `opencl` and `cuda` are **conforming**: each passed the device tests on real hardware, `metal` on the M4 Max, `opencl` on the M4 Max and on an RTX 4090 under Linux, `cuda` on the RTX 4090. `xpu`, the composite of `cores` and the conforming GPUs, is conforming too: every batch on one member, which the batch record names, and at load the independent components of `ext(p)` on different members. Timed: as fast as `cores` on the M4 Max, where the GPUs are much slower; on the Linux machine slower than CUDA alone, which it misjudges (see *Speed*) |
| Fault injection | 20 faults in the runtime: the suites catch all of them once the contract cases C1–C12 are included; five passed the suites of the specification alone. 18 faults in a device: the device check catches all. Three engines that swap or merge the answers of a batch: G12 catches all in its shared run, as the specification says it must |
| Command line (`streamlog check`, `fmt`, `run`, `ref run`, `ref explore`, `query`, `test`, `conform`, `devices`, `device check`, `bench`) with the exit statuses and the deadlock report of §5 | works; a message about a program names its file, line and column and shows the line of the source. `ref explore` reports only fair runs as never ending and takes states up to renaming (since `0.1.16`; before, any cycle of states counted) |
| Queries (`streamlog query`, `streamlog_pim::Answers`) | works; the answers of the pure engine, one at a time, are those of the reference traversal in order and multiplicity, on the queries of the tests |
| Workspace server (`streamlog mcp`) | works since `0.1.17`, complete as decided since `0.1.18`: sixteen tools over MCP 2026-07-28 and the handshake of 2025-11-25 and 2025-06-18; checked writes; budgets of steps with the states of a run; live runs (`start`, `offer`, `events`, `stop`); the reference machine one transition at a time (`ref_start`, `ref_step`, `ref_state`), every state validated; handles, cancellation of every evaluation, the transcript; tested in conversation over pipes |
| Budgets of the parallel runtime (`Config::budget`, `Event::Paused`) | works; a run takes exactly its budget and pauses with every task at a safe point; model-checked with loom: a run paused every two transitions loses no wake-up (at one preemption in every run of the model check; at two, 3,930,083 executions, once) |
| The programs of release 0.2 (`examples/`): the sieve, Hamming, quicksort, the queens, Hanoi, naive reverse, SEND+MORE=MONEY, the zebra puzzle, sudoku, a derivative, a convex hull, a bank account, a ring and a tree of tasks | all fourteen show their traces on both machines (`streamlog test examples`); a tree of a million tasks, the queens of ten and the classic sudoku run on the parallel runtime in the tests; the queens, the ring, the tree and the naive reverse are timed on one to 128 workers of the Linux machine since `0.1.30` (see *Speed*) |
| Lean 4 proofs (`proofs/`) | the static substitution layer is proved: facts F1–F7 and U1–U3, Lemmas 1, 2, 2ₚ, 3, 4(i), 4(ii), 4(iv) and 9. Of the dynamic layer, Lemma 4(iii), Lemma 5 (since `0.1.35` complete, with (e2) at its final instances and (e3) as the soundness of a successful path: the answer of a success leaf is the final instance of the query's arguments, and the query has a ground proof tree from the clause variants the path selected), Lemma 8 (I1) and **Theorem 1** (preservation, for every rule) are proved, under one hypothesis: the program is well-typed, its clause variants included, and its built-ins satisfy (B1)–(B4) of §1.8, which `member` and a fixture table with arithmetic, a test and a set built-in are proved to satisfy. No proof has a case for a particular built-in: S-BUILTIN is one case. That most general unifiers exist and preserve types ((A3) of §4.2, which the specification cites as standard) is proved too. Since `0.1.21` typing is proved invariant under renaming: a variant of a well-typed clause is well-typed, so Theorem 1 also holds under hypotheses on the clauses as written, and renaming a task, its search included, keeps it typed, so Theorem 1 speaks about tasks identified up to renaming as the specification does (with two facts about the program as a parameter: a renaming of a list of variants is a list of variants, and the built-ins' interpretations consist of values). Since `0.1.22` fresh variants are proved to exist for the variants of §1.7, so Lemma 5(b) holds for them without hypotheses. All of R1–R24 are checked examples, and R25 as far as the development defines it: it has no least model, so R25 is checked of the search (the branch fails, no answer, no error). Of the type parameters of v0.10, Lemma 10(a) (instantiation preserves typing) and (b) (closed states) are proved, and (d) for the pure search and the reference traversal, and since `0.1.33` for every rule of §3.3 to §3.6: a program's executions and traces are the same at every instance of its initial process; (c), finitely many instances under the rule on recursive groups, since `0.1.34`, for the dependency graph given as data; R26–R29 are checked examples. The proof found one gap in §4.1, erratum E1 ([`spec/ERRATA.md`](spec/ERRATA.md)), which v0.10.1 corrects; Theorem 1 is proved for the corrected definition, and R30 is a checked example. No `sorry` and no axiom of its own in what the root imports. Lemma 6(a) and the step-for-step part of 6(b) (search determinism up to variant equivalence, with mgus unique up to renaming) are proved since `0.1.25`. Since `0.1.28` the ordered search tree is in the model: every configuration of the traversal is a prefix of it, Lemma 8 (I2) and (I3) with the exhausted case, and the traversal is a function of the query, Lemma 6(c) for the answer sequence, the first answer and exhaustion. Since `0.1.32` Lemma 8 and Lemma 6 are complete: a finite subtree is traversed in finitely many steps with the answers of its success leaves in order, an infinite one is never left, so the traversal of a query is exhausted exactly when its tree is finite; and what an `all` collects, and whether its destination matches, is a function of the query, the template and the destination (with `≺` a strict total order on the collected values). With this every fact, lemma and theorem of §4 in the scope of the proof track is proved; Lemma 7, Corollary 1.1 and Theorems 2–5 belong to the bulk and process layers. See [`proofs/README.md`](proofs/README.md) |

PSI is built to be obviously right, not to be fast. PIM and Delta are built to be right
under every schedule and on every device; their speed has been measured (see *Speed*) and
not tuned. Nothing here is ready for production use.
See [`ROADMAP.md`](ROADMAP.md) for what comes next, release by release, with the
applications each release opens, and [`CHANGELOG.md`](CHANGELOG.md) for what has changed.

## Speed

Measured on 2026-12-10 at 01:48 on an Apple M4 Max (12 performance and 4 efficiency cores),
version 0.1.3: `streamlog bench`, release build, each time the median of five runs, on a
machine that the other sessions on it had made silent; what remained was the system's own
(total CPU 6.5 to 7 % before the start, samples up to 18 %: the window server, the kernel,
daemons). These are measurements of an untuned implementation,
not claims. The numbers of the builds before, and how each change moved them, are in the
CHANGELOG.

**Top-down**: the pure engine of the parallel runtime on the benchmark the numbers of the
1980s were given in, the naive reverse of a list of thirty elements (496 calls). An
inference is a call of a pure predicate. Each task does the same work, alone on a worker.

| Workers | Tasks | Inferences | Seconds | LIPS | Times one worker |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 4,473,601 | 0.492 | 9.09 M | 1.0 |
| 4 | 4 | 17,894,404 | 0.526 | 34.04 M | 3.7 |
| 8 | 8 | 35,788,808 | 0.533 | 67.09 M | 7.4 |
| 12 | 12 | 53,683,212 | 0.633 | 84.80 M | 9.3 |
| 16 | 16 | 71,577,616 | 0.775 | 92.39 M | 10.2 |

A task that takes 0.49 s alone takes 0.63 s among twelve, as many as there are
performance cores, and 0.78 s among sixteen, when the efficiency cores are in use. One
worker is 14 % faster than with the build of 2026-12-08 (7.95 M): unification no longer
allocates, which cost much more under the allocator of Linux than here (below). Before
that, the largest step was the occurs check, which stopped walking terms known to be
ground: it had made the naive reverse cost a cube of the length instead of a square
(3.35 M LIPS on one worker before, 7.86 M after). The tasks loop by `if` queries, which
idle workers could search in parallel; their searches are deterministic by their first
equations, and the engine leaves no choice point behind there, so no part is handed over.
For scale: the PSI machine of 1984 is usually quoted at about 30 K LIPS.

**Or-parallel**: one task and one query over a search tree of 1,024 leaves, each leaf
thirty naive reversals; the workers without a task of their own search parts of the tree.
The query is `all` (15,271,934 inferences), and then `once` with its answer at the last
leaf (15,273,982), so that the whole tree is searched before the first answer is known.
The calls were counted and equal to the number known in advance in every run.

| Workers | `all`: parts | Seconds | LIPS | Times one worker | `once`: parts | Seconds | LIPS | Times one worker |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 0 | 1.682 | 9.08 M | 1.0 | 0 | 1.684 | 9.07 M | 1.0 |
| 4 | 15 | 0.436 | 34.99 M | 3.9 | 17 | 0.435 | 35.11 M | 3.9 |
| 8 | 45 | 0.249 | 61.28 M | 6.7 | 51 | 0.263 | 58.11 M | 6.4 |
| 12 | 75 | 0.203 | 75.15 M | 8.3 | 97 | 0.217 | 70.39 M | 7.8 |
| 16 | 111 | 0.197 | 77.35 M | 8.5 | 98 | 0.213 | 71.78 M | 7.9 |

`once` costs about what `all` costs: keeping its parts in depth-first order and holding
their answers is cheap next to the search. A single query gains less from the workers
than a program of many tasks: its steps are cheap and its hand-over is not, so the gain
flattens past the performance cores (on the Linux machine below it stops at 32 workers).
The changes that made the hand-over cheaper (clause guards that leave no choice point,
fewer locks, larger parts) are in the CHANGELOG with their timings. Since 0.1.11 a search
hands a large part over only after taking as many steps as the part copies, which ended a
cost that grew with the square of a long search's length; this table was measured before
that change. Measured again on 2026-12-13 at 12:51 with 0.1.31, in a slot that the
other sessions had made silent, it took as long as before: one `all` 1.683, 0.433, 0.243,
0.197 and 0.198 s on 1, 4, 8, 12 and 16 workers, one `once` 1.685, 0.436, 0.251, 0.201 and
0.216 s. The same holds on the Linux machine (below).

**Bottom-up**: `ext(path)`, the transitive closure of a random graph, by semi-naive
iteration on a device. An inference is a head row that a rule derives, before the rows
already known are removed. Every device computed the same relation with the same counts.

| Graph | Rows of `ext(path)` | Inferences | `cpu` | `cores` | `metal` | `opencl` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1,000 nodes, 2,500 edges | 826,330 | 2,069,167 | 0.552 s, 3.75 M LIPS | 0.069 s, 29.83 M LIPS | 1.055 s, 1.96 M LIPS | 1.405 s, 1.47 M LIPS |
| 2,500 nodes, 6,500 edges | 5,100,800 | 13,206,455 | 3.632 s, 3.64 M LIPS | 0.344 s, 38.37 M LIPS | 2.388 s, 5.53 M LIPS | 3.977 s, 3.32 M LIPS |

What this says and does not say:

- `cores`, the same primitives cut into parts on 16 threads, is the fastest device here:
  8.0 and 10.6 times as fast as `cpu`, and 15.3 and 6.9 times as fast as Metal. On this
  machine, for this program, the CPU's cores beat its GPU at both sizes. Since 0.1.3 the
  parts run on threads started once, not for every step, which took the five million rows
  from 0.570 s to 0.344 s.
- The GPU pays off against `cpu` only on the larger relation, and modestly: Metal is 1.5
  times as fast as `cpu` at five million rows and half as fast at eight hundred thousand.
  OpenCL is slower than `cpu` at both sizes.
- `cpu` is the reference device: sequential, written to be plain, so "faster than `cpu`"
  is a low bar.
- `xpu`, every conforming device at once, ran as fast as `cores`: the closure of 1,000
  nodes in 0.069 s on both; three independent closures of that size in 0.101 s on both
  (`cpu` 0.604 s, `metal` 3.023 s); and 64 batches of 256 requests `path(k, y)`, four in
  flight, in 0.134 s against 0.135 s (`cpu` 0.162 s, `metal` 1.593 s). It measures its
  members when it starts (Metal 0.007 and OpenCL 0.006 of the speed of `cores`) and so
  gives them nothing here. It is not the default.
- The same batches on the five million rows took 0.342 s on `cores`, 0.426 s on `cpu`,
  2.335 s on Metal and 2.957 s on OpenCL.
- The two parts count different things and cannot be compared with each other.
- One machine, one slot, one program each.

**Arithmetic.** An integer is kept in a machine word while its value fits in 64 bits, and
otherwise on the heap as a sign and as many 64-bit words as it needs, with the schoolbook
algorithms; a program sees no difference but speed. `streamlog bench` sums a thousand
consecutive integers from a start, 300 times, by a pure predicate on one worker; each
number costs a call, two comparisons and two additions, and in the second part a
multiplication of the number by itself, whose square is added. Measured on the M4 Max on
2026-12-13 at 12:51, version 0.1.31, the median of five runs, in numbers per second and
relative to the machine word:

| Start | Words | Adding the numbers | | Adding their squares | |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 1.67 M | 1.00 | 1.31 M | 1.00 |
| 10^30 | 2 | 1.40 M | 0.84 | 1.09 M | 0.83 |
| 10^100 | 6 | 1.35 M | 0.81 | 1.03 M | 0.78 |
| 10^1000 | 52 | 1.20 M | 0.72 | 0.41 M | 0.31 |

- Leaving the machine word costs about a sixth: the values are allocated and shared, and
  each operation runs over their words. Beyond that, addition grows slowly with the length:
  numbers of 52 words are added at 0.86 of the rate of numbers of two.
- Multiplication grows with the square of the length: squares of numbers of 52 words
  (104 words each) are added at a third of the rate of machine words.
- The engine costs more than small arithmetic: each number takes five calls of the
  engine, built-ins included, about 8.3 M calls a second, near the 9.1 M LIPS of the
  top-down part.
- On a device an integer is a code like every other constant, so its size costs nothing
  there.

**On Linux**, the machine x1: an AMD Threadripper PRO 9985WX (64 cores, 128 threads) and
an NVIDIA GeForce RTX 4090 under Ubuntu 26.04, otherwise idle: `streamlog bench`, release
builds, each time the median of five runs. Top-down and one `all` were measured from 23:46
on 2026-12-09 to 00:15 on 2026-12-10, the builds of 0.1.1 and 0.1.2 in turn, twice (0.1.3
changed nothing there), and from 10:17 to 10:20 on 2026-12-13 with 0.1.30, once, on the
machine given to StreamLog alone. Where the two rounds differ, both are given.

| | 0.1.1 | 0.1.2 | 0.1.30 |
| --- | ---: | ---: | ---: |
| Top-down, 1 worker | 2.11 M LIPS | 4.47 M LIPS | 4.45 M LIPS |
| Top-down, 16 workers | 39.03 M, 37.91 M | 78.59 M, 79.13 M | 77.41 M |
| Top-down, 128 workers | 156.79 M, 156.88 M | 348.18 M, 346.46 M | 368.12 M |
| One `all`, 1 worker | 5.836 s, 6.151 s | 2.722 s, 3.084 s | 3.196 s |
| One `all`, 16 workers | 0.635 s, 0.644 s | 0.259 s, 0.275 s | 0.256 s |
| One `all`, 32 workers | 0.509 s, 0.509 s | 0.187 s, 0.188 s | 0.179 s |
| One `all`, 128 workers | 0.234 s, 0.236 s | 0.191 s, 0.193 s | 0.194 s |

Bottom-up was measured from 01:34 to 01:47 on 2026-12-10, the builds of 0.1.2 and 0.1.3 in
turn: twice at 5.1 M rows, once at the other sizes; at 20.4 M rows the median of three
runs, without OpenCL; and at 5.1 M rows once more with 0.1.30 on 2026-12-13.

| Rows of `ext(path)` | Build | `cpu` | `cores` (128 threads) | `opencl` | `cuda` |
| ---: | --- | ---: | ---: | ---: | ---: |
| 826,330 | 0.1.2 | 0.806 s | 0.359 s | 0.342 s | 0.195 s |
| | 0.1.3 | 0.911 s | 0.206 s | 0.302 s | 0.135 s |
| 5,100,800 | 0.1.2 | 5.556 s, 5.755 s | 2.141 s, 2.273 s | 1.488 s, 1.497 s | 1.248 s, 1.256 s |
| | 0.1.3 | 5.161 s, 5.371 s | 1.257 s, 1.380 s | 1.044 s, 1.055 s | 0.758 s, 0.771 s |
| | 0.1.30 | 5.455 s | 1.334 s | 1.043 s | 0.762 s |
| 20,403,599 | 0.1.2 | 25.865 s | 8.926 s | | 5.973 s |
| | 0.1.3 | 25.375 s | 5.739 s | | 4.078 s |

- In 0.1.1 one worker here was 3.7 times as slow as one core of the M4 Max with the build
  of the time (7.95 M), and half of its time went into the system's memory allocator:
  each unification allocated, grew and freed a stack, and binding a variable to part of a
  ground term of the program copied that part. 0.1.2 does neither (CHANGELOG). The
  difference that remains, about 2 (9.06 M on the M4 Max with 0.1.2), is the processor's:
  a worker now executes about 3,300 instructions per inference, 3.3 of them per cycle, and
  misses the first-level cache on 0.4 % of its loads.
- Top-down, with every task alone on a worker, 128 workers do 78 times the work of one.
  One `all` gains up to 32 workers and no further: its steps are cheaper now, its hand-over
  is not.
- 0.1.3 turns the rows of a large result back into terms in parts, on every thread, which
  every device gains from (CUDA took 1.25 s for the five million rows before, 0.76 s
  after), and `cores` runs its steps on threads started once (82,668 thread starts in one
  benchmark run before, 290 after). CUDA is still the fastest device here at every size:
  1.4 to 1.8 times as fast as `cores`, and 6 to 7 times as fast as `cpu`.
- `cores` no longer starts threads, but it is no faster on 128 threads than on 16. Limited
  by `taskset` and measured in turn, twice, it took 1.248 and 1.224 s for the five million
  rows on 16 threads, 1.230 and 1.212 s on 32, 1.193 and 1.206 s on 64, and 1.347 and
  1.359 s on 128; the sixteen cores of the M4 Max take 0.344 s. What holds it back here is
  no longer the threads; [ROADMAP](ROADMAP.md) (0.3) says what is suspected.
- `cpu` is about 0.1 s slower at 826,330 rows with 0.1.3. With `cpu` alone, nine runs of
  each build in turn took 0.76 to 0.91 s with 0.1.2 (median 0.81 s) and 0.83 to 0.93 s
  with 0.1.3 (median 0.92 s); a build of 0.1.3 that turns the rows back into terms on one
  thread took 0.77 to 0.80 s in three runs. So the decoding in parts costs the reference
  device there about what it saves CUDA (0.06 s), and at five million rows it saves every
  device 0.4 to 0.5 s. Why it costs on this system and not on the M4 Max (where `cpu` took
  0.552 s, against 0.584 s with 0.1.2) is not known yet.
- `xpu` measures its members on one small batch and puts CUDA at 0.13 of the speed of
  `cores`, so it gives most batches to `cores`: 1.266 and 1.398 s for the five million
  rows, against 0.758 and 0.771 s on CUDA alone.
- Batches of requests gain little from any device here: 64 batches of 256 requests, four
  at a time, took 0.28 to 0.48 s on 826,330 rows and 0.61 to 0.89 s on five million rows
  with 0.1.3, `cpu` the fastest. On 20.4 M rows `cores` was the fastest (1.21 s, against
  1.34 s on `cpu` and 1.38 s on CUDA), and on 16 threads it was as fast as `cpu` on five
  million rows (0.54 and 0.60 s).

**The classics** (`examples/`), on the same machine, given to StreamLog alone, on
2026-12-13 from 10:05 to 10:17, version 0.1.30: `streamlog run <file> --workers n` with the
input given, the wall time of the whole command from its start to its exit (reading and
checking the program included), the median of five runs. In seconds, by the number of
workers:

| Program and input | 1 | 2 | 4 | 8 | 16 | 32 | 64 | 128 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `queens.kl1`, `size 11` (2,680 solutions) | 7.157 | 3.700 | 1.979 | 0.946 | 0.646 | 0.482 | 0.359 | 0.289 |
| `queens.kl1`, `size 12` (14,200 solutions) | 40.744 | 20.373 | 10.459 | 5.389 | 3.536 | 2.687 | 2.068 | 1.566 |
| `ring.kl1`, `size 10000`, `rounds 100` (a million passes) | 1.094 | 1.457 | 1.653 | 1.749 | 2.183 | 3.498 | 3.685 | 3.633 |
| `tree.kl1`, `leaves 500000` (999,999 tasks) | 2.998 | 2.102 | 1.517 | 1.368 | 2.169 | 2.750 | 2.996 | 3.172 |

The naive reverse of `nrev.kl1` is one task, so one worker: 20,000 lists of thirty
elements, one per line, took 4.703 s (2.1 M LIPS, counting the 496 calls of each
reversal), and ten lists of a thousand elements 2.087 s (2.4 M LIPS, 501,501 calls each).

- **The queens** are one `all` over the whole search, which the workers without a task
  share: the board of twelve ran 11.5 times as fast on sixteen workers as on one, 19.7 times
  on 64 and 26 times on 128. The CPU time grows from 40.7 s on one worker to 55.5 s on
  sixteen and 188.7 s on 128: what the hand-over of parts costs.
- **The ring** has one token, so one task can run at a time. A pass is cheapest on one
  worker, about 0.9 M passes a second; with more, each pass wakes another thread.
- **The tree** gains up to eight workers (2.2 times as fast as one) and loses beyond: on
  128 workers it takes longer than on one, with 355 s of CPU time against 3.0 s. Each task
  is short, and every spawn, wait and resolved future goes through the one shared run
  queue, which is the suspect; it has not been profiled yet ([ROADMAP](ROADMAP.md), 0.4,
  *Engines*). A million tasks took about 1 GB at their peak, about 1 KB each.
- **The naive reverse** of `nrev.kl1` runs at about half the rate of `streamlog bench`
  (4.45 M LIPS on one worker): its clauses take their lists apart with patterns, whose
  output equations are repeated at the end of each body (`docs/syntax.md`), and each list
  comes in and goes out through the channels. Until 0.1.30 the repeated equation walked
  the output built so far, and the program cost a cube of the length instead of a square:
  9.33 s for a thousand elements, 0.258 s now, in single untimed runs (CHANGELOG,
  *Fixed*). A search keeps every frame until it ends: in an untimed run the reversal of
  4,000 elements (8 M calls) held 1.7 GB.

## Building and testing

Requires Rust 1.85 or later. Nothing else: the GPU APIs are reached without an SDK, and a
machine without a device says so.

**Platforms.** StreamLog is verified on macOS on Apple silicon (an M4 Max), on Linux on
x86-64 (Ubuntu 26.04) and on Windows 11 on x86-64: on each, the whole verification passes,
the Lean proofs included, with every GPU device the machine has. On Windows the GPU devices
are not built yet (OpenCL and CUDA are loaded the Unix way). Other systems, Linux on arm64
among them, are untested.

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
cargo test -p streamlog-check     # the type-checking cases N1–N42 and the fixtures
cargo test -p streamlog-psi       # examples, B, G and S cases, validator, theorems as properties
cargo test -p streamlog-pim       # the same cases on the parallel runtime; batching; generated programs against PSI
cargo test -p streamlog-delta     # the batcher, the device contract, ext(p) on a device, injected device faults
cargo test -p streamlog-devices   # the GPU devices of this machine; generated programs on each
cargo test -p streamlog           # the command line and its exit statuses; the programs of the Claude Code skills
```

The property tests generate 150 programs each by default. `STREAMLOG_PROPERTY_RUNS=2000`
sets another number; 2000 takes about two minutes. The parallel runtime schedules by
itself, so its suites repeat every case with 1 to 16 workers and with turns of varied
length; `STREAMLOG_PIM_REPEATS` sets the number of random configurations per worker count
(default 4). `STREAMLOG_DEVICE_RUNS` sets the number of generated programs per device
(default 40).

`cargo test -p streamlog-pim --test fuzz` edits the conformance programs at random, four
edits per property run (600 by default): each edit must be refused with a diagnostic or
accepted, and an accepted one runs on both machines. `--test deep` builds, sends and prints terms of a million levels, and
runs programs as deep as the parsers allow.

The device tests run on every device the machine has and name the ones it has not. On
Apple silicon a missing Metal device is a failure, not a skip, except on GitHub's runners,
whose Macs are virtual machines.

**Release binaries.** `.github/workflows/release.yml` builds the `streamlog` command line
for Linux on x86-64 and on ARM, macOS on Apple silicon and Windows on x86-64, runs it on an
example, and packs it with `LICENSE`, `README.md` and `THIRD-PARTY-NOTICES.txt` and a
SHA-256 checksum, and packs the browser page with its WebAssembly module (*In the
browser*). It runs when a tag `v*` is pushed, and by hand from the Actions page; the
packages are the artifacts of the run. It publishes nothing: a GitHub release, with the
packages attached, is made by whoever publishes it.

The wake protocol of the runtime is model-checked with [loom](https://github.com/tokio-rs/loom),
the only external crate, and one that is fetched and built only for this check:

```
RUSTFLAGS="--cfg loom" cargo test -p streamlog-pim --lib model
```

Three crates contain `unsafe` code: `streamlog-web`, whose WebAssembly exports read and
write the buffers the page hands them (only `src/wasm.rs`, which is built for WebAssembly
alone), `streamlog-devices`, for the calls into Metal, OpenCL
and CUDA and for the pool of threads of `cores`, which lends the data of a step to threads
that outlive it, and `streamlog-memory`, whose allocator counts the bytes in use for
`--max-memory` and passes every call on to the system allocator (the allocator interface
of Rust is an unsafe trait). Every other crate forbids it.

## Running a program

```
cargo run -p streamlog -- check conformance/examples/ex3.kl1
cargo run -p streamlog -- run conformance/examples/ex1.sl          # prints out!pair(42,done)
cargo run -p streamlog -- ref run conformance/examples/ex1.sl      # the same on the reference machine
cargo run -p streamlog -- fmt conformance/examples/ex2.sl --kl1    # the program in the other syntax
cargo run -p streamlog -- fmt conformance/notation/O4.sl --expand   # what its operators expand to
cargo run -p streamlog -- run conformance/examples/ex2.sl --device metal   # the bulk query on the GPU
cargo run -p streamlog -- conform --machine pim                    # every case of the specification, and O1–O41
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
(`--machine pim` or `--machine psi`), with this implementation's contract cases C1–C12 and
notation cases O1–O41, and prints one line per case. Its exit status is 0 if every case
passed.

`test` holds program files to the `% events:` lines written in them, on both machines and
under several schedules, and `ref explore` runs a small program under every schedule on
the reference machine and prints the traces of all its runs, a shortest schedule for each
deadlock, and a fair run that never ends if there is one (§3.7), with its states taken up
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
and the release workflow packs it. Putting it on the web, so that the first hour needs no
installation at all, is a publication and has not been done.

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
| `cuda` | The kernels on an NVIDIA GPU, through its driver and its run-time compiler (NVRTC) |
| `xpu` | Every conforming device at once: each batch, whole, on the member that would finish it first, by speeds measured when it starts (about 1 s). On the development machine that is almost always `cores`, and timed exactly as fast as `cores` (see *Speed*), so not the default |
| `host` | The GPU kernels in Rust on the calling thread: a test vehicle |
| `rows` | No device: the definition of an answer, as a reference |

The proofs need Lean 4 (the version is pinned in `proofs/lean-toolchain`):

```
cd proofs && lake build
```

## Guides and editors

[`docs/guides/`](docs/guides/README.md) takes programmers from a language they know to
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
went into the skills ([`docs/evaluations/0.2.md`](docs/evaluations/0.2.md)).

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
| `examples/` | The classic programs that release 0.2 names, each with its trace; see its README |
| `lib/` | The standard library, `listkit`, `mapkit` and `numkit`, built into the binary; `lib/tests` holds it to its answers |
| `proofs/` | The Lean 4 development; its README maps §4 of the specification to the proofs |
| `docs/` | What the specification leaves open: concrete syntax, operator notation and host I/O (`syntax.md`), and the device contract (`device-abi.md`); `docs/guides/` for programmers who come from Prolog, KL1, actors and Datalog; `docs/evaluations/`, the evaluation of the skills at each release |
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
