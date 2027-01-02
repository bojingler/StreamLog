# The documentation

| You want to | Read |
| --- | --- |
| learn the language by writing programs | [`guides/first-steps.md`](guides/first-steps.md), in four parts |
| come from Prolog, KL1, actors or Datalog | [`guides/`](guides/README.md) |
| check, run, test and query programs | [`guides/running.md`](guides/running.md) |
| know what the language has | [`language/`](language/README.md) |
| understand rules and search, relations, tasks and failure, modes, types | [`search.md`](language/search.md), [`relations.md`](language/relations.md), [`concurrency.md`](language/concurrency.md), [`modes.md`](language/modes.md), [`types.md`](language/types.md) |
| know how it is written | [`language/syntax.md`](language/syntax.md) |
| look up a command, an option, an exit status | [`reference/cli.md`](reference/cli.md) |
| ask a program, and see why an answer holds or how it was computed | [`reference/queries.md`](reference/queries.md) |
| test a program | [`reference/testing.md`](reference/testing.md) |
| read tables from files, write results to files | [`reference/files.md`](reference/files.md) |
| look up a built-in or a predicate of the library | [`reference/standard-library.md`](reference/standard-library.md) |
| connect a program to another one: lines, JSON, clock, files, TCP | [`reference/host-protocol.md`](reference/host-protocol.md) |
| understand a message | [`reference/diagnostics.md`](reference/diagnostics.md) |
| know what stays as it is, version by version | [`reference/compatibility.md`](reference/compatibility.md) |
| write a relation so that it is fast | [`performance/choosing-a-form.md`](performance/choosing-a-form.md) |
| see measurements, with their conditions | [`performance/measurements.md`](performance/measurements.md) |
| run StreamLog inside a program in Rust | [`integrations/rust.md`](integrations/rust.md) |
| write StreamLog with Claude Code | [`integrations/claude-code.md`](integrations/claude-code.md), [`integrations/workspace-server.md`](integrations/workspace-server.md) |
| try rules written for Soufflé | [`integrations/souffle.md`](integrations/souffle.md) |
| use an application made with StreamLog | [`apps/`](../apps/README.md): a gate for AI agents, and who may do what and why, for models of OpenFGA |
| run it in the browser | [`integrations/browser.md`](integrations/browser.md) |
| have programs coloured in an editor | [`integrations/editor.md`](integrations/editor.md) |
| build it, test it, find your way in the source | [`implementation/building.md`](implementation/building.md), [`implementation/layout.md`](implementation/layout.md) |
| change the bulk engine, or add a device | [`implementation/device-contract.md`](implementation/device-contract.md) |
| know what is proved, what is tested, and what is neither | [`verification/`](verification/README.md) |
| understand and judge the whole, as a researcher would | [`white-paper.md`](white-paper.md) |
| know whose ideas it rests on | [`credits.md`](credits.md) |

The definition of the language is the [specification](../spec/foundation_specification.md), v0.13.16. Where a page here and the specification speak of the
same thing, the specification decides.

## What works, part by part

Version `1.0.0-beta.31`, a beta; the last release is `1.0.0-beta.29`. **The language is settled**: the specification was closed at
v0.13.12 on 2026-12-24 and reopened on 2027-01-01 to correct omissions (v0.13.13 to v0.13.16), and a program that this version accepts is accepted by every later one and keeps its meaning (the one exception: a program that was accepted by mistake, against the specification). What is promised, and what is not, is written down
([`docs/reference/compatibility.md`](reference/compatibility.md)), and a test holds every
version to it with the 588 programs of the [compatibility corpus](../corpus/README.md). All of v0.13.16
is implemented, by the checker, the reference machine and the parallel runtime. `tabled all`, `@gpu all` and
`streamlog explain` cover a part of the pure rules: the relational predicates, which §3.6 calls GPU-eligible. For `explain` no GPU
is needed, but a predicate that is searched from the top down, over lists for example, has answers and no explanation. Theorems 1 to 5 of the
specification are proved in Lean for v0.13, under the standing hypotheses of §4 alone;
[`proofs/README.md`](../proofs/README.md) says what each proof assumes.

| Part | State |
| --- | --- |
| Front ends: the formal and the KL1-flavoured syntax, operator and list notation, patterns and clause sets, included files, the standard library | work; each syntax prints the other and reads back, but for formal names that begin with a capital letter or `_`, which the KL1-flavoured one cannot spell |
| Checker: types, modes, linearity, determined instances, GPU eligibility | works; N1–N70 of §2.6 and the notation cases O1–O43 pass, with negated calls, aggregates, stratification and the flat fragment of v0.12, and the channel ends, capabilities in messages, `on` and groups of v0.13 |
| **PSI**, the reference machine: the rules of §3 executed literally | works; every normative case passes, those of v0.12 (B28–B34, G22–G33) and of v0.13 (B35–B47, under every interleaving: channels that close, failure marks, promises in messages, groups and `caught(e)`, and both steps of a send on a channel abandoned but not plainly so, R39) included, with the typing of the state checked after every transition |
| **PIM**, the parallel runtime, with or-parallel `all`, `once` and `if` | works for v0.13.16: it runs the negated calls and aggregates of v0.12, `tabled all` over the predicates that only v0.12 makes eligible, and `@gpu all` over all of them. It runs all of v0.13: channel ends that close and are abandoned, capabilities in messages, `on`, groups (B35–B47 pass). Every normative case of v0.12.1 passes on 1 to 16 workers, those of v0.12 included (B28–B34, G22–G33); every run of the generated programs, with negated calls, aggregates, channel ends, promises in messages and groups among them, is an execution of the reference machine, and the wake protocol is model-checked, on tiny programs and with a bounded number of preemptions. Futures and channels that nothing reaches any more are reclaimed at safe points, so a run that makes them for ever stays in bounded memory; over 72 hours and 473 million rounds of the soak its memory rose from 47 to 68 MiB in the first three hours and stayed flat in the 69 after |
| **Delta**, the bulk engine, and its devices | works for v0.11, and evaluates the negated calls of v0.12 as anti-joins of its primitives, and its aggregates and integer built-ins with the primitives `reduce` and `arith` over columns that hold numbers; the predicates that make rationals, strings or sets are computed on the CPU at load and read as tables; the instance of a predicate with relation arguments is computed when a request first names it, or since `1.0.0-beta.13` only its rows with the constants asked for, on the device the run names (`--device`, since `0.3.37`; its closure by the dense plan where it fits) or else on the CPU, and kept with a dictionary of its own; `cpu`, `cores`, `metal`, `opencl`, `cuda` (one device per NVIDIA GPU) and `xpu` are conforming on real hardware: an Apple M4 Max, an RTX 4090 under Linux, two RTX 5090 under Windows. A recursion over a dense binary relation runs its rounds as products of bit matrices, on the Apple Neural Engine too (`ane`, through Core ML) |
| Command line, queries, the workspace server `streamlog mcp`, the page in the browser | work; since 0.4 with JSON at the boundary, eager inputs, the library module `host` (the clock, cancellable timers, random numbers and arguments; environment variables, files and, since `0.4.4`, TCP, these three only as far as the command line grants them), counters, the view of the batches, record and replay (for programs of every kind, those that use the host included, and for a run that was stopped; the replay runs on the reference machine and is for small runs), runs that SIGTERM or Ctrl-C stops and that still report, and an inspector in the workspace server |
| The fourteen programs of 0.2 (`examples/`) | show their traces on both machines |
| The seven programs of 0.3 (`examples/knowledge/`, `public-data/`) | show their traces on both machines; three of them also run on public data |
| The programs of 0.4: a pipeline, a workflow with a deadline, a publish and subscribe hub, a logic circuit, an authorization service whose memberships change, the agent of the *Outlook* with a stand-in model, a key-value server and a program analysis for an editor, both on TCP, the hub round after round for a run of days, and a network exposure service that kept a GPU and the Neural Engine at work | show their traces on both machines; the workflow and the two servers run with the host, the key-value server with workers killed at random moments and no answered `put` lost, the analysis against an editor that changes a project at random; the recorded runs of the hub, the workflow and the agent replay on the reference machine; the rounds of the hub ran for 72 hours, the exposure service for 69 hours on a GPU and 33 on the Neural Engine |
| Lean 4 proofs (`proofs/`) | They are about the language, not about the Rust code. Proved is every fact, lemma and theorem of §4 in the scope of the proof track, Theorem 1 among them, and of the bulk layer Lemma 7 (`ext(p)` is the least model), Theorem 5 (the search is sound and complete for that model, yields the leaves to the left of the leftmost infinite branch when it does not end, is consumed step by step by the query forms, and depends neither on the scheduling nor on the world) and Theorem 4 (`@gpu` changes no transition; a terminating `all` collects what `tabled all` computes and has the same traces; a divergent one never halts and has only traces of `tabled all`); for specification v0.12 negated calls and aggregates in the goals, the search and the typing, the perfect model, Theorem 5(a)(b) for it, up to divergent nodes, with the outcomes of the sub-searches built level by level from their traversals, its world independence (5(f)), Lemma 7(b): the extensions of `@gpu all` agree with it, and Theorem 4(b) for it: a terminating `all` and `tabled all` or `@gpu all` have the same traces; of the process layer Theorem 2 (a task that is running or searching has a step), Theorem 3 (a future is bound at most once, by its one owner, and a task that waits on it for ever in a fair execution always has a live owner of it) and Corollary 1.1 (a procedure that returns normally has made its outputs values of their types, in every execution); for specification v0.13 the typing of ends, capabilities in messages and groups, with every static lemma, their dynamics, Lemma 11 (closed and abandoned channels stay so), Theorem 1 (a step keeps the state well typed, with tasks, messages and groups as the owners of futures), Theorem 2 (a task that runs or searches has a step, a doomed one R-KILL) and Theorem 3 (an unresolved future has exactly one owner, a task, a queued message or a group with a member, a waiter in a fair execution never waits on an orphan), Theorem 4 (a divergent `all` never answers, and ends only with its group) and Corollary 1.1. Theorems 1 to 5 of v0.13 need only the standing hypotheses of §4, and Lemma 7(a), that an extension is finite, is proved; what each result assumes is in [`proofs/README.md`](../proofs/README.md); no `sorry` and no axiom of its own |
| Platforms | macOS on Apple silicon, Linux and Windows 11 on x86-64: the whole verification passes on each, with every GPU device the machine has. The changelog says for each version what ran where; CI runs all but the GPU devices at every push |

No case disagrees with a verdict that the specification derives by hand. Twelve errata have
been found ([`spec/ERRATA.md`](../spec/ERRATA.md)). All are corrected in the
specification: E1, a gap the proofs found in v0.10, in v0.10.1; E2 to E4, found in v0.12
while writing its checker (a premise that (p-agg) left out, the verdict of N18, which §3.6
contradicted, and variables of the cases spelled like constants), in v0.12.1; E5, found in
v0.13 when the reference machine first ran its controls (the fixture of §5.3 declared a
procedure `cons`, a name of the prelude), in v0.13.1; E6, found in v0.13 by the parallel
runtime's books (§3 and §5 disagreed on a send that finds room on an abandoned channel), in
v0.13.2; E7, a gap in the wording of Lemma 11 that its proof found, in v0.13.3; and E8 and
E9, found by the proof of Theorem 4 for v0.13 (a well-typed state was not asked to be settled, and
a divergent `all` in a group was said never to end), in v0.13.8; and E10, the call of a group
missing among the uses of a procedure, found by three readers who wrote a type checker from the specification
alone ([how](../experiments/lowering/RESULTS.md)), in v0.13.13; and E11 and E12, sentences of §3.1 and §3.10 that did not know yet what v0.13 had added, found by a [reference machine](../experiments/outside-check/TRIAL.md) written from the text alone, in v0.13.14. What these readers found open, no errata but places with two readings, v0.13.15 and v0.13.16 decide, each as this
implementation had read it. PSI is built
to be obviously right, PIM and Delta to be right under every
schedule and on every device.
What comes next, release by release, is in [`ROADMAP.md`](../ROADMAP.md); what changed, and
when, in [`CHANGELOG.md`](../CHANGELOG.md).
