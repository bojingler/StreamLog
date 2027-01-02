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

### `1.0.0-beta.32`

**A correction: the theorem on all traces, of `1.0.0-beta.30` and `1.0.0-beta.31`, said nothing about most programs.** Two of its assumptions contradict each other as soon as the initial process calls something. It is repaired, and that a program meets the assumptions is no longer assumed: a type checker that is proven right decides it.

#### Fixed

- **`traces_exact` and `fed_exact` cover programs whose initial process calls a procedure or a predicate.** One assumption asked that every instance in the initial process has a closed type for every type parameter, as §4.1 wants it, another that it leaves all parameters but the listed ones alone. Both hold only if nothing is called, so for nearly every program the theorem was true and empty. What we said of it, that the traces which it names are all that the specification allows, was not proven for these. Now the other parameters have a fixed closed type in a running program (`Inst.On`), and nothing else of the proof had to change. The comparisons with the Rust machines were not affected, since they compute and compare; they were repeated under the repaired theorem.
- **The programs that are read into Lean meet the assumptions.** The reader had left the instances at calls open, which neither these two theorems nor `trace_checked` allow. They stand beside the program in the files now.

#### Added

- **A type checker that is proven right** (`Written.checked`). If it says yes, the program is well-formed and well-typed by the rules of the specification as they are written in Lean, stratified, and eligible where a bulk query asks for it. So `Written.trace_checked`, `Written.traces_exact` and `Written.fed_exact` have no assumption on the program but this function's yes. It may say no to a program that is well-typed.
- **The Rust checker held against it**, [what runs](proofs/README.md#the-rust-programs-held-against-them). Of 19,932 different programs the Rust checker accepts 18,648, and every one of them is proven to be well-typed. Of 17 faults planted in the Rust checker all were noticed but one, which changes no verdict, once three programs had been added to the suite.
- **All runs of a small program of your own, held against what is proven** (`lowering whole`, [how](proofs/README.md#the-rust-programs-held-against-them)), in a clone of the repository. One command says which traces the reference machine finds, over every order of steps and for the inputs that stand in the file, and a second one whether these are exactly those that the specification allows.
- The comparison of whole programs says how many it leaves out, and why.
- **Three programs in the suite that only one rule refuses each**: an aggregate whose group is bound only after it, a template of `all` and the value of a promise of which the same is true. Where the rule was missing in our checker, no program of the suite had shown it.

#### Changed

- **The proof of all traces holds for programs now in which a negated call or an aggregate gets a channel or a future that the run has made.** Until now it did not accept these. Their outcome is that of another search, and it is proven now, level by level, that no search looks at the names that it carries (`outcomes_blind`): with other channels it does the same, and finds the same. That the aggregates do not look at names either is proven of those of the specification.

### `1.0.0-beta.31`

**Specification v0.13.16, in which nothing is left open that our readers had found, and the proof of all traces for programs that read input.** No program is refused that was accepted, and none changes its meaning.

#### Changed

- **Specification v0.13.15 and v0.13.16** decide the places that [three checkers](experiments/lowering/RESULTS.md) and a [reference machine](experiments/outside-check/TRIAL.md), written from the text alone, had found open, each as this implementation had read it: the rows of a table take no ascriptions; a data type has at least one constructor or constant; the eight reserved words name
  nothing, neither a constant nor a channel nor a data type; strings and sets have one written form, character by character; the rules say in their box that a doomed task takes none of them but R-WAKE and R-KILL; and it is free when an extension is computed, and how much of it. No rule and no required trace has changed.
- **B47 is a required case**: the server of §3.10 with the ends of its channel, which ends by itself when its last client has ended. Both machines show `out!7 out!7 ✓`, over every order of steps.

#### Added

- **All traces of a program that reads input, proven** (`traces_exact`, `fed_exact`, [what runs](proofs/README.md#what-runs)). `tracesF` gets a list of values for the environment to give, and names exactly the traces that the specification allows for them: if each may come at any moment, or as `streamlog run` reads its input, when the program waits. New among them are
  the runs that end by waiting for more (§3.2), which the checker of single runs accepts now, too.
- **The explorer of the Rust reference machine held against it, with inputs.** 7,036 different programs, 454 of which read input, and these twice: 7,756 explorations with 379,553 states, and no difference. Programs with runs that never end are compared now, too; they had been left out, and a planted fault got through that way. Of 21 planted faults 18 were noticed, and the other three change nothing that can be seen.
- **Checks for what the specification now says**: a test that puts each reserved word at each place for a name, in both syntaxes; one of the written form of strings and sets; five small programs that have to be refused; and one of a member of a failed group that stands at an input, and takes none any more, which none of the programs that are compared had shown. The [table](conformance/coverage/README.md) has 1,193 units, and every one that is new or has changed was judged again.

### `1.0.0-beta.30`

**Whether the reference machine shows exactly the traces that the specification allows, none too many and none missing, can now be decided for a small program; for all 8,381 that we tried it does.** Only proofs, tests and documents have changed; the programs are those of `1.0.0-beta.29`.

#### Added

- **All traces of a program, proven** (`traces_exact`, [what runs](proofs/README.md#what-runs)). The checker of runs says of one run that it is allowed. Now somebody explores a program, in every order of its steps, and hands over what was found; a function in Lean computes every state anew and accepts only if no step is missing. Then the traces that it names are *exactly* those
  that the specification allows, of those without an input. It rests on a theorem of its own, `Twins'.step`: a task has only one step, up to the names of what it makes. Left out are programs that read input, and those in which a negated call or an aggregate gets a channel that the run has made.
- **The explorer of the Rust reference machine held against it.** In 8,381 programs, 8,104 of them random, with 401,104 states, it finds exactly the 13,718 traces that the specification allows. Of fourteen planted faults eleven were noticed, and three change nothing that can be seen. Continuous integration repeats a part with every push.
- Two definitions in Lean that allowed too much came out on the way to this theorem, and are corrected in `1.0.0-beta.29`. Both would have made it false.

## [1.0.0-beta.29] - 2027-01-01

The twentieth published beta. **A checker of runs that is proven, two applications, and a correction of what our theorems said.** With the pushes `1.0.0-beta.26` to `1.0.0-beta.29`. Nothing changed in the language: the type checker and the front ends are those of `1.0.0-beta.25`, so no program changes its meaning and none is refused that was
accepted. Two faults are repaired: one of the runtime, in the records of runs, and one of `streamlog ref explore`, which could leave a trace out.

### Added

- **A checker of runs, proven in Lean: if it accepts a trace, the specification allows this trace** (`trace_checked`, [what runs](proofs/README.md#what-runs)). It computes every step of a run anew, by functions that are proven to take only steps of the rules, and compares what is visible. This holds for every rule and every well-typed program
  that satisfies the standing hypotheses of §4, whoever found the steps. That a program is well-typed is still the judgement of the checker in Rust. It accepted **every one of 7,244 runs, 3,456 of them of the parallel runtime**, whose steps come from the records that `streamlog run --record` writes, and 1,700 with bulk
  queries. Of twenty faults planted in the reference machine nineteen were noticed; the twentieth changes nothing that can be seen. Ten programs with large relations are left out. You can check [a run of your own](proofs/README.md#the-rust-programs-held-against-them).
- **What it is made of, each as a function in Lean with the proof that it is what the specification defines**: the canonical order, all 34 built-ins, unification, the search of §3.4 with negated calls and aggregates, and the extension of a bulk query, computed by rounds, level by level, no row too many and none missing. The Rust
  code gives the same answers in 136,000 random calls of the built-ins, 80,000 problems of unification and 5,630 searches. Continuous integration repeats a part of all this with every push.
- **Two applications** ([`apps/`](apps/README.md)), made with the Rust interface that everybody has, and ready to run as containers:
  - **A gate for AI agents.** It remembers what the agents of a session have read, written and told each other, and objects before a call of a tool that would send something out after private content and foreign text have come together. It speaks the hooks of Claude Code. Held against 22,940
    recorded runs of AgentDojo it stopped 94 % of the 1,178 attacks that had sent something out, and came between the person and harmless work in 16 % of the tasks ([results](apps/trial/agentdojo/RESULTS.md), with what speaks against them).
  - **Who may do what, and why**, for authorization models of OpenFGA. It gives the expected answer in all 1,745 tests of the 36 sample stores that it can read; it has no conditions and no modules, which the other 18 need. The gate can ask it, or any service that speaks the Authorization API 1.0.
- **Which check stands behind which sentence** ([`conformance/coverage`](conformance/coverage/README.md)). The normative sections of the specification are cut into 1,179 numbered units, and a table says for each what would fail if an implementation
  violated it, or that nothing would. Two agents who did not know the program judged them apart from each other; the weaker judgement stands. For 29 units at least one of them found no check, nearly all about what the type checker must refuse. Programs were written for those that a program can reach.
  **The implementation was right in all of them.** A test holds the table to the text, to the checks that exist, and to what its page says; and it fails if a rule of execution is used by no case any more.
- **A second reference machine, written from the specification alone** ([trial](experiments/outside-check/TRIAL.md)), by an agent that had seen nothing of ours. Both allow exactly the same traces for 135 required cases and 300 hidden programs, over every order of steps. It found two places
  of the specification that did not know yet what version 0.13 had added.
- **A check by another model** ([`experiments/outside-check`](experiments/outside-check/owner/README.md)): tasks, hidden programs and the evaluation for a person, or for a model of another family, who wants to check StreamLog from the text of its specification alone.
- `streamlog_psi::replay::steps`: the steps of the reference machine that follow a record, for a program that wants to look at them.

### Changed

- **Specification v0.13.14** corrects errata [E11 and E12](spec/ERRATA.md): R-GROUP makes a task, and §3.1 and Theorem 3(c) name it now where they named only R-PAR and R-SPAWN; and the server of §3.10 knows that channels can be closed. No rule and no required trace changes, and nothing changes for programs. The variant of
  that server which the section describes now is among our cases.
- **The README is rewritten after an independent assessment.** How StreamLog was made comes early, what is behind the state of the art is said with numbers, and how to get ready-made programs is there.
- **The [credits](docs/credits.md) stand in three groups**: *built on*, *inspired by*, *earlier work*. Added are, among others, *Linear Promises* (Rau, Voss and Sarkar, 2021), which has the heart of our typing of promises and should have been named from the beginning; GLP, a concurrent logic language of today;
  Cedar's way to develop with proofs; and Warshall and Warren for closures by bit matrices.

### Fixed

- **`streamlog replay` could refuse a run that the specification allows**, since groups exist (`0.4.0`). Where the last member of a group came to its end just as a failure marked this group from above, the group reported `aborted`, and the record said that the member had ended by itself, which no execution
  does in that order. The same could happen between the end of an inner group and that of the group above it. Both are one step now, as in §3.1. What programs did and showed was right; only the record was not, so records of such runs have to be made again. Repaired in `1.0.0-beta.27`; found by the first runs that the checker got.
- **`streamlog ref explore` could leave a trace out and still say that every run was explored**, since `0.4.0`; so could `streamlog test` and the tool `explore` of `streamlog mcp`, which use the same exploration. It takes states for one that differ only in what nobody can reach any more. But if the receive end of a channel lies in a future that nobody
  can reach, a send may still go through, where it can only fail if the end is gone (§3.3, since v0.13.2). If both states came up in one program, the one that was seen first stood for both. Such a program has to put a receive end into a future and then drop the future, in one of several orders of its steps; the cases, the corpus and the generated programs have none.
  Running programs was never concerned. It was found while the explorer was held against a proven one, which comes with the next version.
- **The theorems about runs spoke of more traces than the specification allows**, for two reasons. From `1.0.0-beta.1` to `1.0.0-beta.28` the definition in Lean of a variant of a clause (§1.7) allowed a renaming that exchanges two channels of the environment of the same type, so that a procedure that sends on the one could also be taken as sending on the other.
  No program ever behaved differently for it, and the checker of runs computed right: of 296 real runs in whose traces we exchanged two channels it refuses every one. All theorems hold with the right definition, and `RegressionVariants` keeps the case. It was found by the next proof, that a task has only one step up to names
  ([errors that code and tests share](docs/verification/README.md#errors-that-code-and-tests-share)).
  And in the pushes `1.0.0-beta.27` and `1.0.0-beta.28`, which were not released, the theorem on the checker of runs took a state for a deadlock if none of its tasks had a step *as it was written*, which is also so where two tasks are about to give a new channel the same name. The checker itself never accepted such an end. An end must
  now hold for every choice of names, a new theorem says that a run with the end `δ` ends with every task suspended, and `RegressionEnds` keeps the case.
- A test of the records of groups depended on luck: it wanted to see a rare order of events, which on a machine with few processors at low priority never came. Its programs now differ in length, so that the order comes up on a single processor, too.

### Corrected

- **Three pages said that we had no comparison on program analyses.** There is one, with [Soufflé](public-data/souffle/README.md), since `1.0.0-beta.22`. The published times of SRDatalog for three of its four questions are named now as well: it is ahead there.
- The page on verification said that people had compared the definitions in Lean with the text of the specification. Nobody but the model that wrote them has.

### Verified

- 1,009 tests on an Apple M4 Max, and the required cases, 387 on the runtime with `cores`, `rows`, `host`, `metal`, `opencl`, `ane` and `xpu`, and 377 on the reference machine.
- The development in Lean builds with 260 modules and the three standard axioms; its functions accepted every recorded run that they were given, and agreed with the Rust code in every call, unification and search.
- What ran under Linux and Windows, and on NVIDIA cards, is in the [notes of the release](https://github.com/bojingler/StreamLog/releases/tag/v1.0.0-beta.29).

## [1.0.0-beta.25] - 2027-01-01

The nineteenth published beta. **The specification is v0.13.13, and the type checker has been written three more times, by readers who had only its text.** No program changes its meaning, none that was accepted is refused, and the runtime is that of `1.0.0-beta.24`.

In short: its author reopened the specification to correct erratum E10, which the three readers had noticed: a call in `group w q(…)` counts as a use of the procedure. Three agents in fresh sessions wrote type checkers from the specification alone, and give the same verdict as ours on all of 30,028 programs that they had not seen; two controls without
the specification reached 81 to 97 %, and were wrong together far more often than chance would have it.

It passed with 904 tests on macOS, 387 conformance cases on the runtime and every device of the Mac, and 377 on the reference machine. The full entry is in the changelog at its tag:
[`v1.0.0-beta.25`](https://github.com/bojingler/StreamLog/blob/v1.0.0-beta.25/CHANGELOG.md).

## [1.0.0-beta.24] - 2027-01-01

The eighteenth published beta. **Large recursions that find most rows many times take less time, on a graphics card a fraction of it.** Nothing changed in the language, and no answer changed.

In short: a join with many pairs asks a sample first and is left where most pairs lead to rows that others have found; the evaluation row by row makes its lists by all threads and cuts its rounds by their work; and the evaluation by indices orders the atoms of a rule anew as soon as one predicate has grown. On Linux with an RTX 4090 the points-to analysis of httpd went from 9.7 to 2.6 s with `cuda`, for 22 to 75 % more of the computer's own memory in the largest questions, and on an M4 Max from 9.4 to 2.0 s with `metal`.

It passed with 904 tests on macOS and 902 on Linux, and 385 conformance cases on the runtime and every
device, under Windows with CUDA, too. The full entry is in the changelog at its tag:
[`v1.0.0-beta.24`](https://github.com/bojingler/StreamLog/blob/v1.0.0-beta.24/CHANGELOG.md).

## [1.0.0-beta.23] - 2027-01-01

The seventeenth published beta. **Large tables and relations take less memory, many about half.** Nothing changed in the language, and no answer changed.

In short: tables read from files are kept by columns, a number in eight bytes and a string in four beside a list of the different ones; only the relations that a query can read stay after the load; and nothing is held longer than it is needed when a recursion leaves the joins. On an M4 Max the points-to analysis of PostgreSQL went from 13,428 to 6,480 MiB and the closure of a graph with 400 million rows from 10,992 to 4,771.

It passed with 898 tests on macOS and 895 on Linux, and 385 conformance cases on the runtime and every
device, under Windows with CUDA, too. The full entry is in the changelog at its tag:
[`v1.0.0-beta.23`](https://github.com/bojingler/StreamLog/blob/v1.0.0-beta.23/CHANGELOG.md).

## [1.0.0-beta.22] - 2026-12-31

The sixteenth published beta. **Programs written for Soufflé run on StreamLog, and a comparison with Soufflé can be repeated by anybody.** Nothing changed in the language or in the engine, and no answer changed.

In short: [`tools/from-souffle.py`](tools/from-souffle.py) translates a Datalog program for Soufflé with its fact files, and refuses what it cannot translate, with the line. [`public-data/souffle`](public-data/souffle/README.md) has the same questions for both, the rules of the measurement, the scripts and the results: StreamLog was faster in all but one, and took two to eight times the memory outside of dense graphs.
`1.0.0` comes no earlier than six months after somebody outside the project first used StreamLog, and after six quiet months.

It passed with 887 tests on macOS and 885 on Linux, and 385 conformance cases on the runtime and every
device. The full entry is in the changelog at its tag:
[`v1.0.0-beta.22`](https://github.com/bojingler/StreamLog/blob/v1.0.0-beta.22/CHANGELOG.md).

## [1.0.0-beta.21] - 2026-12-31

The fifteenth published beta. **`tabled all` over a set that the program holds is as fast as `@gpu all`, and a rule that computes a value takes memory for its rows, not for the ways to them.** Nothing changed in the language, and no answer changed.

In short: the bulk engine answers `tabled all` over sets with 16 elements or more, so that a thousand questions about a chain of 64 links take 0.13 s instead of 1.18 on the M4 Max. A rule with a sum or another computed value goes by indices where a sample says that it pays: 20 million rows from 162 million pairs take 0.70 s and 1,838 MiB instead of 1.11 s and 15,700 MiB.

It passed with 883 tests on macOS and 881 on Linux, and 385 conformance cases on the runtime and every
device, under Windows with CUDA, too. The full entry is in the changelog at its tag:
[`v1.0.0-beta.21`](https://github.com/bojingler/StreamLog/blob/v1.0.0-beta.21/CHANGELOG.md).

## [1.0.0-beta.20] - 2026-12-31

The fourteenth published beta. **The documentation is sorted by what a reader wants, explains with pictures, and is held to the program by tests.** Nothing changed in the language, and no answer changed.

In short: the one long page about syntax is ten pages, [`docs/README.md`](docs/README.md) leads to all of them, and tests compare links, programs, commands and options with the program. New are the pages on tasks, search, relations, modes and types, the diagrams, [which form is fast](docs/performance/choosing-a-form.md) and the [white paper](docs/white-paper.md).
`run --bulk-report` and `streamlog plan` no longer fail for a program whose numbers go beyond 32 bits.

It passed with 878 tests on macOS and 876 on Linux, and 385 conformance cases on the runtime and every
device. The full entry is in the changelog at its tag:
[`v1.0.0-beta.20`](https://github.com/bojingler/StreamLog/blob/v1.0.0-beta.20/CHANGELOG.md).

## [1.0.0-beta.19] - 2026-12-31

The thirteenth published beta. **A rule that derives its rows many times over takes memory for the rows, with recursion or without.** Nothing changed in the language, and no answer changed.

In short: a rule without recursion that finds each row many times, such as who shares a label with whom, goes by indices where a sample says that it pays, and so does the first round of a recursion: nine million pairs in 279 million ways take 0.63 s and 836 MiB instead of 1.53 s and 18,174 MiB on the M4 Max.

It passed with 863 tests on macOS and 861 on Linux, and 385 conformance cases on the runtime and every
device. The full entry is in the changelog at its tag:
[`v1.0.0-beta.19`](https://github.com/bojingler/StreamLog/blob/v1.0.0-beta.19/CHANGELOG.md).

## [1.0.0-beta.18] - 2026-12-31

The twelfth published beta. **No recursion over predicates with up to four arguments keeps every way to a row in memory any more.** Nothing changed in the language, and no answer changed.

In short: a recursion that is neither a closure nor a chain goes by indices when the joins take too long for what they find: a points-to analysis with fields, two million rows that are derived some hundred times each, takes 0.13 s and 173 MiB instead of 2.07 s and 12,928 MiB on the M4 Max.

It passed with 862 tests on macOS and 860 on Linux, and 385 conformance cases on the runtime and every
device. The full entry is in the changelog at its tag:
[`v1.0.0-beta.18`](https://github.com/bojingler/StreamLog/blob/v1.0.0-beta.18/CHANGELOG.md).

## [1.0.0-beta.17] - 2026-12-31

The eleventh published beta. **Recursions of several predicates that call each other are evaluated without joins, and a program may walk through a long text character by character.** Nothing changed in the language, and no answer changed.

In short: predicates with two arguments whose rules are chains, as in a points-to analysis, go row by row as soon as the joins take too long for what they find: with 30,000 variables that share much 0.15 s and 337 MiB instead of 1.70 s and 15,725 MiB on the M4 Max. A round that is too large for the joins begins again that way, where it was an error. A walk with `string::code` through a text of 1.3 million characters
takes 0.10 s instead of 12.

It passed with 855 tests on macOS and 853 on Linux, and 385 conformance cases on the runtime and every
device. The full entry is in the changelog at its tag:
[`v1.0.0-beta.17`](https://github.com/bojingler/StreamLog/blob/v1.0.0-beta.17/CHANGELOG.md).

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
