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

### `1.0.0-beta.33`

**A model of another family has checked the reference machine for the first time, and every main theorem has an example now that meets all of its assumptions.** The programs are those of `1.0.0-beta.32`.

#### Added

- **The first check by a model of another family** ([results](experiments/outside-check/LUNA6.md)). OpenAI's GPT-6-Luna wrote a reference machine from the text of the specification alone. It gives the same traces as ours for all 135 required cases and for 289 of 300 hidden programs, and no answer for the other 11, where it met limits of its own.
  Against 6,818 programs with proven traces, with these limits off, it differs in 22: 11 by a convention for runs without an end, 11 by an error of its own that the specification decides. **Nothing speaks against StreamLog.** It found a mistake in our package, five cases without their inputs, and the package has a harder set of programs now.
- **Witnesses that the hypotheses of the main theorems can be met**, each time all of them together (`RegressionMet`), after one theorem had turned out to be empty: for Theorems 1, 2, 3(c), 4(b), 4(c) and 5 and Corollary 1.1, beside the one that the theorems on traces have. For a program in which a task waits for its own future the kernel computes the whole exploration, and so the proof that the specification allows it exactly one trace, `δ`.

#### Changed

- **The tool that explores every run of random programs keeps to a memory limit**, 32 GiB or what `LOWERING_MEMORY` names in MiB. Programs that need more are left out and counted. Without it, one run had taken 859 GiB of a machine that others used as well.

#### Fixed

- Three pages still said that 7,244 recorded runs are allowed by the theorem on the checker of runs. It covers the 5,132 that were checked again for `1.0.0-beta.32`.

## [1.0.0-beta.32] - 2027-01-02

The twenty-first published beta. **For a small program a function that is proven names every trace that the specification allows, and a type checker that is proven says for which programs the theorems hold.** With the pushes `1.0.0-beta.30` to `1.0.0-beta.32`. The specification is v0.13.16. The programs are those of `1.0.0-beta.29`, but for the version of the
specification that they name: no program changes its meaning, and none is refused that was accepted. What is new are proofs, tests and documents.

### Added

- **All traces of a small program, proven** (`traces_exact`, [what runs](proofs/README.md#what-runs)). The checker of runs says of one run that it is allowed. Now somebody explores a program, in every order of its steps, and hands over what was found; a function in Lean computes every state anew and accepts only if no step is missing. Then the traces that it names are *exactly* those that the specification allows, none too many and none
  missing. A program that reads input gets a list of values, which may come at any moment, or as `streamlog run` reads its input (`fed_exact`). It rests on a theorem of its own, `Twins'.step`: a task has only one step, up to the names of what it makes.
- **The explorer of the Rust reference machine held against it.** In 6,607 different programs, 433 of which read input, it finds exactly the same traces. Of 23 planted faults 20 were noticed, and the other three change nothing that can be seen.
- **A type checker that is proven right** (`Written.checked`). If it says yes, the program is well-formed and well-typed by the rules of the specification as they are written in Lean, stratified, and eligible where a bulk query asks for it. So the theorems on traces have no assumption on a program but this yes. It may say no to a program that is well-typed.
- **The Rust checker held against it.** Of 19,932 different programs the Rust checker accepts 18,648, and every one of them is proven to be well-typed. Of 17 faults planted in the Rust checker all were noticed but one, which changes no verdict, once three programs had been added to the suite that only one rule refuses each.
- **All runs of a small program of your own, held against what is proven** (`lowering whole`, [how](proofs/README.md#the-rust-programs-held-against-them)), in a clone of the repository.
- **B47 is a required case**: the server of §3.10 with the ends of its channel, which ends by itself when its last client has ended. Both machines show `out!7 out!7 ✓`, over every order of steps.
- **Checks for what the specification now says**: a test that puts each reserved word at each place for a name, in both syntaxes, one of the written form of strings and sets, and small programs for single sentences. The [table](conformance/coverage/README.md) has 1,193 units.

### Changed

- **Specification v0.13.15 and v0.13.16** decide the places that [three checkers](experiments/lowering/RESULTS.md) and a [reference machine](experiments/outside-check/TRIAL.md), written from the text alone, had found open, each as this implementation had read it: the rows of a table take no ascriptions; a data type has at least one constructor or constant; the eight reserved words name
  nothing, neither a constant nor a channel nor a data type; strings and sets have one written form, character by character; the rules say in their box that a doomed task takes none of them but R-WAKE and R-KILL; and it is free when an extension is computed, and how much of it. No rule of execution and no required trace has changed.

### Fixed

- **The theorem on the checker of runs did not speak of most programs that it was used for**, in `1.0.0-beta.29`. It asks that the types at every call of the initial process are closed, and the program that reads a program into Lean had left them open. So for a program whose initial process calls something, "the specification allows this trace" was computed by proven functions and not covered
  by the theorem as it stands. The types are handed over now, and `Written.checked` has to say yes before a run is counted. It accepted all of 5,132 runs, 2,464 of them of the parallel runtime.
- On the way to this release the theorem on all traces had two assumptions that contradict each other for such programs, so it was true and said nothing about them, in the pushes `1.0.0-beta.30` and `1.0.0-beta.31`, which were not released. It was found by writing the function that decides the assumptions. The case is kept, with a program of which the kernel computes that it meets them all
  ([errors that code and tests share](docs/verification/README.md#errors-that-code-and-tests-share)).

### Verified

- 1,012 tests on an Apple M4 Max, and the required cases, 388 on the runtime with `cores`, `rows`, `host`, `metal`, `opencl`, `ane` and `xpu`, and 378 on the reference machine.
- The development in Lean builds with 288 modules and the three standard axioms.
- What ran under Linux and Windows, and on NVIDIA cards, is in the [notes of the release](https://github.com/bojingler/StreamLog/releases/tag/v1.0.0-beta.32).

## [1.0.0-beta.29] - 2027-01-01

The twentieth published beta, with the pushes `1.0.0-beta.26` to `1.0.0-beta.29`. **A checker of runs that is proven, two applications, and a correction of what our theorems said.** No program changes its meaning, and none that was accepted is refused.

In short: a checker in Lean computes the steps of a recorded run anew, and if it accepts, the specification allows what the run showed; it accepted all of 7,244 runs. Two applications, [a gate for AI agents and authorization models of OpenFGA](apps/README.md), can be built as containers. A [table](conformance/coverage/README.md) says for each sentence of the specification what checks it.
Repaired were the records of runs with groups, which `streamlog replay` could refuse, and `streamlog ref explore`, which could leave a trace out, both since `0.4.0`. Two definitions in Lean had allowed more traces than the specification.

It passed with 1,009 tests on macOS and 1,008 on Linux, 387 conformance cases on the runtime and every
device, under Windows with CUDA, too, and 377 on the reference machine. The full entry is in the changelog at its tag:
[`v1.0.0-beta.29`](https://github.com/bojingler/StreamLog/blob/v1.0.0-beta.29/CHANGELOG.md).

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
