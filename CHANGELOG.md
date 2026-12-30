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

### `1.0.0-beta.16`

**Large answers follow the facts as the relations do, and a question about any of many values is one search.** Nothing changed in the language, and no answer changed.

#### Changed

- **An answer is made from the last one.** Since `1.0.0-beta.14` the engine corrects the relations over a set that changes a little, but it sorted and built the answer anew in every round, and with thousands
  of rows that was nearly all of the time. Now what comes into a relation and goes is put into the last answer or taken out. This holds for one column and for several, whatever the template makes of
  a row, and for up to 2²⁰ rows instead of 2¹⁶. The answers share their pieces with each other, so what is asked about them next has little to compare; an answer that has not changed is the same set as before.
- **Many values are one search, if the rule does not say which one it was.** `exposed(X) :- reach(X, Y), sensitive(Y)` asked the recursion what reaches each sensitive node, one search for every `Y`, and with many of them
  computed the whole closure. Now a single search begins at all of them. A constant stands for the values in the rules, on every device, wherever `Y` stands in no other place of the clause
  ([`docs/device-abi.md`](docs/device-abi.md), *One search for all values*). The idea is from Ramakrishnan, Beeri and Krishnamurthy (1988).
- **Sets are compared faster.** Two names are the same if they stand at the same place, which was not looked at when terms were put in order, and constructors over numbers and strings are compared without the machinery for terms of
  any depth. Building and changing sets of pairs takes 14 to 16 % fewer instructions.
- In the crate `streamlog-delta` a request may say what its template makes of a row (`Request::template`), and an answer may come as that set (`Tuples::as_set`).

#### Fixed

- **A clause with a constant or a repeated variable in its head may have an aggregate**: `total(1, N) :- N = count{X, Y | e(X, Y)}` was refused, "the tuple variable `X` of an aggregate has no type", since `0.2.23`.
  `total(K, N) :- K = 1, N = …` was the way around it. No program changes its meaning.
- The test `a_grant_of_a_single_file` failed if the target directory was below a linked one, as `/tmp` is on macOS.

#### Measured

On the M4 Max, which did nothing else, 2026-12-30, with `cores`; medians. A program holds a graph as a set, changes one link in every round, and asks. Microseconds a round:

| Asked in every round | `1.0.0-beta.15` | `1.0.0-beta.16` |
| --- | ---: | ---: |
| 10,000 links, 5,000 nodes: what a node reaches | 212 | 80 |
| which nodes reach one of five sensitive ones | 142 | 9 |
| which nodes reach one of 1,000 | 193 | 9 |
| what one of three others reaches | 886 | 86 |
| all pairs two links apart (20,000 rows) | 2,053 | 12 |
| 100,000 links, 100,000 nodes: what a node reaches | 31 | 27 |
| which nodes reach one of five sensitive ones | 47 | 12 |
| 200,000 links, 100,000 nodes: all pairs two links apart (400,000 rows) | 46,323 | 77 |

- One question by itself, which of 10,000 nodes with 20,000 links reach one of 1,000 sensitive ones: 180 ms and 2.2 GiB before, under 1 ms and 22 MiB now. Of 100,000 nodes: 348 ms and 3.5 GiB, now 7 ms and 148 MiB.
- `exposure.kl1`, from start to exit, 512 hosts: on `cpu` 0.096 s before and 0.029 s now, on `cores` 0.030 and 0.023 s. 4,096 hosts on `cores`: 0.362 s and 827 MiB, now 0.319 s and 200 MiB. With 8,000 hosts a round takes 2.2 ms instead of 2.8.
- The classics take as long as before, some a few percent less. What a node's direct neighbours are, and whether one given node reaches a sensitive one, takes as long as before.

#### Verified

On the M4 Max, on a fresh clone:

- 844 tests, and once more all of them with sets and thresholds cut small (`--cfg small_pieces`), and the 385 conformance cases on every device, the Neural Engine included. The Linux machine with its RTX 4090 has not seen this version yet, nor
  has the one with Windows.
- Random programs ask for one constant that stands for all values, 3,234 times in the longest run, and get the 17.5 million rows that the joins give.
- Of 54 faults that were put into the new code on purpose, the tests find all.

### `1.0.0-beta.15`

**A change of a large set copies a small part of it, also if somebody else holds the set.** Nothing changed in the language, and no answer changed.

#### Changed

- **Sets share what they have in common.** Since `1.0.0-beta.14` a set that nobody reads any more becomes the next one. But a set that is asked about is held by the bulk engine, which compares it with
  the next one, and one that another task or a message has is held too, and so is one that a procedure passes to a predicate: it was copied whole. Now a set of more than 512 elements is cut into pieces of some hundred when it is changed for the first time, and
  a change makes one of them anew. To compare two such sets the engine passes by the pieces that both have. How a set is cut shows nowhere: not in its order, nor in its text, nor in what it is equal to.
- **An answer is put in order as numbers**, and not sorted again when it becomes a set. That was most of what was left of a round in which the engine corrects its relations.
- In the crate `streamlog-core` the elements of a set are a type of their own, `Elems`, and no slice any more: `iter`, `get`, `find` and `stretches` read them. `Term::subterms` gives an iterator.

#### Measured

On the silent M4 Max, `1.0.0-beta.14` and this version in turn, medians of three runs, with the same answers. A service holds a graph as a set, adds a link in every round and asks about the new graph; milliseconds a
round after the first hundred, with `cores`:

| Asked in every round | 10,000 links, 5,000 nodes | | 100,000 links, 100,000 nodes | |
| --- | ---: | ---: | ---: | ---: |
| | `beta.14` | `beta.15` | `beta.14` | `beta.15` |
| the direct neighbours of a node | 0.10 | 0.009 | 0.72 | 0.019 |
| every node that it reaches | 0.37 | 0.21 | 0.75 | 0.030 |
| what a node reaches, for 10 nodes one after the other | 2.3 | 1.6 | 0.86 | 0.17 |
| through a rule: which nodes reach one of five sensitive ones | 0.30 | 0.14 | 0.78 | 0.046 |
| through a rule: which nodes one of three others reaches | 1.2 | 0.89 | 0.77 | 0.044 |

A round of `exposure.kl1` with 8,000 hosts and 4,000 rules takes 2.8 ms instead of 4.8, and to build a set of 50,000 pairs, twice, 0.04 s instead of 0.56. **There is a price**: the queens take 2 % longer, and so do short
naive reversals of `nrev.kl1`; the pure engine of `streamlog bench`, tasks, the ring, a table of a million rows and small sets are as fast as before, within 2 %.

#### Verified

- 837 tests, and once more all of them with nearly every set that a program changes in pieces of four elements (`--cfg small_pieces`, [`docs/building.md`](docs/building.md)), which continuous integration does from now on for the
  runtime and the bulk engine. Without this no random program had sets large enough to be cut.
- Of 23 faults that were put into the new code on purpose, the tests find all.

## [1.0.0-beta.14] - 2026-12-30

The ninth published beta. **It mends bulk queries that could miss rows where a rule names a number beyond 32 bits**, since `0.3.0` (*Fixed*). If your programs have such rules, use this version
or a later one.

**The answers about knowledge that changes a little are corrected, not computed again; a set that is built or changed is not copied any more; a question computes only what it needs of a recursion below
it; and recursion on a GPU waits for the GPU three times in a round instead of twenty.** Nothing changed in the language, and no answer changed but some that were wrong (*Fixed*).

### Fixed

- **Bulk queries could miss rows where a rule names a number beyond the 32 bits of a device.** Such numbers have no place on a device, so the CPU computes the relation. In these three cases
  the device passed over the rule instead, and its rows were missing, with `cores`, the default, as on a GPU:
  - the number is the result of a computation: `five(X) :- t(X), X * 1000000000 = 5000000000`, since `0.3.0`;
  - or a sum: `5000000000 = sum{Y | u(Y)}`, since `0.3.0`;
  - or it stands in the head of a clause of a recursive predicate over a set, and the query asks for it: `link(E, 3000000000, 5) :- member(pair(_, 5), E)` and `@gpu all(Y : link(E, 3000000000, Y))`, since
    `1.0.0-beta.13`.

  Numbers beyond 32 bits in the facts, and results that a variable takes, were not concerned, nor were `--device rows`, `all` and the reference machine. New tests make random programs with such numbers and
  compare them with the machine's own evaluation.

### Changed

- **Relations follow their sets.** A program that adds a fact to a set, or takes one out, and asks again gets its answer from the relations of the last set, in which only
  what the change touches is corrected: recursions, negated calls, counts, sums, least and greatest values. That begins with the fifth set in a row that differs from the one before in a few
  elements, if they have 256 facts or more. A change that touches much is computed as before, and so are answers with more than 65,536 rows. The engine holds the last sets of up to four such rows for each
  predicate. This runs on the CPU, whatever the device is. ([`docs/device-abi.md`](docs/device-abi.md), *From one set to the next*.)
  Where every change concerns most of a relation nothing is gained, and the attempts to find that out cost up to half as much again over the first 40 sets, and less and less after that.
- **A set that nobody reads any more becomes the next one.** `set::insert`, `set::union` and `set::diff` copied the whole set for each element, and a loop kept every one of them until it ended. Now the
  elements are taken along, if the program reads the old set nowhere again; it finds that out when it is loaded, and for a task when it gets there. Of a set that is asked about, the engine holds the last
  version to compare it with the next, and there it is copied as before. Programs without
  sets take the same number of instructions; a loop of very short `once` queries takes 2 % more. In the crate `streamlog-core` a set value holds an `Arc<Vec<Term>>` now instead of an `Arc<[Term]>`.
- **What is kept for a set is found at once** if a program asks about the same set again, without a look at each of its elements.
- **A recursion is computed only where the rules above it read it**, if its relation depends on a set. `exposed(P, X) :- reach(P, X, Y), sensitive(P, Y)` now computes what leads to a
  sensitive node, and not where every node leads; with `X` known, where this one leads. Until now that held for a question to the recursive
  predicate itself. The recursion needs one of the forms of `1.0.0-beta.13`, and another atom of the clause has to say which values it reads. Negated calls and
  the group of an aggregate count too. After enough such questions about the same sets the whole is computed, and kept for all.
  ([`docs/device-abi.md`](docs/device-abi.md), *Through the rules above a recursion*.)
- **What a program asked about the last sets is expected of the next.** If the last two needed the whole relation, the next one begins with it. Until now each new set
  was asked in parts first, and then computed whole as well, which took up to twice as long as it had to.
- **A round of joins on `metal`, `opencl` and `cuda` is waited for only where the host needs a number**: the digits of a sort, the size of a join, how many rows are new.
  Until now it waited after every step. The relations had stayed on the GPU before, and the loop itself stays on the host: a loop on the GPU would hardly gain more
  ([`docs/device-abi.md`](docs/device-abi.md), *What is waited for*).
- **The GPUs use their buffers again**, as `cores` has done since `1.0.0-beta.3`, and give them back when an evaluation or a batch is done.
- **What ascends is not sorted again**, on any device: the second relation of a join is in order already where it is joined on its first
  columns, as in most recursions.
- **The parameters of a kernel go with its launch.** Each had a buffer of its own, and CUDA waits for all kernels before it fills one.
- What these four gain on an NVIDIA GPU was compared in turn, but on a machine in use, so it is no measurement: a round of a recursion that only the joins take, over three columns, took 1.5 to 3.7 times
  less on an RTX 4090, and from some 10 million rows on that GPU was ahead of the 128 threads beside it. Batches took as long as before there. Closures over two columns are matrices or go value
  by value, as before, and `cores` stays the default.

### Added

- `run --counters` also counts the instances that were computed from a part of a recursion below them, and those that were followed from the one before.
- A failure of a GPU that shows only when nobody waits for that step any more is still told to everyone whose result it touches, also where a relation stays on the GPU
  and is read much later. The tests run every evaluation and batch once for each of its steps, and let that step fail.
- `device check` compares two more steps with their definition, `fresh` and `join_ascending`.

### Documents

- **The README says what StreamLog is for, and what not**, how it compares with what else there is, and that the proofs are about the language and not about the code. It follows an assessment by
  an agent that was given nothing but the address of this repository, and it is a quarter as long. What stood in it is in pages of its own: [what works](docs/status.md), [speed](docs/speed.md),
  [running programs](docs/running.md), [building and testing](docs/building.md), [Claude Code](docs/claude-code.md) and [what lies where](docs/layout.md). Its example is tested like those of the guides.
- [`docs/speed.md`](docs/speed.md) names those who used bit matrices for the same questions before (RecStep, 2018), newer numbers of others (SRDatalog, 2026), and what SICStus Prolog
  publishes for the naive reverse: more than three times ours.
- [**Whose work this rests on**](docs/credits.md) is new: the papers and systems that StreamLog uses, and what it took from each. Among them Motik, Nenov, Piro and Horrocks, and Gupta, Mumick and
  Subrahmanian, for the relations that follow their facts.
- Corrected: the table of what works said that Theorems 4 and 5 for v0.13 need hypotheses of their own. They have needed only the standing ones of §4 since they were proved so
  ([`proofs/README.md`](proofs/README.md)).

### Measured

On the silent M4 Max, `1.0.0-beta.13` and this version in turn, two passes of three or five runs each; both gave the same answers. A service holds a graph as a set, adds a link in every round and asks
about the new graph. Milliseconds a round, with `cores`:

| Asked in every round | 10,000 links, 5,000 nodes | | 100,000 links, 100,000 nodes | |
| --- | ---: | ---: | ---: | ---: |
| | `beta.13` | `beta.14` | `beta.13` | `beta.14` |
| the direct neighbours of a node | 0.79 | 0.16 | 5.3 | 2.1 |
| every node that it reaches | 0.83 | 0.41 | 5.1 | 2.0 |
| what a node reaches, for 10 nodes one after the other | 4.5 | 2.5 | 40 | 7.1 |
| the same for 100 nodes | 43 | 22 | | |
| through a rule: which nodes reach one of five sensitive ones | 26 | 0.40 | 31 | 3.7 |
| through a rule: whether a given node does | 26 | 0.24 | 30 | 3.2 |
| through a rule: which nodes one of three others reaches | 17 | 1.2 | 27 | 3.5 |

| Program | `beta.13` | `beta.14` |
| --- | ---: | ---: |
| `exposure.kl1`, 8,000 hosts and 4,000 rules, a round, `cores` | 157 ms | 7.1 ms |
| the same, `metal` | 252 ms | 10.4 ms |
| `exposure.kl1`, 512 hosts, 10 rounds from start to exit, `metal` | 0.33 s | 0.14 s |
| a set of 10,000 pairs, built twice, one pair after the other | 0.70 s, 2.7 GiB | 0.04 s, 11 MiB |
| a recursion over three columns, 19.8 million rows, `metal` | 3.0 s | 2.2 s |
| the same, 49.5 million rows, `metal` | 3.9 s | 2.8 s |
| 64 batches of 256 requests against 5.1 million rows, `metal` | 0.106 s | 0.083 s |

On `cores` that recursion takes 1.1 and 2.1 s with either version. The classics of `examples/`, closures and batches on `cores`, and a table of a million rows differ by a few percent, either way.
More is in [`docs/speed.md`](docs/speed.md).

### Verified

- On Linux with an RTX 4090: 824 tests, 385 conformance cases on the runtime and on `cpu`, `rows`, `host`, `cores`, `opencl`, `cuda` and `xpu`, 375 on the reference machine, every device check, and the
  model check of the scheduler. On an Apple M3 Ultra: 826 tests, the cases and the device checks on `cpu`, `rows`, `host`, `cores`, `metal`, `opencl` and `xpu`. The Lean build: by continuous
  integration. What ran on the commit of this release is in its notes.
- Random programs, compared with the definition: 60,000 with rules of every kind over sets, 42,400 of the forms that are computed in part, 10,000 that build and change sets, and 29 million rows of relations that followed their
  sets. Such programs found the missing rows (*Fixed*).
- Of 40 faults that were put into the code for relations that follow their sets, and of 15 into that for sets in place, the tests find all.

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
