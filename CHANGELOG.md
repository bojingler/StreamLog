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

The pushes `1.0.0-beta.4` and `1.0.0-beta.5` (both 2026-12-25) change nothing in the language: every program means what it meant. More recursions go
over to bit matrices, large relations take less time and memory, and a machine with many threads is used whole under
Windows too.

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
| Naive reverse, one worker, M LIPS | 8.6 → 23.0 | 4.7 → 13.1 | 4.8 → 15.2 |
| Naive reverse, every thread, M LIPS | 76 → 276 | 343 → 714 | 106 → 719 |
| Or-parallel search, every thread, s | 0.220 → 0.053 | 0.200 → 0.025 | 0.214 → 0.049 |
| Sums in a machine word, M numbers/s | 1.4 → 16.3 | 1.0 → 9.7 | 0.8 → 10.5 |
| `queens.kl1`, `size 11`, one worker, s | 6.84 → 0.56 | 7.79 → 0.90 | 11.53 → 0.79 |
| `queens.kl1`, `size 11`, every thread, s | 0.926 → 0.053 | 0.303 → 0.038 | 0.989 → 0.059 |
| `ring.kl1`, a million passes, every thread, s | 2.64 → 0.35 | 3.85 → 0.72 | 10.99 → 0.66 |
| `tree.kl1`, 999,999 tasks, every thread, s | 2.45 → 0.11 | 3.47 → 0.24 | 3.95 → 0.28 |
| `nrev.kl1`, 10 lists of 1,000, s | 0.88 → 0.23 | 1.92 → 0.43 | 1.51 → 0.37 |
| A table of a million facts, s | 5.85 → 0.15 | 9.70 → 0.38 | 9.85 → 0.36 |
| Closure of 5.1 million rows, `cores`, s | 0.363 → 0.005 | 1.444 → 0.007 | 1.198 → 0.007 |
| Its batches, `cores`, s | 0.37 → 0.09 | 0.70 → 0.14 | 1.55 → 0.18 |
| `exposure.kl1`, small, `cores`, s | 0.111 → 0.042 | 0.174 → 0.066 | 0.206 → 0.097 |

### Faster

Numbers that are not in the README's tables come from runs beside other work and are hints.

- **A recursion that keeps an argument is evaluated for each value of it by itself** (`1.0.0-beta.5`). In
  `reach(X, Z) :- reach(X, Y), road(Y, Z)` no row with one `X` depends on a row with another, so each is taken to its end alone:
  a thread marks what it has found, and nothing is sorted or merged. It works with any number of constants, where the bit
  matrices end at 65,536, and below that a sample of 64 values decides between the two. Rows, rounds and inferences are those of
  the joins, and the inferences are made one by one. Timed on an M4 Max and on the Threadripper under Windows, the closure of a graph
  of 100,000 nodes (99 million rows) took 0.11 s on either, instead of 2.1 and 3.2; reachability in the mesh `fe_body` (156 million
  pairs) 0.16 and 0.25 s instead of 0.30 and 0.55, and in the Gnutella network 0.46 s under Windows instead of 0.97: 4.5 billion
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
  pairs) takes 1.6 s from the start of the program to its answer, timed, where it took 14.5 beside other work before, and 15 GiB of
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

## [1.0.0-beta.3] - 2026-12-25

The second published beta, with the pushes `1.0.0-beta.2` and `1.0.0-beta.3`. **Nothing changes in the language**: every
program means what it meant. It is about speed and memory, mends faults, one of which cut off what a program had sent, and
brings what the evaluation of the skills and the guide for newcomers had found missing in the tools and in the library. One
thing may be noticed: a program with more than one possible trace may show another one as a rule (*A worker takes the
newest of its tasks next*, below).

Implements StreamLog Formal Specification v0.13.12, as every beta does.

### Added

- **A library module for text, `textkit`** (`include textkit`): split, join, find, replace, cut, trim, lines,
  words, and the numbers of the characters as a list, 14 predicates, each held to its answers in
  `lib/tests/textkit.kl1` and compared with Python on 4,000 random cases. They halve a text before they walk it,
  because `string::code` and `string::slice` count from its front at each call: a walk of one's own along a
  text of a million characters took time with the square of its length. New names only: no program changes.
- **`check` tells every error of the text and of names at once**, in all files of the program, where it
  stopped at the first one before (`docs/syntax.md`, *Diagnostics*). After an error the reading goes on with
  the next item. What may only follow from another error is not told: a declaration that could not be read
  silences what uses it. The command line prints the first 20 errors and says how many more there are; the
  tools of `streamlog mcp` return all. Tested by breaking the accepted programs of this repository at random:
  in 125,441 broken items and 39,435 misspelt words every error stood in a broken place, and every item broken
  by a stray token had one. The programs accepted are the same.
- **`streamlog test` looks for rare deadlocks itself.** When the runs of a file pass, the reference machine
  explores its other runs, up to 5,000 states (`--explore <n>`, 0 for none), and the file fails if one of them
  shows a trace that is not allowed, a deadlock among them, or never ends; a deadlock comes with a shortest way
  to it. The line of a file that passes says whether every run was explored. No file of this repository
  fails by it; most take less than a second longer.
- **`streamlog explain` answers queries with relation arguments**: `explain agent.kl1 'refusal({pair("alice",
  "ops")}, "alice", "db", R)'` was refused, because a derivation could not name the set. Each relation
  instance (§3.6) is now derived as a predicate of its own, and shown with its sets.
- **A grant for a single file**: `--allow-read notes.txt` and `--allow-write out.txt` grant that file and nothing
  beside it. They were refused, since a grant was a directory. A file to write need not exist yet.
- **Tests for programs that use the clock, files or the network.** Lines `% host-…:` in a program file say
  what its host is in `streamlog test`: the clock, arguments, variables, the seed, files before and after the
  run, clients of its listeners and servers it connects to (`docs/syntax.md`, *The host of a test*). The clock
  goes to the next timer when everything waits, so a limit of an hour is tested at once. The exploration
  follows the host too. Before, the replies had to be written out as input lines, and a server could not be
  tested this way at all. A test holds the described host to what real files and a real client answer.
  `examples/workflow.kl1`, `examples/kv-server.kl1` and the analysis server have such lines now. A file without
  them behaves as before.
- **Proofs: Theorems 4 and 5 and Corollary 1.1 on the hypotheses of §4 alone**, and the extension of a
  predicate is reached after finitely many rounds. The hypotheses that stood in for these steps are gone. The Lean
  build has 222 jobs and 9,109 constants (4,501 theorems), on the three standard axioms only. What remains
  open is named in `proofs/README.md`.

### Faster

Most of the optimizations of the beta period (ROADMAP, *The beta period*). The times are from runs beside other work, old
and new in turn: hints, until the timed runs on each machine. Counts are instructions on one worker of an M4 Max, the
same input and output; they are no times.

- **What a round of a bulk evaluation derives is merged into the relation**, which was sorted anew after every round
  before. `merge` is a primitive of the device contract now (`docs/device-abi.md`); `cores` has one of its own, and
  finds the rows a relation already has by walking along it. The largest closure of the benchmark on `cores`
  (5,000 nodes, 13,000 edges, 20.4 million rows) needs 153 G instructions instead of 247 G on 16 threads.
  And the relation is held in a few tables, each at least eight times as long as the next, so that
  what is held is not copied in every round: a closure of 101 million rows in 284 rounds peaks at 12 GiB instead of 26
  and takes a quarter less CPU time, on the `cores` of an M4 Max.
- **`metal`, `opencl` and `cuda` sort, add up and merge by better algorithms**, from the same one source: a stable sort
  digit by digit in place of a sorting network (which took some 280 passes for ten million rows), prefix sums over
  blocks in place of 23 rounds of doubling, and a merge of their own. The kernels of a primitive are handed
  to the GPU together and waited for once. Their results are what they were, bit for bit.
- **`xpu` knows what work costs on each device by its size**, measured when there is enough work for a GPU and corrected by
  the times of the program's own work. A large closure moves to the GPU, and back, between its rounds when that pays: on
  a Threadripper with an RTX 4090, both in use by others, a closure of 5.1 million rows took 0.4 s instead of 0.9 to 1.0. A
  small program no longer waits until the GPUs are opened and measured. OpenCL is a member only for a GPU that no
  other member has.
- **`cores` uses the memory of its buffers again** instead of taking it from the system for every step, and gives it back when
  an evaluation or a batch ends. Steps are cut by the work they do, so that short ones no longer wake every thread, and
  on Linux the threads that turn a large result into terms ask for their memory at once. On a Threadripper with 128
  threads, in use by others, a closure of 5.1 million rows took 0.50 s instead of 1.07, and one of 20.4 million on 64 threads 1.7
  instead of 4.3. With the codes (next entry) and large pages for large buffers, for which Linux is asked now, the same
  closures take 0.27 and 0.6 s, the second 0.8 on 16 threads. And as many threads work at a step as it is worth
  waking: on 128, half the CPU time for the same result in the same time.
- **What a bulk evaluation computes stays in codes until a task reads it.** The extensions of the load were turned into terms,
  coded again for the device and once more for the CPU, and every answer of a batch was turned into terms by one
  thread. Now the engine of the batches takes the codes of the evaluation, and each task reads the constants of its own
  answer. `tabled all` finds the rows that have the constants of its question by binary search in their codes, where it
  tried every row of the relation. A program of 2,500 questions about a closure of 5 million rows, on a Threadripper in use by
  others: under `--device cores` 0.4 s instead of 6.8, `cuda` 0.6 instead of 6.7, `cpu` 5.3 instead of 11.4, and with
  `tabled all` 0.8 instead of 7.6, with a sixth to a quarter of the memory.
- **Dense relations: what the host does between the products is a third of what it was**, counting inferences by whole words
  where a matrix is full, finding places in a table instead of by search, and checking the order of the rows a device
  gave without a branch. The rounds of a closure over 4,096 constants (16.8 million pairs) take 0.05 s instead of
  0.16, and the whole of it, with the loading of the relation, 0.62 to 0.64 s instead of 0.76 to 0.77, on the
  `cores` of the same Threadripper.
- **The products of dense relations go from bit to bit and end when a row is full**, on `cores` and in the kernel of the
  GPUs, which tested every bit of a row for each element. **`xpu` gives each product to the device that was the fastest at
  its size**, and tries the others with a product now and then; it gave all of them to the first GPU before. On an M4 Max
  in use by others, the rounds of the closure over 4,096 constants take 0.04 s on `cores` instead of 0.10, 0.08 on
  `metal` instead of 0.18 to 0.25, and 0.05 on `xpu`, which stays on `cores` there, instead of 0.18.
- **A closure goes over from joins to bit matrices between two rounds**, as soon as that is less work. The dense plan
  began after the first round or never, with 256 to 16,384 constants, and only where one pair in 32 was
  there from the start; but the closure of a graph with few arcs often holds a large part of all pairs. Now a
  component begins with joins and goes over when many pairs are derived, with 64 to 65,536 constants; `streamlog
  plan` says after which round. Products of a matrix with few bits are computed on the host, from its bits, and
  touch only rows that have some. The rows, the rounds and the inferences are those of the joins. The closure of
  5.1 million rows named above takes 0.016 s on the `cores` of an M4 Max in use by others instead of 0.26, one of 82 million 0.17
  instead of 2.5, and on `metal` 0.03 instead of 0.48 and 0.29 instead of 3.8. With more constants, or rules of another form,
  the joins remain, and with them the numbers above. `streamlog bench` says where its count of inferences is one
  of matrix products, which do not make them one by one.
- **Large tables are loaded faster.** Files of tables are read, sorted, checked and coded on several threads, and each
  constant is compared once, not once for every cell it stands in. On a Threadripper in use by others, a program with
  three million rows is loaded and evaluated in 1.7 s instead of 37 if they are strings, and in 0.8 s instead of 13 if
  they are integers, with about two thirds of the memory.
- **A relation may have more than 67 million rows on a device**, up to 1.4 billion with two columns: rows times columns, a
  column of zeros among them, is a 32-bit number. Above 67 million a table is made only if the memory limit leaves room
  for it, also on a GPU that shares the machine's memory. Otherwise the relations are computed without the device,
  as before. A request over more rows than a plan takes has a plan of its own instead of ending in an error.
- **The rows of a program's tables are shared** (Rust hosts): `Program::tables` and `Rules::tables` hold
  `streamlog_core::Rows`, an `Arc`. A device may say how much memory it has left (`Device::room`).
- **`streamlog_pim::load_with` takes the evaluation as it is** (Rust hosts): `|rules| streamlog_devices::extensions(name, rules)`, without
  `.map(|e| e.ext)`. `Code::extensions` gives `streamlog_delta::Extensions`, whose relations are `Tuples`: `rows()` makes
  terms of them.
- **Relation instances share what they compute on a device.** Under `--device`, a closure that several questions read is
  computed once, stays on the device as codes for as long as its sets are alive, and is read there by the next question. An evaluation
  gives its buffers back as soon as they are read. An instance is computed outside the lock of what is kept, so that a query of
  another one no longer waits for it. `examples/knowledge/exposure.kl1` with 4,096 hosts and three rounds takes 0.8 s
  on the `cores` of an M4 Max instead of 2.5 and 1.2 GiB at its peak instead of 3.5, and on `metal` 1.2 s instead of 2.4.
- **The conversions of `ane` run on the pool of `cores`** instead of starting threads of their own three times a product.
- **Every worker has a run queue of its own**, and takes from the others when its own is empty. So that the scheduler
  stays fair, a worker also serves another queue first now and then. A task that sends and then waits hands the processor to the one it woke, without waking a thread. The
  table of futures and channels has a lock for each entry instead of one for all, and the count of tasks, from which
  halting is detected, has none. In the examples on 16 workers of an M4 Max, compared in turn while the machine was in
  normal use: the ring 0.18 s instead of 0.70, no longer slower than on one worker, and the tree of 100,000 leaves
  0.16 s instead of 0.51, no longer slower than on four.
- **A worker takes the newest of its tasks next, not the oldest**, and so works a tree of tasks off branch by branch,
  where before all the tasks of one level lived at the same time: a tree of a million tasks takes 35 to 70 MB, which was
  0.5 to 1 GB. The specification asks only that every runnable task has its turn at some time (§5, F2), and it does: the
  oldest comes every 64 turns, those that have used up their quantum take turns among themselves and come every 8 turns
  at least, and inputs every 16. **What you may notice:** a program with more than one possible trace may show another
  one than before as a rule, and a task that has waited long may wait longer while its worker is given new ones all the time.
- **Workers no longer write to the same places in memory for every task**: they take the numbers of tasks, futures and
  channels in blocks, count the tasks that exist and those that can move a few in advance, and keep the count of
  inferences for themselves. With the order above, the tree of a million tasks takes 2.5 G cycles on 16 workers of an
  M4 Max, almost as many as on one (2.0), where it took 15; and on a Threadripper 1.7 s of CPU time on 128 workers
  instead of 34, both machines in use by others.
- **A search gives back the clause bodies it can no longer reach while it runs**, not only when it backtracks or ends: the
  naive reversal of a list of 4,000 elements holds 18 MiB, which was 791. Answers and their order are the same. A search that
  leaves a choice point at every step still keeps its frames, since it may return to them, and one whose lists are long
  and live takes up to a tenth longer. `Config::collect` governs this as well; `None` turns it off.
- **A program that answers many short inputs no longer waits for threads to wake.** The host and the last worker look for
  some microseconds whether something comes before they sleep, only those that sleep are woken, and lines of output that
  follow each other at once are written together. A line is held back for a millisecond at most, and not at all once
  the run computes without showing anything, waits for a timer or needs a line of input that is not there. 300,000 lines
  answered one by one take 0.7 s on an M4 Max in use, instead of 4 to 7.
- **Workers are started when there is work for them**, not all at once: a short run on a machine with 128 threads does not
  start 127 for nothing. If the system refuses a thread, the run goes on with those it has.
- **Integers that fit in 64 bits need no memory of their own, and arithmetic and comparisons on them none at all.**
  Each stood in an allocation, and a call of `int::add` or `ord::lt` made up to five more. Unification looks at terms
  where they are instead of counting a holder at each step, and two names are compared by their place, not letter by
  letter. Larger integers take the general way, as before.
- **A search enters the only clause that can match at once**, without a choice point, and takes a pattern such as
  `[H | T]` apart without a check for the variables that occur in it for the first time; that a term is ground is
  remembered when it is passed on as an argument. In instructions: the naive reverse of 1,000 elements 2.0 G instead of 4.7,
  and the queens 0.55 instead of 0.77, both after the changes below.
- **A worker uses the room of ended tasks, of a loop's last round and of ended searches again**, a little of it and empty,
  instead of asking the allocator for each. What a task held is released when it ends, as before, and a
  waiting task has room of about the size of its frame. With the integers, in instructions: the queens 0.8 G instead of 5.7, the
  ring 1.4 instead of 3.6, the tree of tasks 2.3 instead of 7.8, and the naive reverse 9.2 instead of 12.7.
- **A search that many workers share no longer stops at each other's parts.** As soon as one part more was waiting
  than workers were idle, every worker put its part back on the shared list after each turn and took another, with two
  locks and a call of the system each time. Now a part keeps its worker for 64 turns, a search promises a part before it
  splits one off, so that one idle worker no longer gets a part from everybody, and a task that waits for its parts is
  woken only when it waits. The queens of twelve, compared in turn beside other work: on 128 workers of a Threadripper
  0.5 s instead of 2.4, on 16 of an M4 Max 1.6 s instead of 2.0, with the CPU time of one worker instead of 1.2 times as
  much. `run --counters` counts the steps that other workers take for a search; it left them out.
- **The CPU's evaluation of predicates with relation arguments reads only the rows it needs.** A call that knows the
  values of some columns read every row of the relation; it now reads the range that begins with them, or an index
  that is made at the first such call and grows with the relation. `examples/knowledge/exposure.kl1` with 512 hosts,
  one change, without `--device`: 7 s on an M4 Max, where it had not ended after ten minutes.
- **The rows of a bulk result are made in place**, each with the room it needs; before, every row reserved twice
  that, and one thread put the parts together. With the merge, the closure of 5.1 million rows takes 1.5 GiB at its peak,
  instead of 3.0 GiB on `cores` and 2.5 GiB on `metal` and `opencl`. `cores` packs the columns it sorts into as few bits as their codes need, 64 in most cases.
- **A long chain of tasks, each of which spawns the next, takes linear time again.** Since `0.3.18` a task carried a
  copy of its whole path, one step longer at each spawn: 40,000 tasks took 1.90 G instructions, now 0.49 G,
  and the more tasks the greater the difference. A task shares the path of the one that made it now, equal
  steps are counted, and the name is written out for a report or a record only.
- **The memory limit costs less.** Since `0.3.38` every allocation and release looked at two values of its thread; it
  is one now. The queens need 8 % fewer instructions, the ring 6 %, and the tree of tasks 11 % with both changes.

### Changed

- **A second `host::finish` on a connection is `host::done`**, and a send after a finish always fails with `"connection
  lost"`. Both depended on the system and on whether the other side had finished meanwhile.
- **A file error has the same words on every system.** Writing to a directory was `"permission denied"` under
  Windows and is `"a directory"` everywhere now; `host::list_dir` of a file is `"not a directory"`, and a path
  that goes on behind a file `"not found"`. Those two showed the system's own message.
- **`streamlog test` stops after a first run that takes all its steps** and says so. It went on to the parallel
  runtime, where a program that never ends hung the test.
- **A search that goes along a long list while an older alternative is open is no longer quadratic** (parallel
  runtime). The occurs check remembers which terms it found ground, but it forgot every one that was older
  than the newest open alternative, and read the rest of the list anew at each element. It remembers them
  now and takes the mark back when the search goes back behind it. Found with `textkit::lines` on a million
  characters. No answer changes.
- **The compatibility corpus has 588 programs**: `textkit`'s tests and two programs that talk to the host are new. The
  585 of the first beta are as they were.

### Fixed

- **`streamlog plan` and `run --bulk-report` count the whole time of a round.** They left out the time for adding the new
  rows to the relation, which with many rounds is half of the evaluation or more.
- **Rust 1.85 is enough to build StreamLog, as the README says.** Since `0.1.0` the sources used conditions that only Rust 1.88
  has, so that with 1.85 to 1.87, which some Linux distributions ship, no version up to `1.0.0-beta.2` can be built.
  CI builds with the oldest promised version from now on.
- **What a program sent still arrives when it lets go of a connection, also to a slow reader.** `docs/syntax.md` says so, but
  the rest was cut off a second after the connection was let go of, and half a second after the end of the program, while the
  other side was still reading. That happened after a `send` that had come back with `host::late`, or that nobody waited for. Now it
  goes on as long as the other side takes something within five seconds, and the program ends when all is sent. A
  run that is told to end (SIGTERM, Ctrl-C) still ends within half a second. The fault is in every version since `0.4.4`.

### Verified

- The release commit on fresh clones. On an Apple M4 Max: 684 tests, 385 conformance cases on the runtime and on `cpu`,
  `rows`, `host`, `cores`, `metal`, `opencl`, `ane` and `xpu`, 375 on the reference machine, and every device check. On Linux
  with an RTX 4090: 682 tests, the cases and the device checks, `cuda` and `opencl` included, loom, and all tests with 2,000
  random programs per property. Under Windows with two RTX 5090: 671 tests, the cases and the device checks, `opencl`, `cuda`
  and `cuda:1` included. The Lean build in continuous integration.
- The packages of the release start and run on macOS, on Linux and Windows on x86-64, and in the browser; the one for Linux
  on ARM is built and has not been tried.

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
