# Roadmap

This is where StreamLog is going. For what exists today see the status table in
[`README.md`](README.md); for what has changed see [`CHANGELOG.md`](CHANGELOG.md).

The order of work follows §6 of the specification: an executable semantics and checked
proofs of the static layer come before any new language feature. The project ran in three
stages, as ICOT's did; a fourth puts the whole machine to work. A stage ends at a
gate; a gate is a list of tests that pass, not a date.

## Stage 1 — PSI: the language as a checked, executable object

The reference machine executes the rules of §3 one at a time and checks configuration typing
after every transition. Its job is to test the specification, whose verdicts and traces are
derived by hand.

- [x] Core, formal front-end, checker (N1–N12)
- [x] Reference machine, validator, exhaustive exploration
- [x] Behavioural controls B1–B9 and spawn cases S1–S7 on the reference machine
- [x] Controlled harness and backend cases G1–G19 for each query operator (§5.1)
- [x] Mutation tests of the validator (it must reject the ill-typed states of §4.1 and §4.5)
- [x] The theorems of §4 as properties over generated well-typed programs: preservation,
      progress, single assignment and unique ownership, `all` against `tabled all`,
      determinism of the traversal, `ext` against the least model
- [x] Command line: `streamlog check`, `streamlog ref run`, the exit statuses of §5
- [x] KL1-flavoured front-end that desugars to the same core
- [x] `docs/syntax.md`: both grammars and the host interface of environment channels

**Gate 1.** Every N, B, G and S case passes on PSI, and the property runs report no validator
violation. A disagreement with a verdict of the specification is a finding: it is reported
and recorded in `spec/ERRATA.md`, not patched in code.

Passed on 2026-12-08. No disagreement was found, so there is no `spec/ERRATA.md`.

Carried into Stage 2 from this gate:

- The single-run harness on PSI picks tasks at random, which is not a scheduler with
  bounded bypass, so it does not run S6a and S6b; they pass under round-robin. PIM's
  scheduler must pass them as written.
- PSI evaluates a query when its task is committed and forms no batches. The batch shapes
  and the batch record of §5.1 are first tested in Stage 3.

## The proof room — Lean 4, alongside Stages 1 and 2

The specification asks for the static substitution layer first (§6, item 8), because nearly
every correction to it was found there.

- [x] Definitions: syntax, contexts, admissible substitutions, realizations
- [x] The static regression cases of §4.5 as checked examples, before any proof
- [x] Facts F1–F7 and U1–U3; Lemmas 1, 2, 2ₚ, 3, 4(i), 4(ii), 4(iv), 9
- [x] The dynamic regression cases of §4.5 as checked examples
- [x] Lemma 4(iii), Lemma 5(a) to (e1), and Theorem 1 (preservation) for every rule, under
      one hypothesis: well-typed clause variants (`Program.Ok`)
- [x] Type preservation and existence of most general unifiers ((A3); `Unify.lean`):
      existence by the Martelli–Montanari steps written as an induction, type preservation
      as an invariant of the mgu it builds, carried over to every mgu without uniqueness up
      to renaming. `Open.lean` states nothing any more
- [ ] Invariance of typing under renaming of a task, so that Theorem 1 speaks about the
      identified tasks of the specification and not about tasks as written; with it,
      "a variant of a well-typed clause is well-typed" becomes a lemma
- [ ] Lemma 6(a) and (c), the step-for-step part of 6(b), Lemma 8 (I2) and (I3), Lemma
      5(e3). They need variant equivalence on raw goals and the ordered search tree
- [ ] Not yet in scope: Lemma 7, Corollary 1.1, Theorems 2 to 5

The map from §4 to the proofs, with every hypothesis the mechanization made explicit, is
[`proofs/README.md`](proofs/README.md).

## Stage 2 — PIM: the parallel runtime

- [x] Tasks as resumable interpreter states with task-local bindings
- [x] Pure engine: depth-first, occurs check, choice points in canonical order
- [x] A scheduler that is fair by construction (F1–F3 of §5), with one shared first-in
      first-out run queue
- [x] Wake protocol for futures and channels (F4–F6), model-checked with loom
- [x] Halting: completed, deadlocked, quiescent; exit statuses; the deadlock diagnostic
- [x] Host interface for environment channels: `streamlog run` and the embedding interface
- [x] Test mode for both harnesses; `tabled all` on the CPU
- [x] `streamlog conform`: every case of the specification on either machine
- [ ] Fair work stealing behind the same interface. Not needed for the gate; moved to Stage 4

**Gate 2.** B, S and G (for `all` and `tabled all`) pass on PIM with 1 to 16 workers, and
generated programs agree with PSI.

Passed on 2026-12-08, with `@gpu all` evaluated on the CPU. Again no result disagrees with
the specification. The record is in the changelog.

Carried into Stage 3 from this gate:

- PIM evaluates `@gpu all` on the CPU when its task is committed, as it does `tabled all`,
  and forms no batches. The batch shapes and the batch record of §5.1 are still untested.
- The suites of the specification do not pin down everything the contract of §5 asks for:
  five of twenty faults injected into the runtime passed them. `conformance/contract/`
  (C1–C12) closes those; a device backend gets the same treatment.

## Stage 3 — Delta: bulk queries on devices

- [x] Batcher: staging, flush by size, timeout or idleness, commit, batch record (§5)
- [x] Device layer (`docs/device-abi.md`): relational primitives over dictionary-encoded columns
- [x] Devices `cpu` (the oracle), `metal`, `opencl`; kernels in one C source for all
- [ ] Device `cuda`: written, **never executed**. To verify it on a machine with an NVIDIA
      GPU: `streamlog device check cuda`, `streamlog conform --device cuda`, and
      `cargo test -p streamlog-devices`
- [x] Device conformance: primitives against `cpu`, G1–G19 in shared and separate batches,
      S7, generated eligible programs; the tests tested by injected faults
- [x] Evaluation of `ext(p)` on the device; benchmarks in LIPS (`streamlog bench`)

**Gate 3.** A device is called conforming only after it has passed on real hardware. CUDA
cannot be verified on the development machine and stays "unverified" until it has been run
on an NVIDIA GPU.

Passed on 2026-12-08 for `cpu`, `metal` and `opencl`, on an Apple M4 Max. OpenCL was still
shipped by the system and passed; it has not been run on any other system. `cuda` is
unverified. No result disagrees with the specification. The record is in the changelog.

Both items carried from Gate 2 are closed. The batch shapes and the batch record are
tested, and the device backend got the treatment the runtime got: sixteen faults injected
into a device and three engines that misroute a batch, all caught.

## Stage 4 — The whole machine: every core, every device

Planned on 2026-12-08, and passed its gate the same day (below). The runtime already spread *tasks* over all cores:
sixteen independent tasks on sixteen workers ran 9.3 times as many inferences per second
as one when the stage was planned (10.5 to 11.3 times in the timed runs since a change to
the run queue). Three kinds of work still ran on one core: the search of a single query (`all`,
`once`, `if`), the bulk engine on the `cpu` device (sequential by design, because it is the
oracle), and the evaluation of `ext(p)` when a program is loaded. This stage puts the cores
to work on all three, then lets several devices work at once. All three are done: the
device `cores`, `ext(p)` at load by components, on `cores`, and the search of a single
query, `all` and then `once` and `if`, whose first answer must be the depth-first one.
Several devices at once, `xpu`, is built, conforming and timed: batches and the components
of `ext(p)` are spread over the devices by their measured speed, and on the development
machine, whose GPU is many times slower than its cores, that makes it exactly `cores`.

Nothing in it changes the language. Every item is an evaluation strategy that the
specification already permits: the per-query obligation after Theorem 4 (§4.3) for
searches, the backend obligation (§3.6) and the batch record (§5.1) for bulk queries. Every
item is tested against PSI and against `cpu`, as everything before it was.

- [x] **Measure first.** Done for the top-down engine and or-parallel search on
      2026-12-08 (the item above, and the or-parallel item below); the bulk engine's own
      profile is still to come. Profile `streamlog bench` at 1, 4, 8, 12 and 16 workers, with
      performance and efficiency cores told apart, in timed runs. Find what holds the
      top-down engine at 9.3 times on 16 workers (candidates: the shared run queue and
      registry of resources, frames that are not reclaimed within a search, deep copies of
      constructed terms) and where the bulk engine spends its time (known: a primitive is
      several kernel launches, each waited for; the sort is a bitonic network; every round
      of `ext(p)` sorts the whole relation again, where merging two sorted tables would do).
      *The curve is measured* (timed run of 2026-12-08 12:55): 3.9, 6.9, 8.5 and 8.9 times
      one worker at 4, 8, 12 and 16 workers. *A first profile* (informal, sixteen workers,
      on a busy machine) had about a fifth of the workers' samples waiting for the lock of
      the run queue, so the queue is now taken less often (see the work-stealing item
      below). *On a silent machine* (15:23, README "Speed"): 3.8, 7.5, 10.7 and 11.3 times
      one worker; a task slows down by a tenth up to twelve workers, as many as there are
      performance cores, and by two fifths on sixteen, so the efficiency cores explain the
      rest. The profile of sixteen workers in that slot shows no waits for the queue's
      lock; the occurs check of unification is the largest single cost, a quarter of all
      samples (three fifths on one worker, in the first profile): the next cost for the
      engine itself (the occurs-check item below, done).
- [x] **A multicore CPU device, `cores`.** Done on 2026-12-08, and conforming on the
      development machine. It does not launch the GPU kernels: every primitive is cut into
      parts on scoped threads (standard library only), with CPU algorithms where they beat
      the GPU-style ones: a merge sort of packed keys instead of the bitonic network, binary
      search in a table sorted once. The contract fixes results, not algorithms. It passed
      `device check cores`, `conform --device cores` and the generated programs, and its
      own test caught six faults injected at the boundaries between parts. In the timed
      run it computed `ext(path)` 5.4 times as fast as `cpu` on 5.1 million rows and 3.8
      times as fast as Metal, the fastest device on this machine at both sizes measured.
- [x] **`ext(p)` in parallel at load.** Done on 2026-12-08. Derived predicates that do not
      depend on each other (independent strongly connected components of the dependency
      graph) are computed at the same time, each component after those it reads; within a
      component, each round is spread over the device. `streamlog run` now computes
      `ext(p)` at load on `cores` unless `--device` names another device, where it used
      the evaluation over terms on one core. Rounds and inferences are now counted per
      component. Not yet timed: the benchmark has one component, and loading is not in it.
- [x] **Or-parallel `all`.** Done on 2026-12-08. Idle workers take
      unexplored branches of a running `all` search (the oldest choice points, each with a
      copy of the bindings as they were there), and the answers are merged into the set.
      The per-query obligation allows any strategy for `all` that stays in the query
      exactly when the reference traversal is infinite and otherwise yields the same set.
      Exploring the whole tree in parallel does both, because the search tree is finitely
      branching and therefore finite exactly when its traversal is. Fairness: a worker
      takes a part only when no task is waiting for it, and the issuing task stays an
      ordinary task that searches its leftover parts in its own turns, so F1–F6 hold as
      before. *Timed* on a silent machine (README "Speed", 2026-12-08 15:23): one query
      over 1,024 leaves ran 3.8, 6.1, 7.4 and 7.2 times as fast as on one worker with 4, 8,
      12 and 16 workers, against 3.8, 7.5, 10.7 and 11.3 for independent tasks. (A first
      timed run, which seemed to flatten beyond eight workers, was spoiled by stray
      processes: CHANGELOG, *Measured*.) *Profiled* in the same slot, sixteen workers: the
      hand-over costs waits for the lock of the query's record, which every part takes
      at every turn (`help`: the check for a fault at its start, the answers and the count
      at its end), waits for the run queue's list of parts, and a copy of the bindings for
      each of 6,181 parts.
      - [x] **Cheaper parts**, done on 2026-12-08: a part that has used its quantum goes on
        under its worker without a lock while nothing else wants the worker; the fault is
        read from a flag; a part keeps its answers until it is exhausted. *Timed* on a
        silent machine (15:56): 8.3 times one worker on twelve workers, where it was 7.4;
        side by side with the build before, a tenth less time. The profile now shows no
        waits for the record's lock.
      - [x] **Fewer trips through the list**, done on 2026-12-08: a part that has to
        yield takes the next work under the same lock, as a task does (`requeue_job`), and
        an owner that waits is answered by one part, which hands it a part of its own tree
        (or itself, if it has no choice point left) directly; the owner keeps that part
        across its turns. *Timed* on a silent machine (16:28): sixteen workers 13 % less
        time than the build before, in alternating runs; on eight and twelve workers
        within the drift of the slot. One query then ran 9.0 times as fast on sixteen
        workers as on one. Lock waits are down to 5 % of a profile's samples; the occurs check
        has 40 %.
      - [x] **No parts that only fail**, done on 2026-12-08 with `once` and `if` (below):
        the engine does not try a clause whose first equation the argument contradicts,
        so a choice point whose alternatives can only fail that way no longer exists, and
        is never handed over. *Timed* on a silent machine (18:08): one query over 256
        leaves on sixteen workers 0.103 s with 91 parts, against 0.182 s and 0.184 s with
        5,695 and 5,389 parts for the build before, in alternating runs; over 1,024 leaves
        11.2 times as fast on sixteen workers as on one, as much as independent tasks gain.
      The model check, the suites and the differential runs as for the hand-over itself;
      then timed against these numbers.
- [x] **`once` and `if` in parallel**, speculatively. Done on 2026-12-08, as planned.
      The obligation demands the depth-first first answer, and divergence when the
      depth-first search diverges before reaching any answer, so an answer found in
      parallel is taken only once everything to its left in depth-first order is
      exhausted.
      - *Hand-over* as for `all`: when workers wait, the search hands its oldest untried
        alternatives to a part with a copy of the bindings.
      - *Order.* The parts of one query are kept in depth-first order. A part split off
        from part P holds what lies right of P's remaining tree and left of whatever
        followed P, so it goes right after P; the task's own part is always the leftmost.
      - *Answers are held.* A part that finds an answer stops there and keeps its store.
        The leftmost part that is not exhausted decides: when it holds an answer, that is
        the depth-first first answer; the parts to its right are cancelled (each dropped
        at its next turn), and the task takes the bindings of the query's variables from
        that part's store. When every part is exhausted without an answer, `once` fails
        and `if` takes its `else` branch, as before.
      - *Divergence is kept.* While the leftmost open part neither ends nor answers, the
        query is not decided, whatever the parts to its right have found.
      - *Fairness and cost* as for `all`: only workers that would otherwise wait take
        parts, so the work wasted to the right of the answer costs no task a turn.
      *Tested* as planned (CHANGELOG): generated `once` and `if` queries against PSI with
      four workers and turns of one step, the infinite left branch on sixteen workers,
      answers on both sides, a left branch that fails late, and a loom model; three of
      the planned faults, and the bindings not taken, were caught. It showed a cost the
      plan did not foresee: the top-down benchmark runs its loop by `if`, and its
      deterministic searches were split into useless parts whenever a worker was idle,
      until the engine stopped leaving choice points behind that can only fail (the
      item above). *Timed* on a silent machine (README "Speed", 2026-12-08 18:08): `once`
      over 1,024 leaves with its answer at the last leaf ran 3.9, 7.4, 10.4 and 10.9 times
      as fast as on one worker with 4, 8, 12 and 16 workers, against 3.9, 7.6, 10.2 and
      11.2 for `all` over the same tree; the top-down part hands over no part and runs
      as fast as before on sixteen workers, and 4 % faster on one.
- [x] **The cost of the occurs check.** Done on 2026-12-08. The check stays exact (§1.7
      requires it), but it no longer looks inside a term known to be ground: a cell bound
      to a ground term is marked, and later checks stop there. Before, binding a variable
      to a list walked the list to its end, so the naive reverse cost a cube of the length;
      the check had 48 % of a profile of sixteen workers. A mark set with a binding is
      undone with it; a mark set later is set only on a cell that backtracking removes.
      *Tested* by programs that must fail at once by the check, one of them after
      backtracking under a choice point, and by three injected faults, which only these
      tests caught (in a well-moded program a missed check changes termination, not an
      answer). *Timed* on a silent machine (README "Speed", 2026-12-08 19:33): one worker
      7.95 M LIPS, 2.35 times the build before; sixteen workers 83.34 M; the check is down
      to 4 % of the profile, and reading the store, at 21 %, is now the largest cost. A
      single query gains less from the workers than before (8.7 times one worker on
      sixteen, against 11.2), since every step is cheaper and the hand-over is not, but it
      takes about half the time.
- [ ] **Fair work stealing** for the run queue (moved here from Stage 2), in a form that
      keeps first-in first-out fairness, if the measurements show the shared queue to be
      the bottleneck. A profile on a busy machine suggested it was, and a smaller step came
      first: a worker whose task has used up its quantum goes on with it, without the lock,
      when no task is waiting, and otherwise puts it back and takes the head under one
      lock. On a silent machine (2026-12-08 15:23) sixteen workers then ran 37.32 M LIPS
      against 28.14 M before it, and the profile of sixteen workers shows no waits for the
      lock of the queue. A task slows down by a tenth up to twelve workers and the four
      efficiency cores add little: the shared queue is no longer the limit, so stealing is
      not called for. The two builds side by side in one silent slot (15:56) confirmed
      that the gain is the change's: 13 to 14 % of the time of sixteen tasks. Not needed for
      Gate 4, and left open; a later profile (19:33) still shows no waits for the queue's
      lock.
- [x] **A composite device, `xpu`: every device at once** (below). Done on 2026-12-08:
      `xpu` exists and is conforming on the development machine, members `cores`, `metal`
      and `opencl`. It routes whole batches, and the batch record names the member; at
      load, the components of `ext(p)` that can run at the same time go to the members in
      turn. The benchmark has both workloads now (`--closures`, and the part *batches*).
      An informal run on 2026-12-08 (not a measurement) showed the placement in turn to
      lose: three independent closures took 1.45 s on `xpu` and 0.10 s on `cores`, and
      batches 0.09 s against 0.04 s, because every second or third piece of work went to a
      GPU many times slower than `cores` here. *Placement by speed* replaced it the same
      day: each member's speed is measured once per process (about 1 s; Metal 0.006 and
      OpenCL 0.005 of `cores` on the small closure it times), and work goes where it would
      be finished first. Informally, `xpu` then ran as fast as `cores` (0.068 s against
      0.070 s, and 0.029 s against 0.034 s): on this machine it gives the GPUs nothing.
      *Timed* on a silent machine (2026-12-08 15:23, README "Speed"): three independent
      closures 0.211 s on `xpu` and on `cores`, 64 batches in flight 0.139 s against
      0.141 s. It is `cores` here, so it is not the default; it can only differ on a
      machine whose GPU comes near the CPU's cores. Left for such a machine: a cost model
      per member fitted at two sizes (a fixed cost per launch and a cost per row), since
      the calibration at one small size understates a GPU on large relations.

**The order from here** (2026-12-08, revised after `once` and `if`): placement by speed
in `xpu` and its timed comparison with `cores` (done: equal here, so `xpu` is not the
default), a profile of sixteen workers (done, README "Speed"), cheaper parts for
or-parallel search with fewer trips through the run queue's list (done, timed: 9.0 times
one worker on sixteen workers, where it was 7.2), and `once` and `if` in parallel (done,
with the clause guards: 11.2 times one worker for `all` and 10.9 for `once`), and the
cost of the occurs check (done: one worker 2.35 times as fast). That completes the order.
What the profile shows next: reading the store (21 % of the samples), and the hand-over
of parts, which now limits a single query to about the performance cores. Neither is
scheduled; Gate 4 comes first.

**Gate 4, passed on 2026-12-08** (CHANGELOG, *Results of the whole machine*). `cores` and
`xpu` are conforming on the development machine. Or-parallel `all` passes every suite and
agrees with PSI on generated programs with 1 to 16 workers, and so do `once` and `if`. Any
new lock protocol is model-checked with loom: the hand-over of parts and the decision of
`once`, in three of the ten programs. The timed runs are reported as they came out,
including the steps that did not pay.

### `xpu`: a device, not an annotation

Combining every resource of the machine for bulk queries is feasible and worth doing, but
as a device chosen when the program is run, `streamlog run prog.sl --device xpu`, and not
as a new keyword `@xpu all`:

- `@gpu` changes no result (§4.3, Theorem 4(a)). It marks a query as a bulk query, and
  where that query runs is already decided when the program is run (`--device`). An `@xpu`
  keyword would mean exactly what `@gpu` means, and naming hardware in the source makes
  programs no more portable.
- A keyword is a change to the language, which this project makes only after the
  specification has changed (§6). If anything is proposed for v0.9, it is a neutral
  spelling of the one bulk annotation, not a second one.

The design of `xpu`:

- It routes **whole batches**. The batch record of §5.1 names one device per physical
  evaluation, and a shared batch must be one evaluation, so a batch is never split across
  devices. *Planned* was a crossover by size, small batches to `cores` and large ones to a
  GPU. *Built*, after the timed run of 2026-12-08 found `cores` faster than Metal at both
  sizes measured (3.8 and 8.1 times): each member's speed is measured once per process on a
  small closure, and a batch goes to the member where it would be finished first, counting
  the requests in flight. A placement in turn was tried first and lost to `cores` alone
  (informal run). The calibration at one small size understates the GPUs on large
  relations; a model with a fixed cost per launch and a cost per row, fitted at two sizes,
  would not, and comes if a machine shows a GPU worth it.
- It keeps several batches in flight at once, on different devices.
- At load, it computes independent components of `ext(p)` on different devices. Splitting
  a single large join between devices comes later, and only if it pays.
- It is exact by construction: every member is a conforming device, so no result depends
  on the route. It is tested as a device, and also with forced routes (every batch to each
  member in turn) and with a fault injected into one member.
- On Apple silicon the CPU and the GPU share memory. Buffers shared without copies (Metal's
  shared storage mode) would make moving work between them cheap; today every batch is
  copied to the device and back.

What to expect: `xpu` gains on workloads with many batches or several independent
predicates. A single small query gains nothing. It does not become the default until timed
runs show it beating the best single device on real programs.

## Versions

- **Alpha, `0.x.y`.** An alpha release is `0.x.0`; the first is `0.1.0`. Between two
  releases, `y` counts the pushes to the main branch: it names a state of the repository,
  and it is not released. An alpha release promises that what the tools accept is sound as
  far as we know, and that a build can be named. It does not promise that the language
  stays as it is.
- **Beta, `1.0.0-beta.1` or similar.** The language is closed and sound: a program that is
  accepted keeps its meaning from then on.

Until `0.1.0` is out, the version is `0.1.0-dev`.

## Alpha 0.1.0

What the tools accept is sound as far as we know, and a build can be named.

Sound as far as we know:

- [x] **No crash on any input.** Every walk over a term built at run time works without
  recursion, so a term is as deep as memory allows; the parsers refuse a program that nests
  more than a fixed number of levels, with a diagnostic, and the passes over a program run
  on a stack that holds that many; running out of a resource is a resource stop with a
  message, memory included (`--max-memory`, a counting allocator).
- [x] **Random edits of the conformance programs** in the test suite: every edit is refused
  with a diagnostic or accepted, and an accepted one runs on both machines, with the
  validator on the reference machine and the per-run criterion on the runtime.
- [x] **(A3) proved in Lean**: the unification theory, so that `Open.mguTyped` and
  `Open.mguExists` become theorems and Theorem 1 holds without hypotheses about unifiers.
- [x] **CUDA off by default**: it opens only in a build with the feature `cuda`, until it has
  passed on NVIDIA hardware.
- [x] **Two test gaps of Stage 4 closed**: a test in which tasks fill every worker while the
  owner of an `if` holds the part that never ends (it fails when the owner runs only the
  part it kept), and a written argument in `store.rs` that marking a term holding a write
  capability as ground would change nothing, so that no test can tell the two apart.
- [x] **The platform stated**: verified on macOS on Apple silicon only.

A build that can be named:

- [x] **`streamlog --version`**: the version, alpha or beta, the commit, the specification,
  the devices built in.
- [ ] **The version set** to `0.1.0` in the workspace and the two plugin manifests, the
  changelog's `Unreleased` closed as `0.1.0` with the date, README and ROADMAP in step.
- [ ] **A clean build** of the release commit from a fresh clone, with every step of the
  verification, the heavy property runs included.
- [ ] **A local tag `v0.1.0`.** Pushing it waits for the owner of the repository.

Before the repository becomes public with 0.1.0:

- [x] `THIRD-PARTY-NOTICES.txt` and `SECURITY.md`.
- [ ] The privacy scan over the whole history, not only the files of the last commit.

## What comes next

After Alpha 0.1.0, in the order I would take them:

1. **The open proofs** of the proof room above that remain.
2. **CUDA on real hardware**, and OpenCL on a machine that is not a Mac. Until then the
   two are code that compiles.
3. **A device that is not C**: the contract allows one that ports the kernels by hand
   (Vulkan or WebGPU, say) and passes the same tests.
4. **The engine's next costs**, if speed is wanted before the above: reading the store
   (21 % of the latest profile of sixteen workers), and the hand-over of parts, which now
   keeps a single query at about the gain of the performance cores.

Standing work, at every change: the Claude Code skills for application developers
(`.claude/skills/`) follow the language, the command line, the devices and the host API,
and their test keeps every program in them honest. The plugin that carries them is
published with Alpha 0.1.0, when the repository becomes public, and not before.

Known limit for developers: the reference machine (`ref run`) slows down sharply as a
search grows. With validation, a left-recursive `all` took 5 s for 1,000 steps and 142 s
for 3,000. It is meant for small programs; the skills say so.

## The horizon — after v0.8

The specification lists eleven open issues for v0.9 in §6. Item 8, mechanization, is the
subject of Stage 1 and the proof room. The others wait for it by the specification's own
priority rule, and none is scheduled:

1. Channels: deadlock-freedom by typing (1a) and starvation-freedom by scheduling (1b)
2. Channel failure semantics
3. Richer modes: partial data structures, alias tracking, non-ground messages
4. A mutable fact store with snapshot semantics for `@gpu all`
5. Negation and aggregation in the pure fragment
6. A fair, complete search strategy
7. Capability transfer over channels
9. Names across the environment boundary
10. Cost model, GPU unification for constructed terms, distributed extension
11. A streaming query form

Arithmetic and comparison are in neither the language nor that list: `member` is the only
built-in, so integers appear only as literals. Language extensions are proposed against the
specification first and implemented after it has changed.
