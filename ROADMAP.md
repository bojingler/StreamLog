# Roadmap

This is where StreamLog is going. For what exists today see the status table in
[`README.md`](README.md); for what has changed see [`CHANGELOG.md`](CHANGELOG.md).

The order of work follows §6 of the specification: an executable semantics and checked
proofs of the static layer come before any new language feature. The project ran in three
stages, as ICOT's did; a fourth, planned, puts the whole machine to work. A stage ends at a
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
      two hypotheses: well-typed clause variants, and type preservation of mgus
- [ ] Type preservation and existence of most general unifiers ((A3); `Open.lean`). They
      need a theory of unification that the development does not have: the algorithm, its
      termination, and uniqueness of idempotent mgus up to renaming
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

Planned on 2026-12-08; not started. The runtime already spreads *tasks* over all cores:
sixteen independent tasks on sixteen workers run 9.3 times as many inferences per second
as one. Three kinds of work still run on one core: the search of a single query (`all`,
`once`, `if`), the bulk engine on the `cpu` device (sequential by design, because it is the
oracle), and the evaluation of `ext(p)` when a program is loaded. This stage puts the cores
to work on all three, then lets several devices work at once.

Nothing in it changes the language. Every item is an evaluation strategy that the
specification already permits: the per-query obligation after Theorem 4 (§4.3) for
searches, the backend obligation (§3.6) and the batch record (§5.1) for bulk queries. Every
item is tested against PSI and against `cpu`, as everything before it was.

- [ ] **Measure first.** Profile `streamlog bench` at 1, 4, 8, 12 and 16 workers, with
      performance and efficiency cores told apart, in timed runs. Find what holds the
      top-down engine at 9.3 times on 16 workers (candidates: the shared run queue and
      registry of resources, frames that are not reclaimed within a search, deep copies of
      constructed terms) and where the bulk engine spends its time (known: a primitive is
      several kernel launches, each waited for; the sort is a bitonic network; every round
      of `ext(p)` sorts the whole relation again, where merging two sorted tables would do).
- [ ] **A multicore CPU device, `cores`.** The kernels exist in Rust already: the `host`
      device runs them on the calling thread. `cores` launches each grid over a pool of
      scoped threads, with the standard library only. Where a CPU algorithm beats the
      GPU-style one (a merge or radix sort instead of the bitonic network, a merge join),
      `cores` uses it: the contract fixes results, not algorithms. It must conform like any
      device: `device check cores`, `conform --device cores`, generated programs, and
      injected faults that the tests catch.
- [ ] **`ext(p)` in parallel at load.** Derived predicates that do not depend on each other
      (independent strongly connected components of the dependency graph) are computed at
      the same time; within a component, each round is spread over the device.
- [ ] **Or-parallel `all`.** Idle workers take unexplored branches of a running `all`
      search (splitting the stack at choice points), and the answers are merged into the
      set. The per-query obligation allows any strategy for `all` that stays in the query
      exactly when the reference traversal is infinite and otherwise yields the same set.
      Exploring the whole tree in parallel does both, because the search tree is finitely
      branching and therefore finite exactly when its traversal is. Helper steps count
      against the issuing task's turns, so the fairness requirements F1–F6 still hold.
      `once` and `if` come after, and only speculatively. An answer found in parallel may be
      taken only once everything to its left in depth-first order is exhausted, because the
      obligation demands the depth-first first answer and demands divergence when the
      depth-first search diverges before reaching any answer.
- [ ] **Fair work stealing** for the run queue (moved here from Stage 2), in a form that
      keeps first-in first-out fairness, if the measurements show the shared queue to be
      the bottleneck.
- [ ] **A composite device, `xpu`: every device at once** (below).

**Gate 4.** `cores` and `xpu` are conforming on the development machine. Or-parallel `all`
passes every suite and agrees with PSI on generated programs with 1 to 16 workers. Any new
lock protocol is model-checked with loom. The timed runs are reported as they come out,
including the steps that do not pay.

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
  devices. Small batches go to `cores`, large ones to a GPU, by a crossover measured when
  the device starts: on the M4 Max, Metal beat `cpu` at 5.1 million rows and lost at
  0.8 million.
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

## What comes next

In the order I would take them:

1. **Stage 4**, above: the cores first, then every device at once.
2. **The open proofs** of the proof room above, the unification theory first: it removes
   the one unproved hypothesis of Theorem 1.
3. **CUDA on real hardware**, and OpenCL on a machine that is not a Mac. Until then the
   two are code that compiles.
4. **A device that is not C**: the contract allows one that ports the kernels by hand
   (Vulkan or WebGPU, say) and passes the same tests.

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
