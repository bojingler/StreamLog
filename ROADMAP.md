# Roadmap

This is where StreamLog is going. For what exists today see the status table in
[`README.md`](README.md); for what has changed see [`CHANGELOG.md`](CHANGELOG.md).

The order of work follows §6 of the specification: an executable semantics and checked
proofs of the static layer come before any new language feature. The project runs in three
stages, as ICOT's did. A stage ends at a gate; a gate is a list of tests that pass, not a date.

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
- [ ] Fair work stealing behind the same interface. Not needed for the gate; it waits for
      measurements that show the shared queue to be the bottleneck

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

## What comes next

Nothing here is scheduled. In the order I would take them:

1. **CUDA on real hardware**, and OpenCL on a machine that is not a Mac. Until then the
   two are code that compiles.
2. **The open proofs** of the proof room above, the unification theory first: it removes
   the one unproved hypothesis of Theorem 1.
3. **Speed, with measurements first.** The devices were built to be right and are not
   tuned. Known costs: a primitive is several kernel launches, each waited for; the sort
   is a bitonic network; every round of `ext(p)` sorts the whole relation again, where a
   merge of two sorted tables would do. In the pure
   engine, frames are not reclaimed within one search, and the children of a constructed
   term are copied deeply. In the runtime, all workers share one run queue and one
   registry of resources.
4. **Fair work stealing** behind the scheduler's interface, if measurements show the
   shared queue to be the bottleneck.
5. **A device that is not C**: the contract allows one that ports the kernels by hand
   (Vulkan or WebGPU, say) and passes the same tests.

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
