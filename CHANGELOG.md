# Changelog

All notable changes to the StreamLog implementation are recorded here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and the implementation follows
[Semantic Versioning](https://semver.org/spec/v2.0.0.html).

Implementation versions are separate from the version of the specification. Each entry names
the specification version it implements. The specification keeps its own change history in
`spec/foundation_specification.md`.

## [Unreleased]

Implements StreamLog Formal Specification v0.8. Stage 1 (the reference machine), Stage 2
(the parallel runtime) and Stage 3 (the bulk engine and its devices) have passed their
gates on the development machine: every N, B, G and S case of the specification passes on
both machines, with bulk queries on the CPU, through Metal and through OpenCL; the property
runs report no violation of configuration typing; the runs of the parallel runtime are
executions of the reference machine; and no result disagrees with a verdict or a trace of
the specification. The CUDA device is written and unverified: it has never been executed.
The Lean proofs of the static layer are complete; of the dynamic layer, preservation
(Theorem 1) is proved under two stated hypotheses, one of which is not proved.

### Added

- Project documents: README, this changelog, ROADMAP, MIT license.
- Claude Code skills for developers of StreamLog applications, in `.claude/skills/`:
  `streamlog-programming` (the language in both syntaxes, idioms, the checker's
  rejections and their fixes), `streamlog-run-and-test` (the command line, exit statuses,
  diagnostics, debugging, and the script `sl-expect`, which runs a program on both machines
  against the traces stated in its `% events:` lines), `streamlog-bulk-queries` (the query
  forms, GPU eligibility, devices, batching) and `streamlog-embedding` (the Rust host API
  and the line protocol over pipes). The repository is a plugin marketplace
  (`.claude-plugin/marketplace.json`) whose plugin `streamlog` holds the same skills.
  The test `crates/streamlog/tests/skills.rs` checks every program in them, runs those with
  stated traces through `sl-expect` on both machines, checks that the rejected examples
  are rejected with the stated message, and tests `sl-expect` itself. The host program of
  `streamlog-embedding` is the example `embedding` of the `streamlog` crate.
- `streamlog-core`: terms, types, processes and goals; the canonical order `≺` and canonical
  set values; most general unifiers with occurs check; substitution; fresh variants of
  clauses; sequential composition of a procedure body with its continuation.
- `streamlog-syntax`: two front-ends into one core.
  - The formal syntax follows the notation of the specification, and every symbol has an
    ASCII spelling.
  - The KL1-flavoured syntax has capitalised variables, `,` for sequencing, and implicit
    `∃` binders whose types are inferred from the signatures. It adds no semantics.
  - Printers for the formal syntax (Unicode and ASCII) and the KL1-flavoured syntax. The
    three examples of the specification print in each and read back as the same programs.
- `streamlog-check`: well-formedness (§1.6), name-free and external types (§1.2), the typing
  rules of §2 with the linear context inferred, and GPU eligibility (§3.6). The regression
  cases N1–N12 of §2.6 have the verdicts the specification gives, each for the stated reason.
- `streamlog-psi`: the reference machine. One arm per rule of §3.3–§3.6; pure search on an
  explicit stack; `ext(p)` by iteration of the immediate-consequence operator, with a second
  evaluator that follows the definition literally; round-robin and seeded random schedulers;
  a validator for configuration typing (§4.1) with witnessed search statuses; exhaustive
  exploration of interleavings against a script; test mode for both harnesses; the deadlock
  and interruption reports.
- `streamlog-harness`: scripts of both harnesses; the controlled harness of §5.1 (commands,
  notifications, the default script, script errors) and the single-run form of the
  uncontrolled harness of §5.2, both written against a trait that a machine implements.
- `streamlog-gen`: generators, from a seed, of well-typed concurrent programs and of
  programs of the GPU-eligible fragment.
- `streamlog-pim`: the parallel runtime, after the implementation contract of §5.
  - Programs are compiled once; a task is a resumable interpreter state with its own
    binding store, and a loop by tail recursion runs in constant space.
  - Pure queries run on a depth-first engine with a trail, the occurs check, and choice
    points for clauses, table rows and `member` in canonical order.
  - A fixed number of workers share one first-in first-out run queue. A task yields after
    a quantum of transitions, search steps included (F1, F2); a task at a receive on an
    environment channel is parked on that channel and not scheduled (F3).
  - The wake protocol: each future and channel has one lock; the enabling operation
    performs the wake under it (F4), a suspending task checks and enters the wait queue
    under it (F5), a resolved future wakes all waiters and a message or a freed slot wakes
    the longest-waiting one (F6).
  - Halting is detected from a count of active tasks: completed, deadlocked, or quiescent.
    A limit on live tasks stops the run with a diagnostic; no spawn is dropped.
  - `ext(p)` of every GPU-eligible predicate is computed at load by semi-naive iteration;
    `tabled all` and `@gpu all` read it. `load_with` has the relations computed elsewhere,
    which is how a device computes them.
  - A task at `@gpu all` stages a request with the batcher of `streamlog-delta` and is not
    runnable until the answer comes; the effect of the answer happens at the commit of the
    query, which is a transition of the task like any other. `Config` names the flush
    policy, the engine that evaluates batches, and a log for the test mode.
  - `ControlledRun` groups the requests as a script asks (`Batching`: separate, a shared
    set, unforced, or no batches), and reports what a device failed on.
  - `Machine`, the embedding interface: events, quiescence, inputs, `inspect`, the
    outcome, the deadlock report and the report of a run that was ended from outside.
  - Test mode for both harnesses of §5.
- `streamlog-psi`: `admits`, which decides whether an observed trace and ending are those
  of some execution of the reference machine. The parallel runtime is tested against it.
- `streamlog`, the command line: `check`; `fmt` into either syntax; `run` on the parallel
  runtime, with options for the number of workers, the quantum and the task limit; `ref
  run` on the reference machine with round-robin or seeded random scheduling and a step
  limit; for both a trace option, inputs from standard input, the exit statuses 0–5 of §5
  and the deadlock report; `conform`, which runs every case of `conformance/` on either
  machine.
  - `run --device <name> --batch <n> --flush <ms>|none`: where and when the batches of
    `@gpu all` are evaluated. With `--device` the device also computes `ext(p)` at load.
  - `conform --device <name>`: the cases with the batches and `ext(p)` on a device. On the
    parallel runtime every scripted case with `@gpu all` is run in a shared batch and in
    separate batches, and every run is checked against its batch record.
  - `devices` lists the devices and says which the machine has; `device check <name>` runs
    the device conformance tests.
  - `bench` measures inference rates in LIPS: the pure engine on the naive reverse of
    thirty elements with one worker and with all, and `ext(p)` of a transitive closure
    bottom-up on each device. It checks every count it reports (the calls of the engine
    against the number known in advance, every device against the first) and asserts
    nothing about speed.
  - Status 69: a device that was named is not on this machine. Nothing runs.
- `streamlog-delta`, the bulk engine.
  - Requests and answers: a request is a relation, a pattern of constants, variables and
    arguments no row can match, and the columns to return; its answer is the set of
    distinct projected rows. `RowEngine` evaluates it by the definition, over rows of
    terms.
  - The batcher: a request is staged with whoever waits for it; a batch is flushed when it
    holds `B` requests (default 256), when its oldest request has waited `t_flush`
    (default 1 ms), or when the scheduler reports that no task can run. It writes the
    batch record and the `evaluated` entries of the test event sequence (§5.1). An engine
    that fails is made up for by the fallback engine, with a diagnostic.
  - The device contract: the trait `Device`, relational primitives over buffers of 32-bit
    numbers (`upload`, `download`, `assemble`, `matches`, `scan`, `compact`, `project`,
    `gather`, `sort`, `unique`, `join`, `difference`), and `Cpu`, the reference device.
  - `ColumnEngine`: a batch through the primitives of a device. One dictionary of the
    constants in canonical order; the relations in one store; a batch as one plan over all
    (request, row) pairs; a constant in the first argument narrows a request to a range of
    rows on the host. What comes back from a device is checked before it is decoded.
  - Thirteen kernels in one source, in a restricted C dialect with a prelude each for
    Metal, OpenCL and CUDA, and the same kernels in Rust; the primitives built from them
    over the launcher of a GPU API (`Parallel`); `Host`, the launcher that runs them on
    the calling thread.
  - `datalog`: `ext(p)` on a device by semi-naive iteration through the same primitives,
    and the naive evaluator that is its definition. It reports rounds and inferences.
  - `conformance`: the tests a device must pass, from a seed: every primitive against
    `Cpu` bit for bit on generated inputs of up to tens of thousands of rows, whole batches
    against the definition of an answer, `ext(p)` of generated rules against the
    definition.
- `streamlog-devices`: `metal` (through the Objective-C runtime), `opencl` and `cuda` (the
  driver API and NVRTC), the last two through libraries loaded at run time. No dependency
  outside the workspace, no SDK at build time. It is the one crate with `unsafe` code.
  **`cuda` has never been executed.**
- `docs/syntax.md`: lexical rules, both grammars, the desugaring of the KL1-flavoured
  syntax, the restrictions of the concrete syntax, the host interface of `run` and `ref
  run`, and the embedding interface.
- `docs/device-abi.md`: the device contract, as implemented, with the conformance procedure
  and the state of each device.
- `conformance/`: the examples of §3.8–§3.10 in both syntaxes, the cases N1–N12, the
  fixtures of §5.1–§5.3, the controls B1–B9, the backend cases G1–G19 and the spawn cases
  S1–S7, with a README of the directory and its file formats. G12 and G17 carry the batch
  shape the specification requires of them (`% batch-shape:`).
- `proofs/`: the Lean 4 development, with a README that maps every fact, lemma and theorem
  of §4 to its proof, its state, and the hypotheses the mechanization made explicit.
- `conformance/contract/`: twelve cases of this implementation, C1–C12, which are not from
  the specification. They pin down what its suites leave to a single waiter, a single
  message or a single owner: wake-all on futures, mailbox order, the wake of blocked
  senders and of several waiters, ownership across `|` and `spawn`, and bounded bypass on
  the run queue and on the wait queues of a channel. The reference machine establishes
  their required events.

### Changed

- `streamlog-core`: symbols are interned. A symbol was a reference-counted string, so
  every copy of a term changed the counts of the same few strings, from every worker at
  once. The first measurement showed it: with sixteen workers the pure engine was hardly
  faster than with one, and a profile had the copying and dropping of terms on top. A
  symbol is now a pointer into a table of spellings. The table is never emptied: a process
  keeps every spelling it has read.
- `streamlog-pim`: `@gpu all` goes through the batcher. Until Stage 3 it was evaluated at
  its own transition, like `tabled all`. `Config { batch: None, .. }` still does that.
- `streamlog-pim`: the pure engine counts the calls of pure predicates
  (`engine::calls`), added up once per turn. The benchmark reads it.
- `streamlog conform` has 124 cases on the parallel runtime: the 118 of the reference
  machine, and the six scripts of G12 and G17 under `@gpu all` once more, since each is
  now run in a shared batch and in separate batches.
- The device contract against its draft, which was written before Stage 3: tables are one
  buffer, column after column; there is one numbering of the constants and not one per
  type; `matches` reads a plan, whose layout is part of the contract; `compact` returns
  indices; `project` and `assemble` are new; `join` takes two tables of key columns;
  there is no `free`. `assemble` came last, with the kernel `sl_copy`: the evaluation of
  `ext(p)` on a device needs it to put columns and tables together.

### Results on the reference machine (Gate 1)

- The three examples produce the traces of the specification, under every interleaving.
- B1–B9, S1–S5 and S7 (for each of `all`, `tabled all`, `@gpu all`) pass under every
  interleaving, with every state validated; S6a and S6b pass under the fair scheduler.
  The same cases except S6 also pass as single seeded runs through the harness.
- The backend cases of §5.1. G1–G9, G11, the three-way case on `reach(c, y)`, G13–G16 and
  G18 produce the required events under the default script of the controlled harness and
  under every interleaving; G10, G12 (four scripts) and G17 (two scripts) produce the
  required notifications and events; G19 reports while `spin` runs, under the fair
  scheduler. Each case is run with `all`, `tabled all` and `@gpu all`, except G11 (no
  completed trace under `all`) and G16 (written with `all`). The reference machine has no
  batches, so the batch shapes and the batch record are not exercised on it; they are on
  the parallel runtime (Gate 3).
- Mutation tests of the validator. It rejects the two search statuses §4.1 excludes (`once
  one(1)` with a foreign stack entry; `once loop(x)` with an empty stack, decided by one
  comparison with the carried witness as R19 requires), a capability at a type other than
  the payload type (R16), futures with no owner, two owners or an owner after resolution, a
  status that does not match the head, and ill-formed mailboxes. R8 and R21 are checked as
  properties of the traversal witness.
- The theorems of §4 as properties over generated well-typed programs: configuration
  typing, single assignment and ownership after every transition under three schedules,
  with every run ending in an outcome (Theorems 1–3); `tabled all` and `@gpu all` agree,
  `all` agrees with them whenever it has an outcome, and the default script gives the same
  trace (Theorem 4); the traversal is determined up to variants (Lemma 6); `ext` equals the
  least fixpoint computed by the literal evaluator (Lemma 7). The number of programs is set
  by `STREAMLOG_PROPERTY_RUNS` (default 150). A run of 2000 validated 153,677 transitions
  over completed, deadlocked, waiting and failing runs without a violation.
- The command line returns the exit statuses of X1–X5 on the examples and controls, and
  the deadlock report names each task, its resource and the owner.

### Results on the parallel runtime (Gate 2)

- The examples, B1–B9, S1–S7 and the contract cases C1–C12 produce their scripts in every
  run, with 1, 2, 3, 4, 8 and 16 workers and with turns of the whole quantum, of one
  transition and of random length. S6a and S6b pass as written: the scheduler has bounded
  bypass. `STREAMLOG_PIM_REPEATS` sets the number of random configurations per worker count
  (default 4); with 200, each case ran under 1212 configurations.
- The backend cases of §5.1 with `all`, `tabled all` and `@gpu all`: the 45 single-component
  runs under the default script of the controlled harness and under the machine's own
  scheduling, G10, G12 (four scripts), G17 (two scripts, with the inspections between
  commands) and G19. At this gate the runtime evaluated a bulk query when its task was
  committed and formed no batches; the batch shapes and the batch record came with Stage 3.
- Differential runs against the reference machine, under the per-run criterion. Of 3000
  generated concurrent programs, each under four configurations, every one of the 12,000
  runs is an execution of the reference machine: its visible trace, inputs included, and
  its ending (8016 completed, 2536 deadlocked, 1448 waiting for input; 3412 with `err`
  labels). None was left undecided, and 2400 deliberately altered observations were all
  rejected. 78,541 runs of generated queries gave the events of the reference for each
  operator, and `ext(p)` is the relation the reference computes.
- Fault injection. Twenty faults were put into the runtime one at a time: in the run queue,
  the quantum, the wake of futures and channels, halting detection, the ownership of write
  capabilities at `|`, `spawn` and R-ERROR, clause and row order, and bulk matching. The
  suites of the specification and the differential runs caught fifteen. Five passed: a
  bind that wakes one waiter only, a last-in first-out run queue, a freed slot that wakes
  no sender, a wrong split of capabilities at `|`, and a last-in first-out mailbox. The
  contract cases C1–C12 were written for these, and with them all twenty are caught.
- Model check of the wake protocol and of halting detection with loom: seven programs on
  two workers and a host thread, under every interleaving of the lock, condition-variable
  and atomic operations with at most three preemptions (156,329 executions in all), and
  once with at most four (1,821,755 executions). Eleven
  faults in the protocol were injected: ten are reported (a wrong outcome, a counter that
  underflows, or all threads blocked), and one is not a fault, a reordering inside a single
  critical section.
- A fault that the tests found in the runtime itself: with turns of one transition a pure
  search made no progress. A turn now takes at least one search step.
- The command line returns the exit statuses of X1–X5 on both machines, and `streamlog
  conform` passes its 118 cases on both.
- Every program of the suites, printed in the formal syntax, in ASCII and in the
  KL1-flavoured syntax and read back, is the same program: it passes the same script over
  a state space of the same size.

### Results on the bulk engine and its devices (Gate 3)

All on the development machine, an Apple M4 Max (Darwin 27.2), on 2026-12-08. A device is
called conforming only for the hardware it was run on.

- **Batching (§5.1).** G12 (four scripts) and G17 (two scripts) pass in a shared batch and
  in separate batches, with the batch record checked: the grouping, the device, and for a
  shared batch that it was evaluated before the first commit of its queries began. The
  single-component cases pass under every grouping. A result that is available has no
  effect before its commit. A script that commits before the batch is complete fails the
  batch-shape requirement and not the events. G19 is delivered by the timeout while a
  task keeps the worker busy; with the timer off it is not, and the record says where the
  run stopped.
- **Routing.** Three engines that misroute the answers of a batch were put behind the
  batcher: the answers in reverse order, every request with the answer of the first, and
  every request with the rows of all. G12 fails for each in its shared run and passes in
  its separate run, as the specification claims of G12. One of them (every request gets
  the answer of the first) passes G17: its failing query fails on any wrong answer too.
  The specification does not claim otherwise.
- **Primitives.** `streamlog device check`, 1000 rounds from seed 1 with inputs of up to
  70,000 rows, passes on `cpu`, `host`, `metal` and `opencl`: every primitive equals `cpu`
  bit for bit, every batch the definition of an answer, `ext(p)` of generated rules the
  definition of the least model.
- **The cases of the specification on a device.** `streamlog conform --device <name>`
  passes its 124 cases on `cpu`, `host`, `metal` and `opencl`, and with the reference
  evaluator `rows`: `ext(p)` of every program computed on the device, every batch on the
  device, the record naming it, and no device failure. `conform --machine psi` passes its
  118.
- **Generated programs.** 2766 generated queries per device give the events of the
  reference machine, and 300 generated programs with many queries at once, under four
  flush policies, give every task its own answer, in batches of up to 33 requests, on
  `cpu`, `host`, `metal` and `opencl`.
- **`ext(p)` on a device** equals the relation the reference computes on every program of
  the suites and on 600 generated rule sets, with the rounds and inferences of `cpu`.
- **Fault injection into a device.** Sixteen faults, one at a time, in the primitives of a
  device (an inclusive scan, a sort by the first column only, equal rows sorted in reverse
  order, a join that misses the last pair, an `assemble` that reads every range from the
  start of its buffer, and eleven more): the device check reports every one.
- **The differential runs of Gate 2, repeated with batching.** Of 3000 generated
  concurrent programs under four configurations, every one of the 12,000 runs is an
  execution of the reference machine (8016 completed, 2536 deadlocked, 1448 waiting for
  input; 3413 with `err` labels; 2400 altered observations rejected). 78,541 runs of
  generated queries gave the events of the reference for each operator. The suites were
  repeated with `STREAMLOG_PIM_REPEATS=200`.
- **The model check, repeated** after the batcher and the interned symbols: the same seven
  programs, the same 156,329 executions at three preemptions.
- **`cuda`: unverified.** The module compiles on this machine and reports that the driver
  is missing (`streamlog devices`; status 69 where it is named). Nothing beyond the
  loading of the library has ever run. It was written against the same launcher interface
  and the same kernel source as `metal` and `opencl`, which is a reason to expect little
  trouble and no evidence of correctness.
- No result disagrees with a verdict or a trace of the specification, so there is still
  no `spec/ERRATA.md`.

### Measured

`streamlog bench`, release build, on the Apple M4 Max, on 2026-12-08 from 06:39:48 to
06:41:34, with the machine otherwise quiet. Each time is the median of five runs.

- Top-down, the naive reverse of thirty elements on the pure engine: one worker 3.35 M
  LIPS (4,473,601 calls in 1.334 s); sixteen workers with sixteen tasks 31.04 M LIPS
  (71,577,616 calls in 2.306 s). A second pass in the same run gave 3.23 M and 30.56 M.
  Before the symbols were interned, calibration runs on a machine that was not quiet gave
  about 3.0 M and 3.6 M: the sixteen workers gained almost nothing.
- Bottom-up, `ext(path)` of a random graph of 2,500 nodes and 6,500 edges (5,100,800 rows,
  21 rounds, 13,206,455 inferences): `cpu` 3.661 s (3.61 M LIPS), `metal` 2.503 s
  (5.28 M), `opencl` 4.141 s (3.19 M).
- The same on 1,000 nodes and 2,500 edges (826,330 rows, 20 rounds, 2,069,167
  inferences): `cpu` 0.555 s (3.73 M LIPS), `metal` 1.095 s (1.89 M), `opencl` 1.438 s
  (1.44 M).
- So the GPU is faster than the sequential reference device only on the larger relation,
  and by a factor of 1.5 on Metal. OpenCL is slower than `cpu` at both sizes. Nothing was
  tuned for these numbers except the interning of symbols.

### Results of the proof track (Lean 4)

- `lake build` succeeds. No `sorry`, no `admit`, no declared axiom and no `native_decide`
  occur in any module the root imports.
- The static layer (§4.2): facts F1–F7 and U1–U3, Lemmas 1, 2, 2ₚ, 3, 4(i), 4(ii), 4(iv)
  and 9. The static regression cases of §4.5 were checked examples before any proof.
- The dynamic layer: the definitions of §3 and §4.1; the regression cases R7, R8, R12,
  R13, R15, R16, R19, R20 and R21 as checked examples; Lemma 4(iii); Lemma 5(a) to (e1)
  and the first part of (e2); the first invariant of Lemma 8; the uniqueness of answers of
  Lemma 6(b); and **Theorem 1**, preservation, for every rule of §3.3–§3.6 and R-HALT.
- What Theorem 1 rests on. Two hypotheses: `Program.Ok`, the standing assumptions of §4
  with "every clause variant is well-typed" assumed and not derived; and `MguTyped`, that
  a most general unifier of terms of equal types preserves types ((A3)), which the
  specification cites as the standard argument and which is **not proved**: its statement
  and that of the existence of mgus are in `Open.lean`, with `sorry`, outside what the
  root imports. One reading: the theorem is about tasks as written. That each step of the
  specification, which identifies tasks up to renaming, has such a representative is not
  mechanized.
- Not formulated: the final instances of Lemma 5(e2), Lemma 5(e3), Lemma 6(a), the
  step-for-step part of 6(b), 6(c), the second and third invariant of Lemma 8. Lemma 7,
  Corollary 1.1 and Theorems 2–5 were not in scope.
- The mechanization made hypotheses explicit that the specification states or that follow
  from its conventions; `proofs/README.md` lists each. None is a gap in a statement of the
  specification, and nothing formulated turned out false.
