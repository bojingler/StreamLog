# StreamLog

> "Claude and I have decided to make it. The West must decide what to do about it..."
> — after Feigenbaum and McCorduck, *The Fifth Generation* (1983)

StreamLog is a concurrent logic language in the tradition of the Fifth Generation Computer
Systems project: communicating tasks, logic variables, encapsulated search, and bulk queries
that may run on a GPU. It is a modern take on the KL1 line, with a formal specification first
and an implementation that is checked against it.

The language is defined by [`spec/foundation_specification.md`](spec/foundation_specification.md)
(StreamLog Formal Specification v0.8). That document is normative. Everything else in this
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
- **No arithmetic yet.** `member` is the only built-in. The specification puts an executable
  semantics and checked proofs before any further language feature (§6), and so does this
  repository.

## Status

Version `0.1.0-dev`, implementing specification v0.8. The three stages have passed their
gates on the development machine, an Apple M4 Max. Every normative case of the
specification passes on the reference machine and on the parallel runtime, with bulk
queries evaluated on the CPU, on the GPU through Metal and on the GPU through OpenCL. No
case disagrees with a verdict or a trace the specification derives by hand.

**One device is unverified.** The CUDA device is written and has never run: the machine has
no NVIDIA GPU. It is not called conforming until it passes the device tests on one.

| Part | State |
| --- | --- |
| Core terms, canonical order, unification, substitution (`streamlog-core`) | works |
| Formal front-end, Unicode and ASCII; KL1-flavoured front-end (`streamlog-syntax`) | works; each prints the other, and every program of the suites reads back from each syntax as the same program |
| Type, mode and linearity checker; GPU eligibility (`streamlog-check`) | works; N1–N12 of §2.6 pass |
| **PSI**, the reference machine: the rules of §3 executed literally (`streamlog-psi`) | works; examples §3.8–§3.10, B1–B9, S1–S5 and S7 pass under every interleaving, S6 under the fair scheduler, with configuration typing (§4.1) checked after every transition |
| Both test harnesses and the backend cases G1–G19 (§5.1, §5.2) | works on both machines, for each of `all`, `tabled all` and `@gpu all`. PSI has no batches; the batch shapes and the batch record of §5.1 are tested on PIM |
| Validator mutation tests (§4.1, §4.5) | works; the two excluded search statuses of §4.1, the state of R16, and broken ownership, statuses and mailboxes are rejected; R8 and R21 hold of the traversal witness |
| Property tests of the theorems of §4 over generated programs | works; no violation in any run |
| **PIM**, the parallel runtime: workers over a fair run queue, the wake protocol and halting detection of §5 (`streamlog-pim`) | works; the examples, B1–B9, S1–S7 (S6a and S6b as written) and G1–G19 pass with 1 to 16 workers and turns of varied length; every run of 3000 generated programs is an execution of the reference machine; the wake protocol is model-checked |
| PIM: or-parallel `all`: workers without a task of their own search parts of the tree of a running `all` | works; the same set as the reference on every generated query, with parts taken over, and the query stays open when its tree is infinite; the hand-over is model-checked. One query ran 9.0 times as fast on sixteen workers as on one (see *Speed*) |
| **Delta**, the bulk engine (`streamlog-delta`): the batcher | works; the requests of `@gpu all` are staged, flushed by size, by timeout or when no task can run, and have an effect only at the commit of their task. G12 and G17 pass in a shared batch and in separate batches, with the batch record checked; G19 is delivered by the timeout |
| Delta: the device contract ([`docs/device-abi.md`](docs/device-abi.md)), the reference device `cpu`, and thirteen kernels in one C source for every GPU API | works |
| Delta: `ext(p)` computed on the device by semi-naive iteration, by components of the dependency graph, independent ones at the same time | works; equal to the definition of the least model on generated rules and on every program of the suites. `streamlog run` computes `ext(p)` this way when it loads a program, on `cores` unless `--device` names another device |
| Devices (`streamlog-devices`) | `cpu`, `cores`, `metal` and `opencl` are **conforming** on the development machine: each passed the device tests there, the GPU devices on the real GPU. `cuda` is **unverified**. `xpu`, the composite of `cores` and the conforming GPUs, is conforming too: every batch on one member, which the batch record names, and at load the independent components of `ext(p)` on different members. Timed: exactly as fast as `cores` on this machine, where the GPUs are much slower |
| Fault injection | 20 faults in the runtime: the suites catch all of them once the contract cases C1–C12 are included; five passed the suites of the specification alone. 16 faults in a device: the device check catches all. Three engines that swap or merge the answers of a batch: G12 catches all in its shared run, as the specification says it must |
| Command line (`streamlog check`, `fmt`, `run`, `ref run`, `conform`, `devices`, `device check`, `bench`) with the exit statuses and the deadlock report of §5 | works |
| Lean 4 proofs (`proofs/`) | the static substitution layer is proved: facts F1–F7 and U1–U3, Lemmas 1, 2, 2ₚ, 3, 4(i), 4(ii), 4(iv) and 9. Of the dynamic layer, Lemma 4(iii), Lemma 5(a) to (e1) and part of (e2), Lemma 8 (I1) and **Theorem 1** (preservation, for every rule) are proved, under two hypotheses: the program is well-typed, its clause variants included; and most general unifiers preserve types ((A3) of §4.2), which the specification cites as standard and which is **not proved here**. Theorem 1 is about tasks as written, not up to renaming: that renaming a task keeps its typing is not mechanized. All of R1–R22 are checked examples. No `sorry` and no axiom of its own in what the root imports. Not formulated: Lemma 6(a) and (c), most of 6(b), Lemma 8 (I2) and (I3), Lemma 5(e3). See [`proofs/README.md`](proofs/README.md) |

PSI is built to be obviously right, not to be fast. PIM and Delta are built to be right
under every schedule and on every device; their speed has been measured (see *Speed*) and
not tuned. Nothing here is ready for production use.
See [`ROADMAP.md`](ROADMAP.md) for what comes next and [`CHANGELOG.md`](CHANGELOG.md) for
what has changed.

## Speed

Measured on 2026-12-08 on an Apple M4 Max (12 performance and 4 efficiency cores):
`streamlog bench`, release build, each time the median of five runs. The top-down part
and `xpu` were timed at 15:23, and the or-parallel part again at 15:56 and 16:28 after
changes to it, each time on a machine that the other sessions on it had made silent
(total CPU 5.1 %, 6.1 % and 7.7 % before the start, none of it this project's); the
device table at 12:55, with the machine otherwise quiet. These are measurements of an untuned
implementation, not claims.

**Top-down**: the pure engine of the parallel runtime on the benchmark the numbers of the
1980s were given in, the naive reverse of a list of thirty elements (496 calls). An
inference is a call of a pure predicate. Each task does the same work, alone on a worker.

| Workers | Tasks | Inferences | Seconds | LIPS | Times one worker |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 4,473,601 | 1.360 | 3.29 M | 1.0 |
| 4 | 4 | 17,894,404 | 1.423 | 12.58 M | 3.8 |
| 8 | 8 | 35,788,808 | 1.454 | 24.62 M | 7.5 |
| 12 | 12 | 53,683,212 | 1.520 | 35.31 M | 10.7 |
| 16 | 16 | 71,577,616 | 1.918 | 37.32 M | 11.3 |

A task that takes 1.36 s alone takes 1.52 s among twelve, as many as there are
performance cores, and 1.92 s among sixteen, when the efficiency cores are in use. At
12:55, before a change to the run queue (CHANGELOG), the same benchmark gave 3.15 M LIPS
on one worker, 26.75 M on twelve and 28.14 M on sixteen (8.9 times one worker); at 15:56
the build from before that change ran in the same slot as the current one: 28.75 M on
sixteen workers, against 33.0 to 35.1 M for the current build, and 3.2 M on one worker
for both. A profile
of sixteen workers (macOS `sample`, same slot) shows no waits for the lock of the run
queue now; a quarter of all samples are in the occurs check of unification. For scale: the
PSI machine of 1984 is usually quoted at about 30 K LIPS.

**Or-parallel**: one task and one query, `all` over a search tree of 1,024 leaves, each
leaf thirty naive reversals; the workers without a task of their own search parts of the
tree. The calls were counted and equal to the number known in advance in every run.

| Workers | Parts handed over | Inferences | Seconds | LIPS | Times one worker |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 0 | 15,271,934 | 4.847 | 3.15 M | 1.0 |
| 4 | 886 | 15,271,934 | 1.261 | 12.11 M | 3.8 |
| 8 | 2,200 | 15,271,934 | 0.700 | 21.83 M | 6.9 |
| 12 | 4,370 | 15,271,934 | 0.552 | 27.66 M | 8.8 |
| 16 | 5,771 | 15,271,934 | 0.538 | 28.39 M | 9.0 |

A single query now uses the machine: on four workers it gains as much as independent tasks
do, on twelve 8.8 times against their 10.7, and the efficiency cores add a little. At 15:23
it was 7.4 times on twelve and 7.2 on sixteen. Two changes to the hand-over of parts
brought the difference, each timed in one slot with the build before it (CHANGELOG,
*Measured*): at 15:56, a part that has used its turn goes on under its worker while
nothing else wants it, instead of taking the lock of the query's record twice and going
back on the run queue's list (about a tenth less time on twelve and sixteen workers); at
16:28, a part that has to yield takes the next work under the same lock, and an owner
that waits is handed a part directly (on sixteen workers 0.538 s and 0.554 s against
0.632 s and 0.623 s, in alternating runs; on eight and twelve workers the two builds
were within the drift of the slot). The share of a profile of sixteen workers spent
waiting for locks went from 18 % to 12 % and then to 5 %; the occurs check of
unification now takes 40 %.

**Bottom-up**: `ext(path)`, the transitive closure of a random graph, by semi-naive
iteration on a device. An inference is a head row that a rule derives, before the rows
already known are removed. Every device computed the same relation with the same counts.

| Graph | Rows of `ext(path)` | Inferences | `cpu` | `cores` | `metal` | `opencl` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1,000 nodes, 2,500 edges | 826,330 | 2,069,167 | 0.577 s, 3.58 M LIPS | 0.133 s, 15.56 M LIPS | 1.079 s, 1.92 M LIPS | 1.431 s, 1.45 M LIPS |
| 2,500 nodes, 6,500 edges | 5,100,800 | 13,206,455 | 3.706 s, 3.56 M LIPS | 0.682 s, 19.36 M LIPS | 2.562 s, 5.15 M LIPS | 4.148 s, 3.18 M LIPS |

What this says and does not say:

- `cores`, the same primitives cut into parts on 16 threads, is the fastest device here:
  4.3 and 5.4 times as fast as `cpu`, and 8.1 and 3.8 times as fast as Metal. On this
  machine, for this program, the CPU's cores beat its GPU at both sizes.
- The GPU pays off against `cpu` only on the larger relation, and modestly: Metal is 1.4
  times as fast as `cpu` at five million rows and half as fast at eight hundred thousand.
  OpenCL is slower than `cpu` at both sizes.
- `cpu` is the reference device: sequential, written to be plain, so "faster than `cpu`"
  is a low bar.
- `xpu`, every conforming device at once, ran exactly as fast as `cores` (15:23): three
  independent closures of 1,000 nodes and 2,500 edges in 0.211 s on both (`cpu` 0.664 s,
  `metal` 3.124 s), and 64 batches of 256 requests `path(k, y)`, four in flight, in 0.139 s
  against 0.141 s (`cpu` 0.150 s, `metal` 1.579 s). It measures its members when it starts
  (Metal 0.007 and OpenCL 0.006 of the speed of `cores`) and so gives them nothing here.
  It is not the default.
- The two parts count different things and cannot be compared with each other.
- One machine, one day, one program each.

## Building and testing

Requires Rust 1.85 or later. Nothing else: the GPU APIs are reached without an SDK, and a
machine without a device says so.

```
cargo test                        # everything
cargo test -p streamlog-check     # the type-checking cases N1–N12 and the fixtures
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

The device tests run on every device the machine has and name the ones it has not. On
Apple silicon a missing Metal device is a failure, not a skip.

The wake protocol of the runtime is model-checked with [loom](https://github.com/tokio-rs/loom),
the only external crate, and one that is fetched and built only for this check:

```
RUSTFLAGS="--cfg loom" cargo test -p streamlog-pim --lib model
```

`streamlog-devices` is the one crate that contains `unsafe` code: the calls into Metal,
OpenCL and CUDA. Every other crate forbids it.

## Running a program

```
cargo run -p streamlog -- check conformance/examples/ex3.kl1
cargo run -p streamlog -- run conformance/examples/ex1.sl          # prints out!pair(42,done)
cargo run -p streamlog -- ref run conformance/examples/ex1.sl      # the same on the reference machine
cargo run -p streamlog -- fmt conformance/examples/ex2.sl --kl1    # the program in the other syntax
cargo run -p streamlog -- run conformance/examples/ex2.sl --device metal   # the bulk query on the GPU
cargo run -p streamlog -- conform --machine pim                    # every case of the specification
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
(`--machine pim` or `--machine psi`) and prints one line per case. Its exit status is 0 if
every case passed.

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
| `cuda` | The kernels on an NVIDIA GPU. **Unverified**: never executed |
| `xpu` | Every conforming device at once: each batch, whole, on the member that would finish it first, by speeds measured when it starts (about 1 s). On the development machine that is almost always `cores`, and timed exactly as fast as `cores` (see *Speed*), so not the default |
| `host` | The GPU kernels in Rust on the calling thread: a test vehicle |
| `rows` | No device: the definition of an answer, as a reference |

The proofs need Lean 4 (the version is pinned in `proofs/lean-toolchain`):

```
cd proofs && lake build
```

## Claude Code

The repository carries [Claude Code](https://code.claude.com) skills for people who write
StreamLog programs, in `.claude/skills/`:

| Skill | What it teaches |
| --- | --- |
| `streamlog-programming` | The language in both syntaxes, tested idioms, and why the checker rejects a program |
| `streamlog-run-and-test` | The command line, exit statuses and diagnostics, debugging, and tests with `% events:` through the bundled `sl-expect` script |
| `streamlog-bulk-queries` | `all`, `tabled all` and `@gpu all`, GPU eligibility, devices and batching |
| `streamlog-embedding` | Running programs from a Rust host, or from any program over pipes |

Claude Code finds them by itself in a clone of this repository. To use them in a project of
your own, add the repository as a plugin marketplace and install the plugin `streamlog`
(while the repository is private, this needs access to it):

```
claude plugin marketplace add ./StreamLog      # a local clone; or OWNER/StreamLog from GitHub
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
| `crates/streamlog-syntax` | Parsers and printers of both syntaxes |
| `crates/streamlog-check` | Well-formedness and the static semantics of §2 |
| `crates/streamlog-psi` | The reference machine, its validator, exhaustive exploration, test mode |
| `crates/streamlog-harness` | The controlled and the uncontrolled harness of §5, independent of the machine |
| `crates/streamlog-gen` | Generators of well-typed programs |
| `crates/streamlog-pim` | The parallel runtime: compiled programs, tasks, scheduler, wake protocol, test mode |
| `crates/streamlog-delta` | The bulk engine: batcher, device contract, the `cpu` and `cores` devices, kernels, `ext(p)` on a device, device conformance tests |
| `crates/streamlog-devices` | The GPU devices: Metal, OpenCL, CUDA |
| `crates/streamlog` | The command line |
| `conformance/` | Every normative example and case of the specification as a file; see its README |
| `proofs/` | The Lean 4 development; its README maps §4 of the specification to the proofs |
| `docs/` | What the specification leaves open: concrete syntax and host I/O (`syntax.md`), and the device contract (`device-abi.md`) |
| `.claude/skills/` | Claude Code skills for developers of StreamLog applications; `.claude/.claude-plugin/` makes them the plugin `streamlog` |
| `.claude-plugin/` | The plugin marketplace of this repository |

## Lineage

The names are borrowed with respect. ICOT's project ran in three stages, and so does this one.
**PSI** was the Personal Sequential Inference machine of the initial stage; here it is the
sequential reference machine. **PIM** was the Parallel Inference Machine; here it is the
parallel runtime. **Delta** was ICOT's relational database machine; here it is the engine
that evaluates bulk queries on a device. Speed is reported in LIPS, logical inferences
per second, as it was then.

## License

MIT. See [`LICENSE`](LICENSE).
