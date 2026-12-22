# Changelog

All notable changes to the StreamLog implementation are recorded here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and the implementation follows
[Semantic Versioning](https://semver.org/spec/v2.0.0.html).

Implementation versions are separate from the version of the specification. Each entry names
the specification version it implements. The specification keeps its own change history in
`spec/foundation_specification.md`.

Only the current release keeps its details here: its own section, and the entries of the
pushes since it under *Unreleased*. Everything before is compressed. At a release `0.x.0`,
the entries of the pushes that led to it are compressed into its section, and the release
before it shrinks to a summary with a link to the changelog at its tag. Nothing is lost:
every detail remains with its commit, in the commit message and in this file as it stood
at that commit.

## [Unreleased]

Version `0.3.42` (2026-12-22), the forty-second push after the release `0.3.0`; `0.3.41` to
`0.3.1` came before. Work on `0.4.0` has begun (ROADMAP, *0.4 — Systems that stay up*).
`0.3.7` reads and checks specification v0.13, `0.3.8` runs it on the reference machine,
`0.3.9` takes v0.13.1, which corrects erratum E5, `0.3.10` runs its groups on the parallel
runtime, and `0.3.11` its ends and capabilities in messages: both machines run all of
v0.13. `0.3.12` proves Corollary 1.1 in Lean. `0.3.13` begins the host (W3) with JSON at
the boundary and eager inputs, and `0.3.14` adds its first services: the clock, timers,
random numbers, arguments and environment variables. `0.3.15` adds files. `0.3.16` begins
the tools (W4): `fmt` keeps comments; `0.3.17` adds counters and the view of the batches;
`0.3.18` names the tasks of the parallel runtime as the reference machine does; `0.3.19`
records runs and replays them on the reference machine. `0.3.20` adds five of 0.4's
programs that must run (W7), and cancellable timers to the module `host`.
`0.3.21` brings the README up to date with them, and builds the parallel runtime's half of
the record of programs with v0.13's ends and groups (C39).
`0.3.22` adds the inspector on the command line, `0.3.23` takes specification v0.13.2,
which corrects erratum E6, and puts the browser page online; `0.3.24` replays every program and adds the agent of the *Outlook*.
`0.3.25` begins the dense relations of W5 (A8): the device primitive `product` and the
dense plan of `ext(p)`; `0.3.26` adds the Apple Neural Engine for its products, their
placement on `xpu`, the case at 16,384 constants and a contract case with a dense closure;
`0.3.27` measures the dense plan against the joins in a timed run, and `0.3.28` adds the
timed run with CUDA on the Linux machine. `0.3.29` proves Corollary 1.1 for every execution
(the lifting); the proofs of v0.13 come next, before `0.4.0`, and `0.3.30` begins them
with the syntax and typing of v0.13 in Lean. `0.3.31` adds its dynamics and Lemma 11, and
`0.3.32` its configuration typing and Theorem 1, and `0.3.33` derives the hypotheses of
Lemma 11 from that typing. `0.3.34` proves Theorem 2 for v0.13, and `0.3.35` Theorem 3:
the process layer is proved for v0.13 as well, as ROADMAP *Decided* 38 asks before `0.4.0`.
`0.3.36` reclaims the futures and channels of long runs (W5, the last part; *Decided* 39).
`0.3.37` computes relation values on the device a run names, and adds the application that
keeps the GPU and the Neural Engine at work beside the run of several days (*Decided* 40).
`0.3.38` fixes the memory limit's count for threads that end, which stopped the Neural
Engine's copy of that application. `0.3.39` records the run of several days, which its owner
accepted: the last condition of W5. `0.3.40` ends a run on SIGTERM or Ctrl-C with its reports.
`0.3.41` evaluates the skills with nine programs of 0.4's kind, and fixes what that found:
input lines lost while a timer was pending, and passages of the skills that v0.13 had made
wrong. `0.3.42` compares the two machines on random programs with v0.13's features, and fixes
what that found: three places where the parallel runtime took a step of §3.3 in parts that
another task could tell apart, and records that did not hold enough to be replayed.

### Fixed (0.3.42)

- **The parallel runtime could show traces that the specification does not allow**, in programs
  with channel ends or groups and with unlucky timing (about one generated program in a
  thousand). Six new loom programs fail without the fixes and pass with them, under every
  interleaving of two workers with up to three preemptions:
  - a task that handed an end to a new task (`spawn`, `group`, `|`) counted as its holder until
    its own next step. A send could so go through on a channel that nobody could read any more,
    where R-SEND-GONE is the only rule that applies;
  - a failing task gave up its names after it had woken those who waited for its futures, with
    the same effect; and of two holders of a send end that failed at the same time, the
    channel could take its mark from the second;
  - in a group, what the removal of a member caused could be shown before the failure that it
    followed: `err(poisoned(aborted))` before `caught(fail)`.
- **`streamlog replay` refused correct runs** of programs with `on` or groups. The record left
  out which task a message went to at `on`, and how far the members of a group had come when one
  of them failed (the new entry `member`), and the replay did not try both orders of a failure
  and a removal that mark the same channel. The record's format is now 2; a record of format 1
  is refused, with the advice to record the run again.
- **`--inputs eager` could hold outputs back** until the next input line, or until a timer
  fired: a report that the run waits, out of date since an input had been offered, was taken for
  a new one while outputs were still to be read. Found by the test of `0.3.41` on a CI machine
  with four CPUs, on which `0.3.41` failed; it never reached `main` alone.

### Added (0.3.42)

- **Random programs with v0.13's features** (`streamlog_gen::concurrent_v013`): ends that close
  and are abandoned, `on`, ends and promises in messages, groups, nested and failing ones. The
  reference machine checks Theorems 1 to 3 on them after every step, and every run of the
  parallel runtime on them, cut off or not, must replay on the reference machine.
- `STREAMLOG_PROPERTY_FIRST`, the first seed of the property tests, by which a long run is split
  into parts that run at the same time; `Machine::unread()`, the events a host has not taken.

### Fixed (0.3.41)

- **Input lines are no longer lost while a timer is pending.** With the module `host`, a run
  that waits for a timer waits, so `run` and `ref run` read the next line; if no task was
  receiving on its channel, the line was reported and dropped, though the timer would have
  brought the program to its receive. Now it waits, and the lines behind it, as long as the
  host has something to deliver, also with `--inputs eager`. A line for a channel on which no
  task of the program ever receives is reported at once, since it would hold up the others for
  good. Found by the evaluation of the skills; `0.3.40` loses the second line of the new test.
- `streamlog ref explore` waited without a word for standard input to end, also for a program
  that takes no input. It reads none if no task ever receives on an environment channel, and
  otherwise says after a second what it waits for.

### Added (0.3.41)

- **The evaluation of the skills for 0.4** (`docs/evaluations/0.4.md`): three assistants with
  only the skills and the binary wrote nine programs, all with the answers derived beforehand.
- Three whole programs in the skills' idioms: a pipeline that ends by itself, a failure that a
  group contains, and a question with a deadline; the forms of v0.13 in both grammars of the
  skills' syntax reference; a table of the module `host` with its types.

### Changed (0.3.41)

- The skills no longer say that channels cannot close and that a promise cannot be sent, and
  describe the wider fragment of `@gpu all` with relation parameters as it is.
- The usage text lists every option of `run` and `ref run`, and `replay`. `run --bulk-report`
  says so if there is nothing to compute at load, and `run --counters` names the device on
  which relation instances were computed.

### Added (0.3.40)

- **Stopping a run** (register C45, for `0.4.0` by the owner's decision of 2026-12-22;
  specification §5, X4). SIGTERM and SIGINT, or Ctrl-C and Ctrl-Break in a console of
  Windows, end a run of `streamlog run`, not the process. The tasks stop at their next safe
  points, the outputs that were still to be printed are printed, a diagnostic says what
  ended the run, whether the state was quiescent and whether an `err` had been emitted,
  `--counters`, `--record` and `--batches` report, and the status is 4. Before, the process
  ended at once: the application copies of the run of several days lost their counters so.
  A run that has not stopped after 5 seconds is given up with status 4 and a message; a
  second signal of the same kind ends the process at once; a signal that the process was
  started ignoring stays ignored.
- **`cut`, an entry of the record** for a run that is ended while its tasks can move, by a
  signal or by the limit on live tasks. The replay follows such a record as far as it goes.
  Before, only a run that waited at its end could be replayed with status 4.
- The crate `streamlog-signal`: the handler, for Unix and Windows, without a dependency.

### Changed (0.3.40)

- `streamlog run` reads standard input on a thread of its own in every run, at most 1,024
  lines ahead; it did so before only with `--inputs eager` or the module `host`, and then
  without a limit.

### Verified (0.3.40)

- On an Apple M3 Ultra: format, lints, 413 tests, and the conformance cases on the parallel
  runtime, the reference machine and `cpu`, `cores`, `metal`, `opencl`, `ane` and `xpu`.
- `tests/signals.rs`, seven tests on Unix: a running and a waiting program that are told to
  end, with their counters and a record that replays; an interrupt; every output that the
  run had shown is printed, as many as its record has; a run whose output nobody reads ends
  after 5 seconds; a second signal ends the process at once; an ignored signal stays
  ignored. The crate's own test starts itself as a child and asks it to end the way the
  system does, on Windows by Ctrl-Break.
- **A run cut off anywhere replays** (`tests/differential.rs`): generated programs and the soak,
  each ended after a random number of transitions on 1 to 4 workers. Of 495 runs 252 were
  cut off, and every record replays; 218 records with their last event altered are
  rejected. With 2,000 generated programs, 3,456 cut runs replay and 2,952 altered records
  are rejected. The test found a fault in the first version:
  the reference machine ran a task on to an allocation that the record could not have.
- 24 soaks on 1 to 8 workers, stopped by SIGTERM within a fraction of a second: 21 records,
  of up to 25,000 entries, replay; for the three of some 33,000 the replay passed its limit
  of 8 GiB, which is a limit of the replay (register C46).
- Nine faults injected, each alone, and each caught by the test meant for it: no `cut` entry,
  no end for a run that cannot stop, a second signal noted like the first, an ignored
  signal taken, pending outputs dropped, a replay without patience for a task that goes on
  for ever, one that lets a cut task allocate on, one that ignores the cut, and a waiting
  run that does not look for a request.
- The two programs of the run of several days, stopped by SIGTERM after 12 seconds, ended
  within half a second with where they stood and their counters.

### Verified (0.3.39)

- **The run of several days** (W5; ROADMAP *Decided* 39), on an Apple M3 Ultra (32 cores,
  macOS 27.0) that did other work meanwhile, from 2026-12-18 18:47 to 2026-12-21 18:48. The
  soak (`examples/soak.kl1`, `0.3.36`, 8 workers) ran 472,950,000 rounds; beside it a loop
  that makes a future and a channel per round and drops them. Resident size, sampled every
  minute:

  | | soak | loop |
  | --- | --- | --- |
  | start | 47.4 MiB | 43.5 MiB |
  | hours 0 to 3 | 47.4 to 67.5, in nine steps of 0.2 or more | 43.5 to 47.4, in two |
  | hours 3 to 29.5 | 67.52 to 67.53 | 47.44 to 47.83 |
  | hour 29.6 | 67.5 to 61.5, in one step | 47.8 to 41.4, in the same minute |
  | hours 29.7 to 72 | 61.45 to 61.48 | 41.44 to 41.45 |

  **It missed the criterion set beforehand**, within 10 % of the first hour's value: the soak
  reached 26 % above its 53.6 MiB at one hour, all of it in the first 2 h 36 min. In the 69
  hours after it grew by no more than 0.03 MiB. The owner accepted it on 2026-12-22 on
  these terms, after the following showed where the memory goes.
- **What the program holds does not grow.** The soak again for four hours after the stop, by
  a build of `0.3.38` that also prints the heap and the runtime's counts each minute: never
  more than 65,542 futures and channels (the collection's threshold is 65,536), 8,846
  collections, 579,660,686 numbers freed, the heap between 1 and 31 MiB in every half hour,
  and the resident size at 50.4 MiB from the fifth minute to the end. The allocator's zone
  held 42.3 MB resident, of which 5 to 32 MB were allocated.
- **No leak.** macOS's `leaks` reported two blocks of the soak that nothing points to, always
  the same two. They are the tables of two live sets of the runtime (`Books::closed` and
  `Books::abandoned`): the tool reports any live `HashSet<u32>` of 2¹⁴ slots or more, with
  exactly these sizes, in a program of ten lines too.
- **Other work on the machine raises the resident size.** On the M4 Max, the soak took one
  step of 0.9 to 1.2 MiB within a second or two after 24 busy processes started, in four of
  four trials, and kept it; in four trials without them it took none. The table and the
  heap were the same in both. The trials do not show the size of the steps in the long run,
  up to 6.9 MiB, nor what caused the drop.
- **The applications beside it**, `exposure.kl1` at 4,096 hosts, to the same end: on the GPU
  (`0.3.37`) 185,000 changes of the policy in 69 hours, on the Neural Engine (`0.3.38`) 120,500
  in 33 hours after the first copy's stop (*Fixed (0.3.38)*). The slope of the hourly means of
  the resident size is +3.6 MiB an hour (95 %: -4.0 to +11.0) on 7,541 MiB, and +0.3 (-2.0 to
  +2.6) on 8,630 MiB: no trend that can be told from zero, though a few MiB an hour are not
  excluded. The GPU was in use 92 % of the time, by the other work too; the Neural Engine
  41 %, by its driver's log.

### Changed (0.3.39)

- `docs/syntax.md` says when `run --counters` does not report: when a signal, or an allocation
  that the memory limit refuses, ends the process at once. Both had happened to the
  application copies. That a stopped run reports comes before `0.4.0` (register C45).

### Fixed (0.3.38)

- **The memory limit counted memory that ended threads had freed.** Each thread adds its
  own count to the total every 64 KiB; what a thread had not yet added when it ended was
  lost. Threads that came and went therefore moved the total away from what was in use,
  up or down, by up to 64 KiB each. The copy of `exposure.kl1` on `--device ane` (limit
  3,072 MiB) stopped on 2026-12-18 after 2 h 10 min and about 8,700 rounds, its limit
  refusing an allocation of 244 MiB. Its conversions of the Neural Engine's products run on
  scoped threads, some 1,500 a round. A probe on the same machine printed the heap's low and
  high each minute: on `ane` the lows rose by about 1 GiB an hour, to 8.1 GiB after seven
  hours; on `cores`, the same path with the pool of threads that it starts once, they stayed
  at 0 and the highs at 830 to 1,260 MiB. Now a thread's remainder reaches the total when it
  ends (`streamlog-memory`: a thread-local whose destructor adds it, armed at the thread's
  first count; the registration may allocate, and that allocation is counted without arming
  again). A new test, `tests/threads.rs`: 40,000 threads that end, each freeing what its
  parent allocated or allocating what the parent keeps, left 4.5 MB adrift before and
  nothing now. The probe on `ane` with the fix: lows of 0 in each of its first minutes,
  where they had risen by 17 MiB a minute (2, 19, 35, 55, 73, 89, 107 MiB).
- `verify.sh quick` on the M4 Max: 402 tests.

### Verified (0.3.38)

- `0.3.37` on the Linux machine (RTX 4090), 2026-12-18, alongside other work there:
  `verify-linux.sh full devices` green, with 399 tests, 367 cases on PIM, the reference
  machine and `cpu`, `rows`, `host`, `cores`, `opencl`, `cuda` and `xpu`, every device
  check, and 16 tests of generated programs per device; `exposure.kl1` at 4,096 hosts on
  `cuda` and `opencl` gave the Macs' answers over 20 rounds, every instance by the dense
  plan.
- On an Apple M3 Ultra (macOS 27.0), `metal` and `ane` passed `device check` and `conform`
  (367 cases) before the application started there.
- **The Neural Engine runs the products**, shown by more than Core ML's plan. On the M4 Max,
  powermetrics shows it drawing 0.45 to 1.04 W while `exposure.kl1` runs on `ane`. On the
  M3 Ultra its driver's debug log shows the requests of the process, about 20 a second with
  one in flight 40 to 48 % of the time; powermetrics reads 0 mW for the Neural Engine on that
  machine, also while Apple's own models run there (image classification sent it 2,212
  requests in 15 s; the owner saw the same with Whisper), so its reading cannot show it.
- On the M3 Ultra (80 GPU cores) the GPU copy ran about 0.7 changes a second against about
  1 on the M4 Max (40 cores), untimed and on a machine shared with other GPU work: a sample
  shows the evaluating thread waiting for one kernel after another, mostly sorts, each in a
  command buffer of its own (register A14).

### Added (0.3.37)

- **Relation instances computed on the device** (specification v0.12, §3.6; ROADMAP
  *Decided* 40, the owner's decision of 2026-12-18; the follow-up that the design note of
  2026-12-16 left open, item 4). Under `--device`, the extension of an instance `p[V̄]`, a
  predicate with relation positions at the sets a query passes, is computed on that device.
  Before, the CPU computed every instance (`relations.rs`) and the device only matched the
  requests against its rows, so an application asking about a changing set never got the
  device's joins or the dense plan.
  - The machine gives the instance as rules (`Instances::rules`, `Relations::instance_rules`):
    every instance it uses is a predicate of its own, the relation parameters are bound to
    the instance's sets and left out with their positions, and every call of `member` of a
    set, negated or not, reads a table of the elements that match its pattern. The clauses
    are translated as at load (`tabled::clause_rule`, now shared).
  - The engine of a named device (`ColumnEngine::computing_instances`, set by
    `streamlog_devices::engine` and so for the members of `xpu`) evaluates them on its
    device, joins, anti-joins, `reduce`, `arith` and the dense plan included, and keeps only
    the rows of `p[V̄]` (`Rules::wanted`): the closure it reads is never downloaded.
  - Without `--device` the CPU still computes every instance, and so does any engine for an
    instance whose rules cannot be given (a value the device does not compute, a `member`
    of what is no set value, a column whose type is not closed). An evaluation that fails on
    the device fails the batch, which the CPU's engine computes again, with a diagnostic,
    as for any batch a device fails on.
- **`run --counters`** ends with how the instances were computed: `relation instances: N
  computed on the device (D by the dense plan), M on the CPU` (`Engine::instances_computed`);
  on `ane` and `xpu` also where Core ML planned the products of each size, as `device check`
  says it.
- **`examples/knowledge/exposure.kl1`**, a network exposure service whose firewall policy
  changes all the time: hosts in subnets, the sensitive data in subnet 0, rules `allow(S,
  T)`. Each change replaces the oldest rule by one drawn by the program's own generator,
  and the service then asks how many hosts reach the sensitive subnet (an aggregate over a
  closure) and how many hosts one host drawn at random reaches. At 64 subnets of 64 hosts
  and 200 rules it keeps a GPU or the Neural Engine at work: the application beside the run
  of several days. `streamlog test` runs it at 15 hosts.

### Changed (0.3.37)

- **The dense plan takes columns of type `int`** as well as ranks, provided all its columns
  are of one kind; before, it took ranks only, so a closure over numbers (host numbers,
  addresses) always went to the joins. A number's code is the number offset by 2³¹, so for
  both kinds the codes ascend in the canonical order, which is what the plan relies on to
  read the pairs back from the matrix without a sort.

### Verified (0.3.37)

- `verify.sh full devices` on the M4 Max: 401 tests; 367 conformance cases on PIM and on
  `cpu`, `rows`, `host`, `cores`, `metal`, `opencl`, `ane` and `xpu`, and on the reference
  machine; every device check; 18 tests of generated programs per device. Clippy failed
  once on a complex type, and `verify.sh quick` passed after the fix.
- The generated v0.12 programs on every device of the M4 Max (`cpu`, `host`, `cores`,
  `metal`, `opencl`, `ane`, `xpu`): 521 programs, 149 of them over relation instances, all
  188 instances computed on the device and none on the CPU, with the events of the
  reference. The test now asserts that every instance is computed on the device.
- The dense plan's test runs every case over columns of numbers too: the rows, rounds and
  inferences of the joins on `cpu`, `cores`, `host` and spread over devices.
- `exposure.kl1`: at 15 hosts the reference machine, the CPU and every device give its
  events; at 64 and 128 hosts the CPU's evaluator and `cores`, `metal` and `ane` agree; at
  512 hosts the dense plan gives the trace of the joins (a CLI test, with the counts); at
  4,096 hosts `metal`, `ane` and `cores` agree over 30 rounds, every instance by the dense
  plan. The CPU's evaluator did not finish 512 hosts in 10 minutes: it reads every row of
  an instance for each call (register A11).
- Measured on the M4 Max, no timed run, so no speed is claimed: at 4,096 hosts `metal` ran
  30 changes in 30.6 s, with the GPU at 69 to 75 % by the system's count of its use, `ane`
  in 23.6 s, `cores` in 17 s. One evaluation holds between 1.12 and 1.34 GiB of heap (it
  stops under a limit of 1,280 MiB and runs under 1,536); resident memory swings between 6
  and 10 GB over 100 changes without a trend, as macOS's allocator keeps freed large blocks
  (register A13). Each instance recomputes what it uses, so the two questions of one change
  compute the closure twice (A12). Core ML plans the products at 4,096 on the Neural Engine.
- Faults injected, each alone, against the generated v0.12 programs on every device and the
  CLI test of relation values; each was caught: a `member` table losing an element and the
  relation parameters left unbound (both tests), a negated `member` read as a positive one
  (the generated programs), every member column ranked and the engine answering from
  another predicate of the instance (the CLI test, at 512 hosts), and every instance of a
  predicate given one name (the CLI test's two instances of one predicate, added for it:
  the first run missed it).

### Added (0.3.36)

- **Collection of futures and channels** in the parallel runtime (W5;
  `crates/streamlog-pim/src/collect.rs`; ROADMAP *Decided* 39, the owner's answers of
  2026-12-18 to `plans/0.4-w5-memory.md`). Measured before, with the release binary of
  `0.3.28`: every future and channel was kept for the whole run, and a loop that makes one
  of each per round reached the limit of 8 GiB in about 25 s.
  - **When.** When the table of futures and channels has doubled since the last
    collection, and grown by at least `Config::collect` (default 65,536), no worker takes
    new work. Every worker ends its turn at its next safe point, and the one that ends the
    last turn collects. Between collections nothing is paid.
  - **What is kept.** What a task holds (every cell of its store, its answers, its input,
    the answer delivered to it, the futures it owns, its groups' futures, the parts of its
    search), the parts of searches on the list of jobs, the prefix futures that `inspect`
    reads, and from these the messages in each kept channel's queue (values and
    capabilities) and each kept future's value. Resources with waiters, and channels whose
    queue holds a capability, are kept as they are: settling, not the collection, empties
    an abandoned queue.
  - **Every task is seen, or nothing is freed.** While no worker runs, the host (an input)
    and the batcher (an answer) can still move a task, which is then briefly in no queue.
    The collection counts the tasks it saw against the census, and frees nothing if one is
    missing.
  - **Numbers from a free list.** A freed number goes to the next allocation, so numbers
    stay below the largest live count. Before, the table grew by one at every allocation and
    the number would have wrapped after 2³². The books of programs with ends forget
    everything about a freed number (`Books::forget`).
  - Recorded runs (`--record`), which name resources by number, and the controlled
    harness never collect. `Some(0)` collects at every allocation, for tests.
    `Machine::resources_live()` reports the counts.
- **`Config::max_pending`**: the outputs the host may leave unread before a task at an
  output waits. `streamlog run` sets 65,536: a loop of `out ! N` held 1.3 GB of unprinted
  labels before, 19 MB now.
- `Config::trace` and `Config::traced()`: see *Changed*.
- **`examples/soak.kl1`**, the program of the run of several days: the hub of `hub.kl1`
  afresh in every round (a hub, three subscribers, one of which leaves, three messages, a
  failed delivery caught in a group, a stop), a beat every 10,000 rounds and the total at
  the end. `streamlog test` runs it with three rounds.

### Fixed (0.3.36)

- **A program with ends, capabilities in messages or groups grew slower the longer it
  ran.** After every step that lost a name, settling looked at every future and channel
  ever allocated, and so did the wake of doomed tasks after every failure in a group: the
  rounds of `soak.kl1` took 1.85 s for 1,000, 6.66 s for 2,000 and 25.6 s for 4,000. Both
  now look only at the resources that may have waiters or queued messages, noted under the
  resource's own lock before the check for a closed or abandoned channel
  (`Shared::note_busy`), and dropped from the notes under that lock when they have neither:
  0.35, 0.63 and 1.28 s, about 3,100 rounds a second, at 48 MB from 5 s to 45 s.

### Changed (0.3.36)

- **The trace of visible labels is kept only when asked** (`Config::trace`, off by default;
  a recorded run keeps it in any case). `Machine::trace()` of an embedding host is empty
  unless it sets `trace: true` or starts from `Config::traced()`. The test suites and
  `streamlog conform` ask for it.

### Verified (0.3.36)

- Resident memory of the loops of the design note, sampled after 2 s and 8 s with the
  release binary on the M4 Max (no timed run): futures, channels and the three together
  27, 53 and 42 MB, flat; `out ! N` 19 MB, flat; tail calls and spawned tasks 7 and 9 MB, as
  before.
- `crates/streamlog-pim/tests/memory.rs`, thirteen tests:
  - the loop runs within a table of 256 on 1 and 4 workers, and without collection the
    table grows with every round;
  - a program whose futures, channels and replies reach each other only through values and
    messages shows the labels it shows without collection (60 runs on 1 to 4 workers,
    collecting from the first allocation on), and so do five examples with ends, groups
    and reply channels;
  - with a collection at every allocation and a task that keeps allocating beside them:
    a future and its channel reached only through a queue and a future's value, capabilities
    reached only through a queue, futures that only their owner reaches, the futures of
    groups that nobody waits for, thirty streams that end under reused numbers, tasks that
    hold a channel across `@gpu all`, and receivers, by `on` and by a plain receive, on
    channels to which nothing is ever sent and whose send end is dropped without a send;
  - collections while searches are split between 3 to 8 workers do not hang.
  The PIM suites (differential, suites, or-parallel, ends, groups, negation and the rest)
  collect from the first allocation on (`collect: Some(1)`, then at every doubling).
- Five new loom models, eighteen in all: collection between the turns of two workers, a
  future freed in 89,430 of 97,300 executions and a channel in 52,071 of 57,441, nothing
  reachable lost and no wake lost; a collection wanted while a search is split on three
  workers (121,222 executions); and a drop without a send that must wake a receiver by
  `on` or end a plain receive (122,148 and 123,066 executions).
- Faults injected, each alone, against the PIM tests. Caught (each by `tests/memory.rs`,
  some also by the ends, suite and fuzz tests): a queue's messages, a future's value or the
  capabilities in queued messages not marked; a task's store not marked; the run-queue
  tasks not visited; a marked resource freed; freed numbers reused twice; the check that
  every task was seen removed (only by tasks in a batch being evaluated, which are in no
  queue meanwhile); capabilities neither in cells nor in `owned` marked; the books keeping
  freed numbers; the futures of groups not marked. Not caught, because they cannot matter:
  the parts of searches and their records not visited (a part's store is a copy of its
  owner's, and a pure search binds no names), futures with waiters and channels with
  capabilities in their queue not kept as they are (every waiter holds the name; settling
  empties an abandoned queue in the turn that abandons it).
- Found by reading the protocol while writing it, before any push: a part of a search
  that ends its turn for a collection must count its change and wake its owner before it
  waits for the collection, or an owner waiting in its own turn for that change could
  wait for ever, and the collection with it. The order is kept in `orpar::help`. Nothing
  catches the reverse order: neither the tests nor the three-worker loom model, at its
  bound of 2 or at a bound of 3 (12,174,334 executions, 23 min).
- Faults injected into the notes of busy resources, each caught: a receive that notes
  nothing (by the test and the loom model of a plain receive on a channel nothing was sent
  to), a receive that notes only when it suspends, after the check for the end of the
  stream (by that loom model alone), an `on` that notes nothing (by three tests and loom), a
  send that notes nothing (by the fuzz test), a wait that notes nothing (by
  `a_group_below_a_failed_group_reports_aborted`), and settling that drops a channel from
  the notes whatever it holds (by three tests).
- `verify.sh full loom` on the sources before the last tests were added: 398 tests, 367
  conformance cases on PIM and on cpu, rows, host, cores, metal, opencl, ane and xpu, every
  device check, the loom models; on the final sources `verify.sh quick loom`: 400 tests,
  18 loom models.

### Added (0.3.35)

- **Theorem 3 of v0.13 in Lean** (W6 slice 4e, the last part;
  `proofs/StreamLog/Theorem3v13.lean`).
  - (a) A task whose head is a bind `φ! := t` owns `φ!`, and `Φ(φ) = None`
    (`theorem3_a_13`). No owner of any kind holds a resolved future, so none is bound
    twice (`theorem3_no_second_bind_13`).
  - (b) Each unresolved future has exactly one owner holding `φ!`, of three kinds: a task,
    a message in the queue of a channel that is not abandoned, or a group that has a
    member (`theorem3_b_13`, and `theorem3_b_13_reach` in every reachable state).
  - That a queued message is never in an abandoned channel holds after every step
    (`State13.Settled`). Settling empties those queues and changes no reachable name
    (`reach_settle`, `settle_settled`).
  - (c) In a fair maximal execution, a task occurrence that stays in `waitf(φ)` sees `φ`
    unresolved, with exactly one owner, at every later point (`theorem3_c_13`).
  - Executions of v0.13 with actors (`AExec13`) carry all three clauses of fairness
    (§3.7): weak fairness for running tasks, strong fairness for waking, and clause
    (iii), eventual notice of abandoned channels. The proof uses clause (ii), and that
    resolution is stable (`tstep13_store_stable`): settling resolves only unbound futures.
- **The three conditions that v0.13 makes stable** (§3.7, `stable13`): a closed channel
  stays closed, an abandoned one stays abandoned (Lemma 11), and a doomed task stays
  doomed while it exists (`doomed_stable`).
- Hypotheses (P\*): `Program.Ok` and `Program.OutcomesTyped` (from Theorem 1), and
  `Program.BulkNames` for the stable channels (from Lemma 11).
- **W6 is complete.** Lemma 11 and Theorems 1, 2 and 3 hold for v0.13, with ends,
  capabilities in messages and groups, and Theorem 3(c) with clause (iii) of fairness.
  So §6, item 8 is done for the process layer.

### Verified (0.3.35)

- I ran these on the final sources, on studio1. `lake build` builds 158 jobs with no
  warning. No `sorry`, `admit`, `native_decide` or `axiom` occurs outside `Open.lean`.
- `Lean.collectAxioms` over every constant (7,291: 3,501 theorems and 2,878 definitions)
  finds only `propext`, `Classical.choice` and `Quot.sound`.
- No Rust code changed, only the version; CI runs the Rust builds and tests.

### Added (0.3.34)

- **Theorem 2 of v0.13 in Lean** (W6 slice 4d, `proofs/StreamLog/Progress13.lean`). In a
  well-typed state of v0.13, a task in status `run` or `srch` has a step with a program
  label: `τ`, `c!v`, `c?v`, `err(e)` or `caught(e)` (`theorem2_13`). So R-HALT-δ applies
  only when every task is suspended (`theorem2_13_dead`).
  - A doomed task has R-KILL.
  - A send on `c` or `c⁺` has R-SEND, R-SEND-BLK or R-SEND-GONE. A receive on `c` or `c⁻`
    has R-RECV, R-RECV-EMPTY or R-RECV-END. `on` has R-ON-RECV, R-ON-EMPTY, R-ON-END or
    R-ON-ERR.
  - `group` has R-GROUP, with a fresh task and a fresh group.
  - A failure is R-ERROR, with `err(e)` outside a group and `caught(e)` in one.
  - The other cases are those of v0.12.
  - The position of a send or a receive is a mailbox reached by `c` or by one of its ends,
    or a channel of `Ext` (`WTW13U.send_pos`, `recv_pos`).
- Hypotheses (P\*): those of v0.12: `Program.Ok`, `VariantsExist`, `ProcVariantsExist`,
  `SetValuesExist`, `BulkSetsExist`, `ExtInhabited`, and the binders of distinct tasks
  apart (`State13.BindersApart`). No new ones.
  - `ExtInhabited` also gives that an `Ext` channel carries no promises. A value never has
    a message type, so the payload type of an external channel is not one, and a send or
    receive on it has no capabilities.
  - Unlike v0.12's statement, no restriction to a fragment is needed: every construct of
    v0.13 has its rules here.

### Verified (0.3.34)

- I ran these on the final sources, on studio1. `lake build` builds 156 jobs with no
  warning. No `sorry`, `admit`, `native_decide` or `axiom` occurs outside `Open.lean`.
- `Lean.collectAxioms` over every constant (7,234: 3,473 theorems and 2,852 definitions)
  finds only `propext`, `Classical.choice` and `Quot.sound`.
- No Rust code changed, only the version; CI runs the Rust builds and tests.

### Added (0.3.33)

- **Lemma 11 in every well-typed state** (`lemma11_wt`, `lemma11_closed_wt`,
  `lemma11_abandoned_wt`, `proofs/StreamLog/NamesOk13.lean`). The hypotheses that 0.3.31
  left open are now consequences of the typing:
  - `State13.NamesOk` holds in every well-typed state of v0.13 (`WTW13U.namesOk`).
  - The names of `Ext` are channels, so no future, mailbox or end has one.
  - The names of a search status are names of the task's process or of `Ext`
    (`trav_names`). The reason: an invariant of the reference traversal. A clause body is
    typed in the empty world. A completion of a built-in and the value of an aggregate are
    values of name-free types, which have no names (`HasTy.names_nameFree`). And an mgu
    brings no name its problem lacks.
  - `Program.NamesOk` follows from `Program.Ok` (`Program.namesOk`). The free names of a
    typed process lie in its world (`Typed.fn_dom`), so a procedure body has only names of
    `Ext`.
  - The rows of `ext(p)` stay a hypothesis on that parameter (`Program.BulkNames`), as
    their types do (`bulkTyped`).
- Hypotheses (P\*): `Program.Ok` and `Program.BulkNames`.

### Verified (0.3.33)

- I ran these on the final sources, on studio1. `lake build` builds 154 jobs with no
  warning. No `sorry`, `admit`, `native_decide` or `axiom` occurs outside `Open.lean`.
- `Lean.collectAxioms` over every constant (7,187: 3,442 theorems and 2,836 definitions)
  finds only `propext`, `Classical.choice` and `Quot.sound`.
- No Rust code changed, only the version; CI runs the Rust builds and tests.

### Added (0.3.32)

- **Theorem 1 of v0.13 in Lean** (W6 slice 4c, the third of five parts): a step of a
  well-typed state of v0.13 gives a well-typed state, in a world that may have grown
  (`theorem1_13`, `theorem1_13_star`, `proofs/StreamLog/Preservation13.lean`).
  Hypotheses (P\*): `Program.Ok`, and that the outcome a group reports has the type
  `std::outcome` (`Program.OutcomesTyped`).
- **The well-typed state of v0.13** (`ConfigTyping13.lean`), with the promise contexts of
  the tasks explicit:
  - typed mailboxes (a channel type `ch(τ ; prom(σ̄))`, ends of the same message type, a
    queue within its capacity, messages with a value of `τ` and distinct capabilities of
    the types `σ̄`);
  - groups that reach `⊤`, capabilities of type `fut(std::outcome)`, marks inherited
    downwards;
  - status coherence with the receive, `on` and send forms of v0.13.
  - **Ownership has three kinds of owner**: every unbound future has exactly one, a task,
    a message in a queue, or a group. With tasks as the only owners the equation fails,
    as R36's typing half shows: it is now a checked example (`RegressionWT13.lean`).
- **The proof has two halves.**
  - A rule gives a state that is well typed but for one thing: a group may be left without
    members (`rule13_preserves`). The thirty rules that rewrite one task are in
    `lstep13_preserves`. R-END, R-PAR, R-SPAWN, R-GROUP, R-ERROR with `err` or `caught`,
    R-WAKE of a doomed task and R-KILL are the other cases.
  - Settling restores the members (`settle_wt`, `Settle13.lean`): it ends the groups
    without members and drops the messages nobody can read, and resolves their futures.
  - The effect of each kind of rule on the three owners is a lemma of its own
    (`Pres13Aux.lean`): a send moves capabilities from the task to the message and a
    receive moves them back. A new group takes the capability of its outcome, and R-ERROR
    marks channels and groups.
  - A receive with promises substitutes the message's capabilities for its promise
    variables. Its typing step (`typed_recv_step`) is Lemma 2(i) with that substitution.

### Fixed (0.3.32)

- **Two gaps in the typing rules of 0.3.30, found by the proof of Theorem 1.** In the
  rules, a message type `τ ; prom(σ̄)` is a type `msg τ σ̄` whose payload alone, without
  promises, is `τ` itself. So the rules for receiving could split a channel's message
  type in two ways. The specification's rule allows only one, since a message type is not
  a type a value has.
  - (recv) and (on) of v0.13 could type `c(x ; ).P` on `c : ch(int ; prom(int))` with
    `x : int ; prom(int)`.
  - The receive `c(x).P` of v0.12 could do the same on such a channel.
  - In both cases the received payload is an `int`, so Theorem 1 failed at R-RECV.
  - The fix: both rules ask that the payload type is not a message type (`Ty.NotMsg`), and
    instantiation keeps that (`Inst.NoMsg`, a condition on the instances of procedure
    variants). `RegressionWT13.lean` checks that both receives are now rejected.
  - No proof of v0.12 needed more than the extra premise. Theorems 2 to 5 and Corollary
    1.1 are unchanged.
  - The specification is not affected: this is our encoding of its message types.

### Verified (0.3.32)

- I ran these on the final sources, on studio1. `lake build` builds 152 jobs with no
  warning. No `sorry`, `admit`, `native_decide` or `axiom` occurs outside `Open.lean`.
- `Lean.collectAxioms` over every constant (7,086: 3,374 theorems and 2,803 definitions)
  finds only `propext`, `Classical.choice` and `Quot.sound`.
- No Rust code changed, only the version; CI runs the Rust builds and tests.

### Added (0.3.31)

- **The dynamics of v0.13 in Lean** (W6 slice 4b, the second of five parts;
  `proofs/StreamLog/Dynamic13.lean`). They are step relations of their own beside those of
  v0.12, over the shared syntax:
  - states with messages that carry capabilities, mailboxes with a failure mark and the
    names of their ends, and groups;
  - reachable names, closed, abandoned and plainly abandoned channels, doomed tasks;
  - settling, and the rules of §3.3: sends and receives with capabilities, `on`, R-GROUP,
    R-ERROR with `err` or `caught` and its marks, R-WAKE of a doomed task, R-KILL.
  - A step is a rule followed by settling. A send and a receive of v0.12 are read as ones
    without capabilities, so every v0.12 process is a v0.13 process.
- **Regression cases first** (`RegressionDyn13.lean`): R35, R37, R38 and R39, and the
  dynamic half of R36, as checked examples. Among them: an end in a queue that nobody can
  read keeps no channel open; a receiver at a closed channel is woken and fails with
  `closed`, while one that holds the channel's name is deadlocked as in v0.12; a failed
  group's future is resolved only when its last member is gone; on a channel that is
  abandoned but not plainly so, both R-SEND and R-SEND-GONE apply.
- **Lemma 11** (`Lemma11.lean`): the names reachable after a step were reachable before,
  were allocated by the step, or are names of `Ext`. So a closed channel stays closed, an
  abandoned one stays abandoned, and a closed channel with an empty queue keeps it empty.
  - The proof needs where the names of a process come from (`Names13.lean`), among them
    that an mgu brings no name its problem lacks.
  - Hypotheses (P\*): the parts of `Δ ⊢ S` that the proof uses (`State13.NamesOk`, to be
    derived from the configuration typing of v0.13), and that procedure
    bodies and the rows of `ext(p)` hold no names but those of `Ext` (`Program.NamesOk`).

### Found (0.3.31)

- **Erratum E7** (`spec/ERRATA.md`; register C44, to be reported to the author). Lemma 11
  says every reachable name after a step was reachable before or was allocated by the
  step. But R-PROC can bring a name of `Ext` that no task held: `emit(1) . 0` with `emit(n)
  :- out⟨n⟩ . 0`. The consequences are unaffected, because a channel of `Ext` is never
  closed or abandoned. The Lean statement admits names of `Ext` as a third case, and the
  counterexample is checked in `RegressionDyn13.lean`.

### Verified (0.3.31)

- I ran these on the final sources, on studio1. `lake build` builds 142 jobs with no
  warning. No `sorry`, `admit`, `native_decide` or `axiom` occurs outside `Open.lean`.
- `Lean.collectAxioms` over every constant (6,853: 3,209 theorems and 2,752 definitions)
  finds only `propext`, `Classical.choice` and `Quot.sound`.
- No Rust code changed, only the version; CI runs the Rust builds and tests.

### Added (0.3.30)

- **The syntax and typing of v0.13 in Lean** (W6 slice 4a, the first of five parts). The constructs of v0.13 are part of the one syntax and the one typing of the
  development, not a second copy:
  - the types `snd τ`, `rcv τ` and message types `msg τ σs`; a send with capabilities, a
    receive that binds promise variables, `on … then … else`, `group`, and `ν` binding a
    channel with its two ends;
  - their typing rules (§2.5 of v0.13), with the ends as names of their own;
  - a receive's promise variables are binders: they are not free capabilities, and a
    capability substitution leaves them alone, as a value substitution leaves the received
    variable alone.
- **Every static lemma holds for them**: Lemmas 1 to 4, weakening, strengthening,
  instantiation (Lemma 10(a)), renaming, closedness, realization and the obligations of a
  process. Each induction over the typing has the five new cases. Lemma 2(i) is now
  proved in a form where the substitution varies under binders (`Typed.csubst_gen'`).
- **Regression cases first** (`Regression13.lean`): the bound promise variable, a promise
  that the receive's body must fulfil (a body `0` is not typed), and the ends of `ν` (a
  send on the send end is typed, a receive on it is not).

### Changed (0.3.30)

- **Theorem 2 of v0.12 assumes the fragment of v0.12** (`State.V12`). The typing now covers
  v0.13 and the step relations do not yet, so a typed task can be a v0.13 process without
  a v0.12 step. That v0.12 steps keep a state in the fragment is register D17. Progress for
  v0.13 is the fourth part. No other theorem changed: Theorems 1, 3, 4 and 5 and Corollary
  1.1 speak of v0.12 steps.
- Register D16: Theorem 4 and Corollary 1.1 for the calculus of v0.13 are not part of this
  slice.

### Verified (0.3.30)

- I ran these on the final sources, on studio1. `lake build` builds 134 jobs with no
  warning. No `sorry`, `admit`, `native_decide` or `axiom` occurs outside `Open.lean`.
- `Lean.collectAxioms` over every constant of the development (6,219 constants: 2,959
  theorems and 2,482 definitions) finds only `propext`, `Classical.choice` and
  `Quot.sound`.
- No Rust code changed, only the version; CI runs the Rust builds and tests.

### Added (0.3.29)

- **Corollary 1.1 for every execution** (`proofs/StreamLog/Lifting.lean`, register D15),
  the lifting (L1)–(L3) in Lean. `0.3.12` proved the corollary for executions that carry
  the tracked call under the freshness convention. Now every execution has such a
  tracking: the convention restricts the bookkeeping, not the executions.
  - **Every rule rewrites the head** (`lstep_body`, the converse of `bstep_sound`). A step
    of the represented process `B ▹ P[x̄ ↦ r̄]` is a step of the body that applies its
    substitution to the continuation, when the body is not `0` and can return. So every
    step of the task except R-ERROR is a step of the call (`tstep_own`). Its new
    variables are fresh for the process, but maybe not for the tuple.
  - **The lifting** (`UExec.lift`): every execution prefix of that kind has a tracked one
    through the same states.
    - The specification lifts by choosing another new variable, which gives the same task
      up to a renaming. With tasks as raw terms, the mechanization instead moves the
      tuple's variables that occur neither in the body nor in the continuation above
      every variable in sight (`Subst.apart`).
    - That leaves the represented task, and so the state, as it is. It keeps the
      invariant of the corollary (`TGood.reapart`), because the obligations of the body
      lie in the body (`Typed.obl_vars`).
    - The two tuples agree on every variable of `P`.
  - **The statement** (`corollary1_1_every`): for every such execution that returns, the
    conclusions of the corollary hold for the return map of the lifted tracking, which
    represents the same final task.
  - **Hypotheses.**
    - `Program.Ok`, as before.
    - For `tstep_own`, the conditions of §1.7 under which the sketch's
      `(B ▹ P')θ' = Bθ' ▹ P'θ'` holds: the binders of the body apart from the
      continuation, no promise variable in the continuation, and the substitutions of the
      body's steps leaving the binders of `P` alone.
    - (L2), uniqueness up to renaming, is not needed for the conclusions and is not
      mechanized.

### Changed (0.3.29)

- **ROADMAP, *Decided*, item 38: all proofs before `0.4.0`** (the owner, 2026-12-18). The
  release waits until the process layer is proved for v0.13 as well: Lemma 11 and
  Theorems 1 to 3 with ends, capabilities in messages and groups, and Theorem 3(c) with
  clause (iii) of fairness, each part pushed on its own.
- `corollary1_1` is now derived from `corollary1_1_of`, which takes any execution along
  which the invariant of the sketch holds.

### Verified (0.3.29)

- I ran these on the final sources, on studio1, while ManyTalk's timed runs held the Mac.
  `lake build` builds 132 jobs with no warning. No `sorry`, `admit`, `native_decide` or
  `axiom` occurs outside `Open.lean`.
- `Lean.collectAxioms` over every constant of the development (5,923 constants: 2,814
  theorems and 2,371 definitions) finds only `propext`, `Classical.choice` and
  `Quot.sound`.
- No Rust code changed, only the version. I ran no Rust build or test for this push; CI
  runs them.

### Changed (0.3.28)

- **ROADMAP, *Decided*, item 37: a tune-in at startup** (the owner, 2026-12-18). Since
  where a GPU pays depends on the machine (below), `xpu` keeps the GPU first for dense
  rounds until 1.0, with no fixed size limit; after 1.0 (*Engines that scale*) the runtime
  measures the CPUs, GPUs and NPUs it finds when it starts and sets the scheduler's basic
  routing parameters from that.

### Measured (0.3.28)

- **The dense plan on the Linux machine** (x1: AMD Threadripper PRO 9985WX, 128 threads;
  NVIDIA RTX 4090), timed 2026-12-18 11:55–12:02 under ManyTalk's `LINUX-MEASURING`, the
  machine idle (load 0.00 at the start); the same command and build as on the M4 Max
  (`0.3.27`), the median of 5; the raw output is kept with the plans. Rounds alone (the
  whole of `ext(p)` in brackets):

  | Graph, n | joins, `cores` | dense, `cores` | dense, `opencl` | dense, `cuda` |
  | --- | --- | --- | --- | --- |
  | ring, 512 | 0.148 s (0.197) | 0.005 s (0.026) | 0.007 s (0.029) | 0.004 s (0.026) |
  | ring, 1024 | 1.524 s (1.700) | 0.021 s (0.076) | 0.015 s (0.071) | 0.012 s (0.062) |
  | ring, 2048 | 11.598 s (12.716) | 0.091 s (0.335) | 0.047 s (0.295) | 0.041 s (0.276) |
  | ring, 4096 | over the row limit | 0.447 s (1.493) | 0.159 s (1.123) | 0.142 s (1.116) |
  | ring, 8192 | over the row limit | 2.675 s (6.707) | 0.704 s (4.876) | 0.668 s (4.439) |
  | random, 1024 | 1.113 s (1.202) | 0.012 s (0.053) | 0.011 s (0.055) | 0.008 s (0.051) |
  | random, 4096 | over the row limit | 0.315 s (1.216) | 0.111 s (0.928) | 0.094 s (0.948) |
  | random, 8192 | over the row limit | 1.644 s (5.190) | 0.399 s (3.967) | 0.377 s (3.793) |

  The dense plan's rounds on `cores` are 73 times faster than the joins at 1024 constants
  and 127 times at 2048 (on this machine the joins are five to six times slower than on the
  M4 Max). The GPU is level with `cores` up to 512 constants and faster from 1024 on: 1.75
  times at 1024, 2.2 times at 2048, 3 to 4 times at 4096 and 8192 (rounds). So where the GPU
  starts to pay depends on the machine: from about 1024 constants here, from about 4096 on
  the M4 Max, where the GPU's fixed cost per product is higher against faster cores. With
  the GPU first, as `xpu` places the products, the M4 Max loses at most about 30
  milliseconds below 2048 constants, while a threshold of 4096 would cost this machine up to
  2.2 times in the rounds at 1024 to 2048. Where the time is seconds, the GPU is the fastest
  on both machines.

### Measured (0.3.27)

- **The dense plan against the joins**, timed on the M4 Max (2026-12-18, 10:00–10:06, a
  slot granted by ManyTalk, the machine silent; `streamlog bench --dense
  256,512,1024,2048,4096,8192 --runs 5`, the median of 5; the raw output is kept with the
  plans). The linear closure of a *ring* of 16 parts (17 rounds) and of a *random*
  relation of 5 % of the pairs (3 to 5 rounds); every plan and device gave the same rows,
  rounds and inferences. Times of the rounds alone (the whole of `ext(p)`, which codes and
  decodes the rows, in brackets):

  | Graph, n | joins, `cores` | dense, `cores` | dense, `metal` | dense, `opencl` | dense, `ane` |
  | --- | --- | --- | --- | --- | --- |
  | ring, 1024 | 0.313 s (0.371) | 0.014 s (0.058) | 0.038 s (0.080) | 0.042 s (0.085) | 0.022 s (0.064) |
  | ring, 2048 | 2.036 s (2.273) | 0.066 s (0.245) | 0.074 s (0.250) | 0.082 s (0.261) | 0.077 s (0.260) |
  | ring, 4096 | over the row limit | 0.309 s (1.015) | 0.253 s (0.973) | 0.280 s (1.048) | 0.465 s (1.201) |
  | ring, 8192 | over the row limit | 1.853 s (4.836) | 1.187 s (4.323) | 1.257 s (4.557) | 5.652 s (9.106) |
  | random, 1024 | 0.229 s (0.269) | 0.010 s (0.047) | 0.031 s (0.070) | 0.035 s (0.074) | 0.008 s (0.047) |
  | random, 4096 | over the row limit | 0.229 s (0.877) | 0.148 s (0.820) | 0.169 s (0.822) | 0.152 s (0.811) |
  | random, 8192 | over the row limit | 1.443 s (4.186) | 0.502 s (3.264) | 0.555 s (3.415) | 0.955 s (3.699) |

  What it shows. The dense plan beats the joins wherever both run: on `cores` the rounds
  of the ring take 22 times less time at 1024 constants and 31 times less at 2048, the
  whole of `ext(p)` 6 and 9 times less; from 2048 constants (random) and 4096 (ring) the
  joins no longer fit under the engine's limit on the rows of a table, and the dense plan
  still finishes in seconds. Among the devices: up to 1024 constants `cores` and the
  Neural Engine are the fastest, and the GPUs, which pay for moving the matrices, are
  several times slower (as the owner expected); at 2048 all are close; from 4096 on the GPU
  is the fastest (its rounds 1.6 to 2.9 times faster than `cores` at 8192). The Neural
  Engine beats `cores` on the random relation (4096: 0.152 s against 0.229) and loses on
  the ring (0.465 s against 0.309; at 8192 5.7 s against 1.9), whose matrices are sparser:
  `cores` skips the empty rows, Core ML multiplies everything, and at 8192 a product takes
  it about 330 ms. So the fixed order of `xpu` (GPU, then the Neural Engine, then `cores`)
  is right from 4096 constants on, wrong below 2048, where `cores` should come first, and
  the place of the Neural Engine depends on the density of the rounds. At these sizes the
  coding and decoding of the rows takes most of the whole of `ext(p)`. Not timed yet: CUDA
  (x1).

### Fixed (0.3.27)

- **The test of eager inputs depended on when the input line arrives.** On CI's Windows
  runner the line came after the computation, so the outputs came in the other order,
  which eager inputs allow (with `0.3.26` nothing is lost then; before, the run lost
  `out!7`). Now an eager run must give both outputs, and of up to ten runs one must show the
  input taken during the computation, which on the parallel runtime is ten times longer.
  Passed on the Mac and five times on four CPUs of the Linux machine under load.

### Added (0.3.27)

- **`streamlog bench --dense <sizes>`** (`--parts`, `--density`): only the dense part, the
  dense plan (forced) on each device against the joins on `cores`, on a ring and a random
  relation of each size; every plan and device must agree; the median time of the whole of
  `ext(p)` and of its rounds.

### Verified (0.3.26)

- On the M4 Max (macOS 27.3), `verify.sh full devices`: clippy, 387 tests, 367 cases on PIM
  and on every device (`ane` included), PSI 357, every device check, 18 generated-program
  tests. On x1 (RTX 4090), `verify-linux.sh all`: 385 tests, 367 cases on every device,
  every device check, 16 generated-program tests, loom. On ds0 (two RTX 5090),
  `verify-windows.ps1 full devices`: 385 tests, 367 cases on every device (`cuda`,
  `cuda:1`, `opencl`), every device check, the generated programs. `fmt` failed on the Mac
  and on ds0 only on a line of a test, then passed. All green.
- `device check <d> --dense-max`: `ane` 1331 s, `metal` 5.5 s, `cores` and `cpu` 1.8 s on the
  M4 Max; `cuda` 1.8 s, `opencl` 2.1 s, `cores` 3.4 s, `xpu` 7.0 s on x1; `cuda`, `cuda:1`
  1.2 s and `opencl` 1.3 s on ds0. Untimed: the machines were not silent. On the Neural
  Engine one product took 22 ms at 4096, 310 ms at 8192 and 88 s at 16,384 (Core ML's plan
  says Neural Engine at every one of these sizes); the conversions to fp16 and back take
  milliseconds. `xpu` puts every GPU first, so it does not meet this.

### Fixed (0.3.26)

- **`--inputs eager` lost outputs and ended runs with status 4.** The parallel runtime
  reports quiescence each time no task can move; with eager inputs the run loop offers an
  input as soon as it is read, so an input read after the report and before the loop
  reached it made the report stale. Taken as quiescent, it read the end of the input and
  ended a run that was still going ("the state was not quiescent"), its last outputs lost.
  With a computation short enough that its output and the report came before the input
  line, that happened on every run (400 of 400 on the Linux machine, with the input given
  at once); with a long one only under load (the test of `0.3.13` failed once there, and
  128 runs at a time lost the input in 4,287 of 5,120). Now a report of quiescence is taken
  only if the runtime is still quiescent when the loop reads it; otherwise the runtime
  reports again. After the fix: 0 of 1,600 runs and 0 of 5,120 under that load; a new test
  fails on every run without it.

### Added (0.3.26)

- **The device `ane`** (A8, W5; `docs/device-abi.md`, *Products elsewhere*): on a Mac with
  Apple silicon and macOS 14.4 or later, `cores` with the products of the dense plan on
  the Neural Engine, through Core ML and nothing below it. The program,
  `cast(greater(matmul(a, b), 0), fp16)`, is written as the bytes of Core ML's model format
  by `streamlog` itself, one per size class (a multiple of 512), compiled from a file that
  is removed once the model is loaded; Core ML is reached through the Objective-C runtime
  and loaded with `dlopen`, its completion handlers are blocks written by hand, and there
  is still no dependency. Exact on every compute unit by the positivity of the sums.
  `MLComputePlan` is read for each size: on the development machine it plans the product
  on the CPU at 512 and on the Neural Engine from 1024 on, and only those sizes count as
  the Neural Engine's (`Multiplier::takes`). `device check ane` prints the plan. The
  Objective-C plumbing that Metal had is now shared (`objc.rs`).
- **Placement of the products** (`datalog::evaluate_placed`, `Multiplier`, `Products`,
  `WithProduct`): on `xpu` the dense rounds go to the first of its GPUs, then `ane` where
  Core ML plans that size on the Neural Engine, then `cores`; on one device, to that
  device. `streamlog plan` names the device of the products (`DenseReport`). A fixed order:
  placement by measured cost comes after 1.0.
- **`device check --dense-max`**: the case at the size limit of the dense plan, 16,384
  constants: a product whose result is known in closed form (rows of the first matrix
  empty, one bit, or all ones, the longest sums of the Neural Engine) and the dense closure
  of 256 cycles of 64 constants (1,048,576 rows, 8 rounds). Every `device check` now also
  multiplies once at 1100 constants against `cpu`, a size where Core ML plans the Neural
  Engine.
- **Contract case C14**: a recursion over 256 constants whose rounds are products, so that
  `conform --device <d>` runs the dense plan on every device; its event, `out!256`, is the
  reference machine's.
- Tests: the products go to the first multiplier that takes them, or to the component's own
  device (`streamlog-delta`); `ane` conforms where there is a Neural Engine; `xpu` puts the
  products of a closure over 300 constants on the first device of its order.

### Changed (0.3.25)

- **README, *What the language has*: one line per entry**, each linked to its section of the
  new `docs/features.md`, which holds the detailed descriptions the entries used to carry
  (the owner, 2026-12-18), and gains the entry the list lacked: failure and capabilities
  (v0.13: channel ends that close, promises in messages, groups).

### Verified (0.3.25)

- `device check` with `sl_product` and the dense rounds, and the tests of `streamlog-delta`'s
  devices and evaluations: on an RTX 4090 under Linux (`cuda`, `opencl`, `host`, `cores`,
  `xpu`), on two RTX 5090 under Windows (`cuda`, `cuda:1`, `opencl`, `cores`), and on an
  Apple M3 Ultra (`metal`, `cores`, `xpu`). All green. On x1, `verify-linux.sh all`: fmt, clippy, 381
  tests, 366 cases on PIM and every device, PSI 356, every device check, 14
  generated-program tests, loom (clippy after grouping a hex literal's digits).

### Added (0.3.25)

- **The device primitive `product`** (A8, W5; `docs/device-abi.md`): the Boolean product of
  two bit matrices of `n` constants, `n` rows of `⌈n/32⌉` elements whose bits read in order
  are the columns in canonical order. On `cpu` as the oracle, on `cores` by rows over the
  threads, and as the seventeenth kernel, `sl_product`, one index per element of the
  result, on `host`, Metal, OpenCL and CUDA. `device check` compares it with `cpu` at sizes
  on both sides of a multiple of 32, sparse and dense, with the padding bits of both inputs
  set at random; two new injected faults (a row of the second matrix one too far, the
  padding of the result left) are caught (29 faults).
- **The dense plan of `ext(p)`**: a component of one binary predicate whose recursive
  clauses are `p(x, z) :- p(x, y), e(y, z)`, the mirror `p(x, z) :- e(x, y), p(y, z)` or
  `p(x, z) :- p(x, y), p(y, z)` (two products a round, `Δ·P ∨ P·Δ`, so that it stays
  semi-naive) evaluates the base clauses as the joins do, then each round as products on
  the device and the new pairs, those not known, on the host. Its constants are numbered
  in the order of their codes, so the bits come back as rows in canonical order without a
  sort. Rows, rounds and inferences are those of the joins: an inference is counted for
  every pair a join would have produced. `Rules::dense`: by default the plan is taken for
  256 to 16,384 constants with at least one pair in 32 among the rows multiplied;
  `streamlog plan` and `--bulk-report` say `dense, n = …`. No speed is claimed before the
  timed run.
- Tests: the three shapes alone and together, at 1 to 70 constants and three densities, on
  `cpu`, `cores`, the host kernels and spread over the three, equal to the joins in rows,
  rounds and inferences, and the plan taken; a rule of another form keeps the joins; an
  injected fault (the square without `P·Δ`) is caught. `device check` runs a dense round
  every tenth round, forced dense, against the definition and the joins.
- Not yet: the Neural Engine through Core ML, a case at 16,384 constants, the placement of
  dense rounds (GPU, then the Neural Engine, then `cores`), and the timed run (all but the
  timed run came with `0.3.26`).

### Verified (0.3.24)

- On x1 (RTX 4090), `verify-linux.sh all`: fmt, clippy, 379 tests, 366 cases on PIM and on
  every device (`cuda` and `opencl` included), PSI 356, every device check, 14
  generated-program tests, loom. All green. Again with the agent: the same counts, all green.

### Added (0.3.24)

- **Record and replay of every program** (C39, W4; W3's record of host replies): programs
  with v0.13's ends, capabilities in messages and groups, and so every program that uses
  the module `host` (its server runs in a group; its replies are inputs of the record), are
  recorded and replayed; `run --record` no longer refuses them. Whether a channel is closed
  or abandoned depends on when tasks drop names, so the replay searches: a step that drops
  no name for good (`held_names`) is taken at once; a step that does waits until nothing
  else can move, so that every decision sees the names held as long as possible; then each
  is tried in turn, depth first, every visited state remembered, the books log's `drop`
  entries ordering the tries (a hint, never a requirement). The summary counts the choices
  (`(22 choices of a dropping step)` for the hub on 16 workers, 46 for the workflow).
- **The agent of the *Outlook*** (W7), `examples/knowledge/agent.kl1`, with a stand-in for
  the model: its proposals (input lines) are tool calls; each is a bulk query for the
  reasons to refuse it (not an owner, frozen, a frozen system depends on it), against the
  memberships the agent holds; an allowed call runs as a group, a tool that fails is
  rolled back, and a granted access becomes a membership the next proposals are decided
  on. `streamlog test` holds it to its trace on both machines (16 runs); its recorded run
  replays (324 steps, 23 choices of a dropping step). Not yet in it: a deadline per call
  (the workflow's, with the host) and a budget for a group (not in v0.13). Found: `explain`
  cannot take a relation as a literal argument, so a refusal decided under the agent's
  memberships cannot be explained from the command line (register C43).
- Tests: a stream that ends, a send to nobody, a failing group, the hub, the workflow
  with the host and the agent, each recorded on 1, 4 and 16 workers and replayed. A fault in the runtime
  (a send on an end that never sees abandonment) is caught: the faulty run deadlocks
  after a send to nobody, and the replay names that send as the step it cannot follow.

### Added (0.3.23)

- **The browser page is online** at <https://bojingler.github.io/StreamLog/> (C6, the
  owner's decision of 2026-12-17): `pages.yml`, run for `v0.3.0` at 23:11, fetched the
  release's `streamlog-0.3.0-web.tar.gz`, checked it against its `.sha256` and deployed it;
  the page, its worker and the module are served (`application/wasm`). It is 0.3.0's
  reference machine (specification v0.12.1); 0.4.0's page follows with that release.

### Verified (0.3.23)

- On x1 (RTX 4090), `verify-linux.sh all`: fmt, clippy, 379 tests, 366 cases on PIM and on
  `cpu`, `rows`, `host`, `cores`, `opencl`, `cuda` and `xpu`, PSI 356 (B46 under every
  interleaving), every device check, 14 generated-program tests, loom. All green.

### Changed (0.3.23)

- **Specification v0.13.2** (draft of 2026-12-17), which corrects erratum E6 (`spec/ERRATA.md`;
  register C35): §3 allowed a send on an abandoned channel only to fail, §5 let an
  implementation notice abandonment late. A channel is now *plainly abandoned* when neither
  `c` nor `c⁻` occurs anywhere in the state; there a send fails, always (the new control
  B46). Where a receive end survives out of every task's reach, R-SEND applies beside
  R-SEND-GONE, its message dropped by settling, and a new clause (iii) of fairness says no
  channel takes such sends for ever (R39). `streamlog --version` names v0.13.2.
- **The reference machine** gives a task its second step there: `Machine::alternatives`
  lists both, `step_with` takes one, and `enabled` names R-SEND-GONE, which every
  scheduler of `ref run` takes (fair by clause (iii)). `ref explore` follows both, and its
  search for a fair run that never ends leaves out an R-SEND taken at an abandoned
  channel. The workspace server's stepper shows and takes either (`R-SEND-GONE or R-SEND`).
- **The parallel runtime** is unchanged: it decides abandonment exactly at every send on an
  end, which v0.13.2 allows, and since 0.3.21 a send releases the names it drops in its
  own critical section, as §5 now asks.
- Tests: R39 and B46 on the reference machine under every interleaving, and a sender that
  loops on an abandoned channel has no fair run that never ends; B46 in
  `conformance/controls/cases-v013.txt` on both machines (366 cases on PIM, 356 on PSI).

### Added (0.3.22)

- **A workflow that publishes the browser page on GitHub Pages** (`.github/workflows/pages.yml`,
  C6, owner 2026-12-17 18:22): started by hand for a release, it fetches the release's
  `streamlog-<version>-web.tar.gz`, checks it against its `.sha256` and deploys exactly
  that. Not yet run: GitHub starts it only from `main`.

- **`run --inspect <ms>`**, the inspector on the command line (W4): every `<ms>`
  milliseconds, at least, the run is held at its workers' safe points (`Machine::hold`),
  standard error gets every task with its status, where it stands and what it waits for,
  and the run goes on. No signal is needed, so the command line keeps its zero
  dependencies and no `unsafe` code. Test `inspect_lists_the_tasks_of_a_run_as_it_goes`.

### Changed (0.3.21)

- **A send books what it drops in its own critical section** (C39, P1), as a receive
  already did: a send that is the sender's last use of `c` or `c⁺` no longer leaves the
  name booked as held until the sender's next transition, while another task may already
  have taken the message. The books are now late only by steps whose effects stay inside
  the task (`streamlog_pim::holders`). In a race, a send on `c⁺` after another task's last
  send on `c` can now fail with `closed` where it went through before; the reference
  machine allows both, in their order.
- **The books log of a recorded run** (C39, P2, P3): in programs that keep books, `run`
  with recording (`Config::recording`) lists every loss of names (`drop`) and every
  decision read from the books (`held`, `gone` at a send on an end, `end` at a receive or
  `on` that finds the channel closed) in the order of the books' lock, and the futures
  each task allocated. The replay that reads them is next; `run --record` still refuses
  such programs (status 69). Design: a dropping step of the reference machine is taken at
  its entry, a decision at its own.

- README: a paragraph on runs you can check (record and replay, task names, counters, the
  batches), the inspector of the workspace server, and two rows of the status table for
  the tools of 0.4 so far and its programs.

### Verified (0.3.22)

- With `run --inspect`, on studio1: fmt, clippy, 377 tests, PIM 365 and PSI 355 cases,
  loom 13, all green.
- The same sources (b27bbbd) on Linux and Windows with their GPUs, the first check on
  NVIDIA hardware since `0.3.0`: on x1 (RTX 4090) `verify-linux.sh all`: 377 tests, 365
  cases on PIM and on `cpu`, `rows`, `host`, `cores`, `opencl`, `cuda` and `xpu`, every
  device check, 14 generated-program tests, loom; on ds0 (two RTX 5090)
  `verify-windows.ps1 full devices`: the same, `cuda:1` included. All green.

### Verified (0.3.21)

- On the final sources of the runtime's change: fmt, clippy, 376 tests (the books log's
  test among them, also five times alone), PIM 365 and PSI 355 cases, loom 13, all green.

### Added (0.3.20)

- **`examples/pipeline.kl1`: a pipeline whose slow consumer holds its producer back** (W7,
  the first of 0.4's *Programs that must run*).
  - A producer, a squaring stage and a consumer that adds up the digits of each square
    are joined by mailboxes of two messages.
  - A full mailbox holds the stage before it at its send, so no mailbox grows however
    large the input is.
  - Its `% events:` hold it on both machines (`streamlog test examples`). With 20,000
    numbers on 8 workers, `run --counters` showed 33,590 turns that ended in a wait
    queue, against 41,392 turns in all.
  - A recorded run replays on the reference machine.

- **`examples/workflow.kl1`: a workflow with a deadline and a compensation** (W7).
  - A trip is booked in steps, a hotel and a flight, as members of a group (v0.13), with
    a judge and a deadline.
  - If every step is confirmed in time, the judge cancels the deadline's alarm and the
    group ends `std::done`.
  - If the alarm fires first, the judge fails, the group removes the step not yet
    confirmed, and the supervisor outside cancels every booking that was confirmed.
  - On both machines with the real host: the first trip is booked without waiting for
    its 2 s deadline, and the second times out at 0.3 s and its hotel is cancelled,
    about 0.4 s in all. The run is error-free: the judge's failure and the host
    server's are caught.
- **`examples/hub.kl1`: a publish and subscribe hub** (W7).
  - Subscribers hand the hub a send end and a topic. A subscriber leaves by letting go
    of its receive end, and the hub's next delivery to it then fails (R-SEND-GONE).
  - So each delivery runs in a group of its own: a failed one is caught, the hub drops
    that subscriber and goes on.
  - When the hub stops, every subscriber's stream ends, and the subscribers report what
    they got.
  - Its `% events:` hold it on both machines: `caught(closed)` once, for the
    subscriber that left, and then the two reports.
- **`examples/circuit.kl1`: a discrete-event simulation of a logic circuit whose gates
  consult tables and rules** (W7), a full adder. Each gate is a task that answers a
  change of an input with the event its output will see. It looks up its truth table
  and its delay, both tables. Which wires are reported is a rule: those that feed no
  gate, a negated call over the table of connections. A scheduler keeps the events in time order and sends each
  to the gates its wire feeds. When no event is left, it lets go of the gates' channels,
  and each gate ends at the end of its stream. The trace (`s` rises at 3, `cout` at 4,
  `s` glitches at 6) holds on both machines, 51 runs. The glitch has no width: two
  changes of `x1` at the same time both pass through the second xor, as transport
  delays keep every pulse.
- **`examples/knowledge/authz-service.kl1`: an authorization service whose relationships
  change while it answers** (W7, one of the four of *All three at once*).
  - These are the rules of `authorization.kl1`, with the membership of users and groups
    as a set value that the service task holds and replaces as members join and leave.
  - Each check is an `@gpu all` over the rules with that set as a relation argument.
  - Its trace (eve gains the documents by joining staff and loses the lobby by leaving
    the guests; bob loses everything by leaving staff) holds on both machines, 26 runs,
    and on the devices `cores` and `metal`.
- **Cancellable timers in the module `host`**, as the owner decided for 0.4 (no language
  change). `host::alarm(K, Ms, Name, F!)` binds `F` to `host::fired(t)` or to
  `host::cancelled`, and `host::cancel(K, Name)` answers every pending timer of that name
  at once. Without them a deadline either failed a group whose work was done in time (the
  losing timer's send meets R-SEND-GONE) or held the workflow for its full deadline
  (`plans/0.4-w7-programs.md`). Whether the language should give a group a deadline is a
  question for the specification's author (v0.14, register C42).

### Verified (0.3.20)

On Apple silicon under macOS, with Rust 1.100.1, capped at 16 jobs while ManyTalk built
LLVM on the same machine:
- `cargo fmt --check` and `clippy -D warnings` are clean, and 375 tests passed, the
  workflow's on both machines with the real host among them.
- `streamlog conform` on PIM judges 365 cases with 0 failed, on PSI 355 with 0 failed.
- The loom model check passes: 13 programs.
- The hub, the circuit and the authorization service, added after that run (examples
  and documents only): `streamlog test` passes each on both machines (51, 51 and 26 runs),
  and so does the examples test (6).
- Again on the final sources, with all of the above, the server's counters and the
  inspector: fmt, clippy, 375 tests, PIM 365 and PSI 355 cases, and loom, all green.

### Changed (0.3.20)

- **The inspector, in the workspace server** (W4): the tool `inspect` lists every task of
  a live run paused between calls. It gives each task's status, where it stands, the
  mailbox it waits on and how full that is, and the owner of the future it waits for.
  The run goes on with the next call. The parallel runtime's tasks are all at safe
  points between calls, so the list is consistent. Each machine describes a task in its
  own words, and both name it as the reports do.

- **The workspace server's live runs on the parallel runtime count** what they do. `stop`
  returns the counters, as `run --counters` reports them, in its text and as the field
  `counters` (W4). A run on the reference machine has none (`null`).

- The programming skill teaches three patterns of v0.13 that these programs needed
  (`references/idioms.md`, section 15):
  - telling readers "no more" by letting go of the send end;
  - a group per delivery, since a send to a channel nobody can receive from fails;
  - a deadline that races the work, with the loser's message always taken.

- **The host's server runs in a group of its own.** A client removed by a group of the
  program (R-KILL) leaves the server's stream marked `aborted`, and the server, reading
  to its end, would fail the run with `err(poisoned(aborted))` (R-ON-ERR, as the
  specification wants for a task outside groups). In its own group that failure is
  caught: it shows as `caught(poisoned(aborted))` and is no error of the run.

### Added (0.3.19)

- **Record and replay** (W4; `docs/syntax.md`, *Record and replay*).
  `streamlog run --record <rec>` writes what the parallel runtime did, and `streamlog
  replay <file> <rec>` runs the reference machine along it. It checks that the run is
  one of the specification's executions, and validates every state.
  - **The record is text.** It holds:
    - the order of the R-SEND and R-RECV steps on each channel, with the task of each;
    - the visible events in their order, each with its task;
    - the channels each task allocated;
    - the exit status.
    Tasks are named by their paths (0.3.18). No other step needs an entry: every other
    step commutes with the other tasks' steps, and futures are bound once.
  - **Recording appends under locks the runtime already takes:** the channel's for its
    steps, the trace's for events (`Shared::emit` now names its task). Nothing is added
    to a run without `--record`.
  - **The replay** takes local steps freely, task by task, and channel steps and visible
    events only in the recorded order. It pairs the runtime's channel numbers with the
    reference machine's names by each task's allocations, which a sequential task makes
    in program order on both machines. It ends at the recorded outcome, or at the wait
    of a run that ended for want of input.
  - **Shown to catch faults:** a last-in-first-out mailbox injected into the runtime makes
    the replays of `sieve.kl1` and `bank.kl1` fail. Both faulty runs had printed wrong
    results with status 0. (`hamming.kl1` replays anyway: its mailboxes never hold two
    messages.)
  - **The differential test now replays every run it makes** (C40). The replay lives in
    `streamlog_psi::replay`, which takes the reader of recorded inputs from its caller.
    Each of the 4 runs of each generated concurrent program is recorded and replayed,
    besides the search for an execution (`admits`) as before. At
    `STREAMLOG_PROPERTY_RUNS=2000` all 8,000 records replay. Neither check catches the
    LIFO fault in the generated programs: a later message overtakes an earlier one
    visibly only when one task sends both and the receiver shows them, which these
    programs rarely do.
  - **Not yet:** programs with v0.13's ends, capabilities in messages or groups are
    refused (status 69; C39 in the register).
  - **Tests:** runs that complete, fail, deadlock and wait for input, three times each,
    all replay. A record with two events swapped fails. A v0.13 program is refused.

### Verified (0.3.19)

On Apple silicon under macOS, with Rust 1.100.1:
- `cargo fmt --check` and `clippy -D warnings` are clean, and 374 tests passed.
- `streamlog conform` on PIM judges 365 cases with 0 failed, on PSI 355 with 0 failed.
- The loom model check passes: 13 programs.
- Six examples, three recorded runs each, all replay. With the LIFO fault injected, the
  replays of two of them fail.
- After the replay moved into `streamlog_psi` (C40), the full run again: fmt, clippy,
  374 tests, PIM 365 and PSI 355 cases, and loom.

### Changed (0.3.18)

- **The parallel runtime names its tasks as the reference machine does**, by the path by
  which each came to exist (§3.1): `0`, `0.L` and `0.R` from R-PAR, `s<k>` for the k-th
  task a task spawned or made in a new group. The deadlock report and the report of an
  interrupted run use these names, so the reports of `run` and `ref run` name the same
  task alike; before, `run` numbered its tasks in the order it made them.
  - `Task::path` and `Task::spawned`; `Remaining::id` is the path.
  - This is the first step of record and replay (W4, `plans/0.4-w4-tools.md`), which
    names tasks so on both machines.
  - A test runs a deadlock with tasks from R-PAR, R-SPAWN and a spawn in a spawned task
    five times on each machine: the names agree every time.
  - The run-and-test skill's example report and `docs/syntax.md` (*Task names*) say
    how to read them.

### Verified (0.3.18)

On Apple silicon under macOS, with Rust 1.100.1:
- `cargo fmt --check` and `clippy -D warnings` are clean, and 373 tests passed.
- `streamlog conform` on PIM judges 365 cases with 0 failed, on PSI 355 with 0 failed.
- The loom model check of the wake protocol passes: 13 programs. It is now part of every
  verification, after 0.3.17's miss.

### Added (0.3.17)

- **`streamlog run --counters`** (W4): at the end of the run, whatever ended it, standard
  error says what the run did.
  - It reports transitions and turns, and tasks that ended.
  - It reports how turns ended: waiting in a queue, parked on an environment channel, or
    at a bulk query.
  - It counts calls and spawns per procedure, messages per channel (counted by the name
    of their `ν`), and outputs per environment channel.
  - Each worker counts in a thread-local table and adds it to the totals when it ends:
    no lock and no atomic on the way. A run without the option counts nothing.
    (`streamlog_pim::counters`, `Config::counters`, `Machine::counters`.)
- **`streamlog run --batches`** (C28, W4): at the end, a line per batch of `@gpu all`
  requests: the device, the requests by predicate, and why the batch was formed (`when
  full`, `after the timeout`, `when the workers were idle`).
  - The batcher keeps these lines only when asked (`Batcher::keep_view`,
    `Config::batches`, `Machine::batches`), so a service that runs for days does not
    accumulate them.
  - The test mode's batch record, which names each request, is unchanged.
- Tests: the bank example's calls, spawns and messages are fixed by the program, and the
  counters give them on 1, 4 and the default number of workers. Every request of a
  program with four bulk queries appears in exactly one listed batch, with and without
  `--batch 2`.

### Changed (0.3.17)

- `streamlog-gen` no longer depends on `streamlog-core`, which it never used. Cargo 1.100
  reports such a dependency.
- CI and the release workflow build with Rust 1.100.1, the toolchain the project is now
  developed with (1.99.1 before).

### Verified (0.3.17)

On Apple silicon under macOS, with Rust 1.100.1:
- `cargo fmt --check` and `clippy -D warnings` are clean, and 372 tests passed.
- `streamlog conform` on PIM judges 365 cases with 0 failed, on PSI 355 with 0 failed.
- The counters and batch tests passed three times each before the full run.
- CI's model check of the wake protocol failed on the first push of 0.3.17: the loom
  model (`model.rs`, built only under `--cfg loom`) builds a `Config` without the two
  new fields. With them added, the model check passes on Apple silicon: 13 programs.

### Verified (0.3.16)

On Apple silicon under macOS:
- The full run: 369 tests passed and one failed, and `streamlog conform` judged PIM 365
  and PSI 355 cases with 0 failed.
- The failure was the test that `fmt --ascii` prints only ASCII: the kept comments of
  example 3 contain `§` and `δ`. `--ascii` now keeps comments as written, and the test
  holds the program to ASCII and the comments to their text.
- Then `cargo fmt --check` and `clippy -D warnings` were clean, and the CLI tests (36)
  passed. A new test converts a program with a comment in every place between the
  syntaxes and back.

### Changed (0.3.16)

- **`streamlog fmt` keeps the file's comments** (C27, W4), in both syntaxes, so that a
  test converted between them keeps its `% events:` and `% input:` lines.
  - Each comment stands before the item that followed it in the source. The comments
    before the first token come first, and those after the last item come last.
  - A comment inside an item, or after it on its line, moves to before the next item.
    Blank lines are not kept.
  - What `fmt` prints converts back to the same comments, and a second conversion prints
    the same text.
  - `--expand` prints none. `--ascii` keeps them as written: it spells the program in
    ASCII, not the author's prose.
  - Built on the loader's places of items (`Sources::comments`, keyed as the checker's
    spots, plus `include n`, `header` and `end`) and a lexer that reports the comments
    it skips.
  - The skills said since 0.3.0 that `fmt` leaves comments out; they now say it keeps
    them.

### Added (0.3.15)

- **Files through the module `host`** (W3, slice 4): `host::read_file`,
  `host::write_file`, `host::append_file` and `host::list_dir`. Files are whole and in
  UTF-8, and a directory's names come sorted, so that runs agree.
  - Every failure is data: `host::failed("not allowed")`, `"not found"`, `"not UTF-8"`,
    `"a directory"`, `"permission denied"`, or the system's message.
  - **Nothing is granted by default.** `--allow-read <dir>` and `--allow-write <dir>`,
    each repeatable, grant a directory and everything below it. Writing does not grant
    reading.
  - A path must lie inside a grant both as written (`..` taken out) and with symbolic
    links followed, for reads and writes alike, so neither `..` nor a link leads out.
    A write through a link that leads nowhere is refused too, since it would create the
    file wherever the link points. A review of the check found that case before the
    push.
  - A path outside the grants is refused before it is looked up, so the reply does not
    tell whether it exists.
  - A granted directory that does not exist is a usage error (status 64).
  - A CLI test on both machines covers a granted read, a refusal outside, an escape by
    `..` and by a link (where the system lets a test make one), a write through a link,
    a write through a link that leads nowhere, a file that is not UTF-8, write, append
    and read back, a sorted listing, nothing granted, and writing without reading. `lib/tests/host.kl1` covers the shapes of the
    requests.

### Verified (0.3.15)

On Apple silicon under macOS:
- The full run, before the fix for links that lead nowhere: 369 tests passed, and
  `streamlog conform` judged PIM 365 and PSI 355 cases with 0 failed.
- After the fix: `cargo fmt --check` and `clippy -D warnings` clean, and the CLI tests
  (36) pass.
- The old fallback, put back, makes the file test fail. It writes a file outside the
  granted directory, through the link.

### Fixed (0.3.15)

- `docs/syntax.md` dated the module `host` 0.3.13; it came in 0.3.14.

### Added (0.3.14)

- **The library module `host`: the clock, timers, random numbers, arguments and
  environment variables** (W3, slice 3; `docs/syntax.md`, *Services of the host*).
  - `host::start(K)` spawns a server; `host::now`, `host::after`, `host::random`,
    `host::args`, `host::env` and `host::ask` go through it.
  - The module sends numbered requests `host::req(n, r)` on `host_out`. `run` and
    `ref run` answer each with `host::rep(n, y)` on `host_in`, as an input of the run:
    when the run waits, or at once with `--inputs eager`. A run that waits only for timers
    sleeps until the first is due.
  - The language does not change. StreamLog has no receive on two channels at once, so
    each request spawns a task that takes one reply from `host_in` and hands it to the
    server, which routes it by its number to the task that asked. A quick reply therefore
    never waits behind a slow one. The server ends when no task holds its channel any
    more (a closed channel, v0.13), so the run completes.
  - Options: `--seed n` repeats the random numbers (a run without it says which seed it
    used); `-- a b` passes arguments; `--allow-env` grants environment variables, which
    are otherwise refused with `host::failed("not allowed")`, as data.
  - `lib/tests/host.kl1` holds the server to its routing on both machines, with the
    replies given as inputs and the second request answered first. A CLI test runs every
    service on both machines with the real host.
  - Not as designed: one module `host` with one server instead of separate modules
    `clock`, `random` and `args`, and the host's side in the command line's crate
    (`crates/streamlog/src/host.rs`) instead of a crate of its own, until the C interface
    needs one (`plans/0.4-w3-host.md`).
- README: a paragraph on talking to other programs, with 0.3.13's `--io json` and
  `--inputs eager` and the module `host`, which it had not named.


### Verified (0.3.14)

On Apple silicon under macOS:
- The workspace tests: 368. In the full run 367 passed. The one that failed, the test
  that every name of a module is in its namespace, did not yet know a module's channels,
  which cannot be qualified. It now accepts channels that carry the module's name as a
  prefix (`host_out`), and passes. `cargo fmt --check` and `clippy -D warnings` are clean
  on the final sources.
- `streamlog conform` on PIM judges 365 cases with 0 failed, on PSI 355 with 0 failed.
- `lib/tests/host.kl1` passed 603 runs on both machines (`streamlog test --runs 40`,
  three times).

### Added (0.3.13)

- **JSON at the boundary: `streamlog run` and `ref run` take `--io json`.** The first slice
  of the host (W3, `docs/syntax.md`, *JSON at the boundary*).
  - Each output event is one line, `{"channel": "c", "value": v}`, and each input line
    is read in the same form, at the channel's payload type.
  - Values are mapped as `--write` maps them: a string is `"a"` at `string` and the
    constant `a` at a data type, and `0.25` and `{"rat": "1/4"}` are the same `rat`.
  - A line that is no such input is reported and skipped, as a line of text is.
  - With `--trace`, inputs (`"input": true`), errors and caught failures (as values of
    `std::error`) and the outcome are JSON lines too.
  - It is built from the existing reader and type check: a JSON input becomes the
    equivalent line of text (`streamlog_syntax::write::json_value_text`). On the output
    side, `--write`'s wrapper passes events through the new `Output::event`.

- **Eager inputs: `--inputs eager`** for `run` and `ref run` (W3, slice 2). An input line
  is offered as soon as a task receives on its channel, while the program can still move
  (§3.2, item 2), and not only when it waits.
  - Lines keep their order. At quiescence, a line for a channel on which no task
    receives is reported and skipped, as before.
  - Standard input is read on a thread of its own (`runs::stdin_queue`). The parallel
    runtime's loop offers the inputs that are ready between events. The reference
    machine asks its environment before each step (`Environment::ready`, which by default
    offers none).
  - The default stays `--inputs quiescent`, so that runs stay reproducible from their
    inputs (the owner, 2026-12-17).

### Changed (0.3.13)

- **A rational whose decimal does not end is `{"rat": "1/3"}` in every JSON StreamLog
  writes**, `--write`'s files included, and no longer the string `"1/3"`. A rational and
  a string now never look the same (the owner's decision on the host proposal,
  2026-12-17).
  - JSON tables read the tagged form, so a written file still reads back. They still
    read the old string form too.
  - The proposal had described constructors as `{"tag": …, "args": …}`. The mapping it
    meant to reuse, and which is kept, is `--write`'s one-member object, `{"f": [args]}`
    (`plans/0.4-w3-host.md`).


### Verified (0.3.13)

On Apple silicon under macOS, on the final sources:
- `cargo fmt --check` and `clippy -D warnings` are clean, and the workspace tests pass:
  367 passed, 0 failed. Two new CLI tests run on both machines: JSON at the boundary,
  and eager inputs, which are taken while a task still computes.
- `streamlog conform` on PIM judges 365 cases with 0 failed, on PSI 355 with 0 failed.

### Added (0.3.12)

- **Corollary 1.1 in Lean** (`proofs/StreamLog/Corollary11.lean`): ground outputs on normal
  return.
  - **The statement** (`corollary1_1`). Take a well-typed entry configuration with a task
    at `q(ē) . P` and a tracked execution prefix that returns. The final state is
    well-typed under a world that extends the entry world, and the task stands at
    `P[x̄ ↦ r̄ₙ]`. Every output actual becomes a variable-free value of its type, and the
    return map `[x̄ ↦ r̄ₙ]` realizes the post-call context. No maximality is assumed, and
    other tasks' steps may come in between.
  - **The tracking.** The steps of the body (`BStep`) name the substitution each one
    applies, to the process and to the tuple of entry variables alike. A step of the task
    carries its tracked call along (`OwnStep`, `TExec`) under the freshness convention.
  - **Soundness** (`bstep_sound`, `TExec.star`): a step of the body is a step of the
    represented process, so tracked executions are executions.
  - **The proof** is the invariant of the sketch (`CInv`): the body typed with the
    obligations `vars(out(ē)[x̄ ↦ r̄])`, and the tuple typed in the body's context. Every
    rule keeps it, by Lemmas 1, 4(iv) and 5, (U2), (U3) and F1. So do the steps of other
    tasks. At the return, (end) under an all-`ᵘ` context leaves no obligation.
  - **Hypotheses.** It rests on `Program.Ok` and on the tracking of the statement.
  - **Not yet proved:** the lifting (L1)–(L3), that every execution of the kind has a
    tracked one (register D15). It is next.

### Verified (0.3.12)

- On the final sources, `lake build` builds 130 jobs with no warning, and no `sorry`,
  `admit`, `native_decide` or `axiom` occurs outside `Open.lean`.
- `Lean.collectAxioms` over every constant of the development (5,813 constants: 2,757
  theorems and 2,344 definitions) finds only `propext`, `Classical.choice` and
  `Quot.sound`.
- No Rust code changed, only the version. I ran no Rust build or test for this push; CI
  runs them.

### Added (0.3.11)

- **The parallel runtime runs the ends and capabilities in messages of v0.13** (W6,
  slice 3b). `streamlog run` takes every program of v0.13, and B35–B39 pass on it.
  - **The books** (`streamlog-pim/src/holders.rs`). One innermost lock guards a record of
    which names each task, each mailbox and each resolved future holds. They mirror the
    graph of `reach(S)` (§3.1). A channel is closed or abandoned when the books say so.
  - **What a task holds** is read from the live slots of its frames. A pass at load
    computes, for every node, the slots that the node or a later one reads. So a task that
    has made its last send on `c⁺` no longer holds it.
  - **Never early.** A receive books the names it takes in the same critical section in
    which they leave the mailbox. A new task (spawn, `|`, group) is booked before it runs.
  - **Late only by internal steps.** Other drops are booked before the task's next step.
  - **Exact where §5 would let it be late.** A send on `c⁺` that finds room decides
    abandonment from the books at that moment, and fails with `closed` as §3 says (C13
    below; the question to the author is C35 in the register). A receive on `c⁻` that
    finds the queue empty decides closing the same way.
  - **Settling.** A loss of names wakes the receivers of channels now closed and the
    senders on channels now abandoned (R-WAKE). It empties the queues of abandoned
    channels and poisons their capabilities with `dropped`.
  - **Failure marks.** R-ERROR and R-KILL mark the channels the task could send on, before
    it leaves the books, so a receiver at the end of the stream reads the mark.
  - **Cost.** Only a program whose initial process can reach an end or a capability in a
    message keeps books (`Code::tracking`). Every other program runs as before.
- **Tests** (`streamlog-pim/tests/ends.rs`), six programs, each with one trace on the
  reference machine under every interleaving, run 40 times each over 1 to 16 workers:
  - a send with room on an abandoned channel;
  - an end only in its own queue (R35);
  - a capability carried by a message;
  - an end carried by a message that keeps its channel open;
  - a blocked sender woken by abandonment;
  - a stream of sixteen producers that ends once, after every message.
- **Two loom programs** for the new wakes: a closing never misses a waiting receiver
  (20,233 executions), and an abandonment never misses a blocked sender (33,235). The
  model check has 13 programs now.
- **Contract case C13**: the exactness of a send with room on an abandoned channel.
- **Fault injection.** Nine faults in the books, each caught:
  - a channel never closed: B35–B37 and two tests;
  - never abandoned: B38, B39, C13 and three tests;
  - `reach` not following the messages of a queue: one test of `tests/ends.rs`;
  - a receive that books the task late: one test of `tests/ends.rs`;
  - a new task not booked before it runs: B35–B38 and four tests;
  - no settling after a loss: B37 and B38;
  - no failure marks: B36;
  - abandonment decided only at a full mailbox (late at a send with room): C13 and three
    tests;
  - no `dropped`: B38.
- **The fuzz test runs edits of v0.13 on both machines.** Before, the runtime refused
  them, and only the reference machine ran them. With 1,000 runs: 4,000 edits, 750
  accepted, 732 of their runs executions of the reference machine, 18 without conclusion.

### Changed (0.3.11)

- `streamlog run` no longer refuses programs of v0.13. A failed load is status 70 again,
  as before 0.3.7, and `conform` no longer lists cases as "not yet run".


### Verified (0.3.11)

On Apple silicon under macOS, on the final sources:
- `cargo fmt --check` and `clippy -D warnings` are clean, and the workspace tests pass:
  365 passed, 0 failed.
- `streamlog conform` on PIM judges 365 cases with 0 failed, on PSI 355 with 0 failed.
- The loom model check passes, 13 programs.
- The skills test passes and the embedding example builds.
- The fuzz test passes with `STREAMLOG_PROPERTY_RUNS=1000`.
- Not run: the GPU devices, CUDA among them. Neither the bulk engine nor the devices
  changed.

### Added (0.3.10)

- **The parallel runtime runs the groups of v0.13** (W6, slice 3a), and `on` over a
  channel used through its one name. `streamlog run` now takes programs with groups.
  - **Groups.** A group counts its member tasks and the groups directly below it. When the
    count reaches zero it resolves its future with `std::done` or `std::failed(⌜e⌝)` and
    leaves the group above it. The outcome is therefore never resolved before the last
    member has gone (B44, R38).
  - **A failing member** emits `caught(e)` and marks its group with `e` and every unmarked
    group below it with `aborted`. The locks are taken from the top down, a group always
    before any resource.
  - **Doomed members.** A member takes its group's lock around every step that has an
    effect outside the task (a send or receive, a bind, a wait, an output, the creation of
    a task or group). If the group is marked, the member is removed instead (R-KILL), so no
    effect follows a failure in the order of the run.
  - **Removal.** Members notice the mark at their next step and are removed. Suspended or
    parked members are woken for it. A removed member's futures are poisoned with
    `aborted`, and its search, if any, is closed.
  - **Still refused.** A program whose initial process can reach an end or a capability in
    a message is refused at load (status 69), until the second part of the slice.
    Declarations that are never reached do not count, since ends and capabilities exist at
    run time only if a body that runs writes them (`Program::v013_channel_feature`).
- **B40–B45 on the parallel runtime.** `conform` passes them, 24 runs each over 1 to 16
  workers, and 208 runs each with `--repeats 50`. B35–B39 are "not yet run" there.
- **Tests of groups on the parallel runtime** (`streamlog-pim/tests/groups.rs`).
  - A member that only computes is removed after a failure in its group, so the group
    reports.
  - A group below a failed group is marked `aborted`, and both groups end.
  - The reference machine gives the same traces.
- **Fault injection.** Four faults in the groups of the parallel runtime:
  - `caught` reported as `err` is caught by B42–B45;
  - suspended members not woken is caught by B44;
  - members never doomed at their next step is caught by the test of a member that only
    computes. B40–B45 do not see it, because the guard around effects removes such a
    member at its next effect.
  - The group's outcome resolved at the failure is not visible on the parallel runtime,
    because no member can take an effect after the failure. The test of R38 sees it on the
    reference machine.


### Verified (0.3.10)

On Apple silicon under macOS, on the final sources:
- `cargo fmt --check` and `clippy -D warnings` are clean, and the workspace tests pass:
  359 passed, 0 failed.
- `streamlog conform` on PIM judges 359 cases with 0 failed, with B35–B39 not yet run; on
  PSI it judges 354 with 0 failed.
- The loom model check passes, 11 programs.
- The skills test passes and the embedding example builds.
- Not run: the GPU devices, CUDA among them. Neither the bulk engine nor the devices
  changed.

### Changed (0.3.9)

- **Specification v0.13.1**, issued by its author on 2026-12-17, copied verbatim into
  `spec/foundation_specification.md`. It corrects erratum E5: the consumer of B35 and B36
  in the fixture of §5.3 is now `consume`, as the case files already had it. No rule,
  verdict or required trace changes.
  - `streamlog --version` names v0.13.1.
  - `spec/ERRATA.md` records E5 as corrected; the README, the ROADMAP and the case files
    say so.
  - Verified on Apple silicon: `cargo fmt --check`, the CLI tests (32 passed), and `conform`
    on PSI with 354 cases and 0 failed.
`0.3.5` and `0.3.6` prove Theorems 2 and 3 of the process layer in Lean. `0.3.4` closed
the gap in the device checks that let the bug fixed in `0.3.0` through. `0.3.1` to
`0.3.3` changed only the documents.

### Added (0.3.8)

- **The reference machine runs specification v0.13** (W6, slice 2). `streamlog ref run`
  and `ref explore` take programs with channel ends, capabilities in messages, `on` and
  groups.
  - **State.** Messages carry capabilities, mailboxes have failure marks, and the groups
    `𝔾` with `grp` per task are part of the state (§3.1).
  - **Reachability.** `reach(S)` defines closed and abandoned channels and doomed tasks.
    Every transition is followed by settling: groups without members end and resolve their
    future, and the queues of abandoned channels are emptied, their promises poisoned with
    `dropped`.
  - **New rules:** R-SEND-GONE, R-RECV-END, R-ON-RECV, R-ON-EMPTY, R-ON-END, R-ON-ERR,
    R-ON-IN, R-GROUP and R-KILL.
  - **Changed rules.**
    - R-WAKE wakes a receiver on a closed channel, a sender on an abandoned one, and any
      doomed task.
    - R-ERROR marks the channels the failing task could send on.
    - In a group, R-ERROR gives `caught(e)` and marks the group and every group below it.
  - **Errors and labels.** The errors `closed`, `dropped` and `aborted`, and the label
    `caught(e)`. The label is shown like `err(e)` (on standard error, or in `--trace`) but
    does not count for the exit status: a run with only caught failures exits with 0.
  - **The validator** checks three kinds of owner of a capability (tasks, messages in
    queues, groups) and `Δ ⊢ 𝔾` (§4.1).
- **B35–B45** in `conformance/controls/cases-v013.txt`, over `fixtures/controls-v013.sl`.
  - The reference machine passes all eleven under every interleaving, with the validator
    after every step. Their exit statuses are those §5.3 gives.
  - The parallel runtime does not run them yet; `conform` lists them as "not yet run" there.
  - A row of a case table may now hold ` | ` in its process (B37).
- **R35–R38** of §4.5, and mutations of the validator for messages and groups, in
  `streamlog-psi/tests/v013.rs`.
- **Fault injection.** Seven faults injected into the reference machine; each is caught by
  B35–B45, and all but one by the tests as well. The faults:
  - channels never closed, or never abandoned;
  - no failure marks;
  - promises in emptied queues not poisoned;
  - `caught` reported as `err`;
  - a group's outcome resolved at the failure;
  - no task ever doomed.
- **Erratum E5** (`spec/ERRATA.md`), reported: the fixture of §5.3 declares
  `proc cons : +rcv(int) × +int`, and `cons` is a name of the prelude, which no program can
  redeclare (§1.9, N34). The case files call it `consume`.

### Verified (0.3.8)

On Apple silicon under macOS, on the final sources:
- `cargo fmt --check` and `clippy -D warnings` are clean, and the workspace tests pass:
  357 passed, 0 failed.
- `streamlog conform` on PSI judges 354 cases with 0 failed, B35–B45 under every
  interleaving.
- On PIM it judges 353 cases with 0 failed, with B35–B45 not yet run; so does
  `conform --device cores`.
- The skills test passes and the embedding example builds.
- Not run: the GPU devices, CUDA among them. Neither the bulk engine nor the devices
  changed.

### Changed (0.3.8)

- The fuzz test runs edited programs of v0.13 on the reference machine, with the
  validator, and those of v0.12 on both machines again.
- The workspace server's view of a mailbox shows the capabilities of each message.

### Added (0.3.7)

- **Specification v0.13**, issued by its author on 2026-12-17 upon our proposal, copied
  verbatim into `spec/foundation_specification.md`. It adds channels that close, promises
  carried by messages, and groups of tasks that report one outcome. This first slice reads,
  prints and checks it (W6, slice 1 of the work plan of 0.4):
  - **Syntax, both front ends.**
    - Channel ends `c⁺` and `c⁻` (ASCII `c^+`, `c^-`), and the types `snd(μ)` and `rcv(μ)`.
    - Message types `τ ; prom(σ̄)`, as in `(νc:int ; prom(int), 1)`.
    - Sends and receives that carry capabilities: `c⟨t ; φ!⟩`, `c(x ; u)`; in KL1
      `C ! (t ; F!)` and `C ? (X ; U)`.
    - `on k(x ; ȳ) then P else Q`; `group φ! q(ē)`.
    - `on` and `group` are not reserved. `snd` and `rcv` are, like `ch`.
    - Each syntax prints the other and reads back; `fmt` is stable on every new case.
  - **The prelude** gains `std::error` and `std::outcome`.
  - **The checker** has the rules of v0.13:
    - (snd) and (rcv) for the ends, with no subtyping between `ch`, `snd` and `rcv`;
    - (send) moves the capabilities of a message out of `Π`;
    - (recv) and the then-branch of (on) receive them, and must use each exactly once;
    - (group) moves `w : prom(std::outcome)` to the group;
    - a channel of `Ext` carries values only and has no ends (N66).
  - **N57–N67** in `conformance/static` (17 files). `streamlog conform` judges 353
    cases, 0 failed.
- **The machines refuse v0.13 for now.** PSI and PIM refuse at load a program that uses
  an end, a capability in a message, `on`, a group or the new prelude types. `run` and
  `ref run` then exit with status 69, "cannot be used on this machine".
  - No program of v0.12 is affected: a channel used through its one name never closes
    while someone waits on it.
  - The next slices run v0.13: PSI first, then PIM, then the proofs.

### Verified (0.3.7)

On Apple silicon under macOS, on the final sources:
- `cargo fmt --check` and `clippy -D warnings` are clean, and the workspace tests pass:
  352 passed, 0 failed.
- `streamlog conform` judges 353 cases with 0 failed, on PIM, on PSI, and on every device
  of the machine: `cpu`, `rows`, `host`, `cores`, `metal`, `opencl`, `xpu`.
- `device check` passes on each of them (`xpu` 900 rounds).
- Every accepted case of N57–N67 prints in the KL1, ASCII and formal syntax, reads back,
  and `fmt` is stable on it.
- Not run: CUDA. No device code changed, and the Linux and Windows machines are down until
  this evening.

### Changed (0.3.7)

- ROADMAP:
  - *0.4*, *For the specification*: v0.13 as issued. Not in it: a budget for groups, and
    deadlock-freedom as a check, which gets a version of its own. In the table of open
    issues, items 2 and 7 are in v0.13 and 1a comes after it.
  - *The host* and *Tools* of 0.4 as the owner decided them on 2026-12-17 (*Decided*,
    item 36):
    - services are request/reply pairs of `Ext` channels with numbered requests;
    - files, clock and timers, random numbers, arguments and environment variables come
      in 0.4, TCP in 0.4.x;
    - access is denied by default, `--allow-env` included;
    - JSON tags rationals;
    - eager inputs are an option;
    - the C interface and the MCP bridge come later;
    - records are text, and count timer replies, clock readings and random numbers as
      inputs.
  - Dense relations as bit matrices, as the owner answered the design note (*Decided*,
    item 35):
    - the non-linear recursion takes two products a round, so it stays semi-naive;
    - the claim that a product takes milliseconds is gone until a timed run, which will
      have `cores` and the row engine as baselines;
    - the Neural Engine needs macOS 14.4 or later.
- The editor grammars know `on`, `group`, `snd` and `rcv`.

### Added (0.3.6)

- **Theorem 3(c) in Lean** (`Theorem3c`). The process layer now lacks only Corollary 1.1
  (register D11).
  - **Statement:** take a fair maximal execution from a well-typed state, and a task that
    waits on a future `φ` in every state from some point on. Then at every such point `φ`
    is unresolved and has exactly one owner among the tasks of that state.
  - **Executions:** they carry their actors (§3.1) and may be finite or infinite.
    - Maximal: infinite, or the last state has only input transitions (§3.2).
    - Fair: clause (ii) of §3.7, strong fairness for waking.
  - **Proof:** the sketch of §4.3.
    - Resolution of a future is stable in a well-typed state, because R-ERROR poisons
      only what the failing task owns, and that is unresolved.
    - So once `φ` were resolved, R-WAKE would stay enabled for the waiter. Fairness
      makes it fire, or the last state would have a transition that is not an input.
  - **Checks:** `lake build` 128 jobs, no warning. The audit finds 5639 constants (2679
    theorems), only the three standard axioms.

### Changed (0.3.6)

- ROADMAP, *What is missing, by what it blocks*: only what is still to come, as the owner
  noted on 2026-12-17.
  - Removed the rows for patterns, clause sets, the library and the interactive query
    (there since `0.1.15`).
  - Removed the row for facts from files, negation, aggregates, facts that change and
    explanations (since `0.2.37`).
  - The row of `cores` and `xpu` no longer lists what was done in `0.1.3` and `0.2.1`.
  - The rows follow the order of the releases.

### Added (0.3.5)

- **Theorem 2 (progress) and Theorem 3(a)(b) in Lean** (`Theorem2`, `Theorem3`;
  `proofs/README.md`). This is the first step of the process layer, register D11.
  - **Theorem 3(a)(b)** follow from the ownership invariant alone. In a well-typed state,
    a task whose head is a bind owns that capability, and the future is unbound. Each
    unbound future has exactly one owner. A bound future is held by no task. The same
    holds in every state reachable from a well-typed one, by Theorem 1.
  - **Theorem 2:** in a well-typed state, a task in status `run` or `srch` has a
    transition with a program label.
    - The case analysis on the head of the process follows the sketch of §4.3. Lemma 9
      shows that channel and future positions are names. Theorem 3(a) gives R-BIND.
      Lemma 5 gives the search: every branch is well-moded, an answer is a ground instance
      of the arguments, and any other branch has an S-rule.
    - So R-HALT-δ leaves no task running or searching.
  - **Hypotheses Theorem 2 names:** what the sketch takes for granted from the
    specification, and one reading of the mechanization.
    - The `ν`-binders of distinct tasks are distinct. R-NEWC takes the binder's own name
      and the mechanization does not rename. A new regression case shows two tasks with
      the same pending binder, neither of which has a step.
    - Variants exist for R-PROC.
    - A finite set of values has a set value (the canonical order of §1.2).
    - The answers of a bulk query are finitely many (Lemma 7(a), outside Lean).
    - External payload types are inhabited (§3.2).
  - **Remaining:** Corollary 1.1 and Theorem 3(c) are next (`plans`: W1).
  - **Checks:** `lake build` 126 jobs, no warning. The audit finds 5603 constants (2665
    theorems), only `propext`, `Classical.choice` and `Quot.sound`.

### Changed (0.3.4)

- **`streamlog device check` now compares aggregates with variables that nothing else
  reads** (register C30). The bug fixed in `0.3.0` dropped a variable that an earlier atom
  binds when nothing after the aggregate read it, and bound it anew instead of comparing.
  No rule set of the device checks had that shape: only the heavy differential runs found
  it, at seed 1107 of 2000.
  - Now a quarter of the rules that compute values for the typed rule sets aggregate into
    such a variable: 24 aggregates in the 300 rounds from seed 1.
  - With the `0.3.0` fix undone, `device check` fails at seed 26 on `cpu`, `cores` and
    `metal`.
  - A test (`device_check_compares_aggregates_with_variables_nothing_else_reads`) keeps
    the shape in those rounds and checks the engine against the definition there; it
    fails too with the fix undone.
- README, *Speed*: a note that optimizations come after 1.0, by the owner's decision, and
  what that covers; the numbers there are where that work will start, and one piece comes
  earlier, dense relations as bit matrices in 0.4.

### Verified (0.3.4)

- On the M4 Max, 2026-12-17, `verify.sh full devices` green on the final code:
  - 352 tests;
  - all 336 conformance cases on the parallel runtime and on `cpu`, `rows`, `host`,
    `cores`, `metal`, `opencl` and `xpu`;
  - `device check` on each device (`xpu` 900 rounds);
  - the generated programs on every device (14 tests).

### Changed (0.3.3)

- ROADMAP: fair work stealing leaves 0.4 *Engines* for *After 1.0* (*Engines that scale*),
  by the owner's decision of 2026-12-17, to be tried when it can be tested. It was to come
  only if a profile showed the shared run queue as a limit again, and the tree of tasks,
  its one candidate, is a benchmark after 1.0 since `0.3.1`.

### Changed (0.3.2)

- ROADMAP: dense relations as bit matrices are placed in 0.4 as a first take, by the
  owner's decision of 2026-12-17 (*0.4*, *Engines*; *Decided*, item 35). When a linear
  recursion runs over a binary relation with few enough constants, a round is a Boolean
  matrix product, exact on any engine. The scheduler places it on the cores as bit sets,
  on a GPU, or on the Apple Neural Engine where one is present and Core ML's plan puts the
  product there. A test slice that day on the M4 Max found Core ML's plan putting the
  product on the Neural Engine from 1024 × 1024 on, and every result exact on CPU, GPU
  and Neural Engine. Making it fast comes after 1.0 (*Engines that scale*).

### Verified (0.3.1)

- `0.3.0` (`bbdecdf`) on a fresh clone with a target directory of its own, on the M4 Max
  (macOS 27.2), 2026-12-17 from 06:41 to 06:59:
  - `verify.sh all` green: 351 tests; all 336 conformance cases on the parallel runtime
    and on `cpu`, `rows`, `host`, `cores`, `metal`, `opencl` and `xpu`, 326 on the
    reference machine; `device check` on each device (`xpu` 900 rounds); the generated
    programs on every device (14 tests); the Lean build (120 jobs) and the proof scan;
    loom;
  - the heavy property runs (`STREAMLOG_PROPERTY_RUNS=2000`, `STREAMLOG_PIM_REPEATS=50`,
    every test binary run to its end): 351 passed, 0 failed;
  - the clone unchanged afterwards.

  Continuous integration was green on all five checks: the tests on Linux, macOS and
  Windows, loom and the Lean build.

### Changed (0.3.1)

- The changelog states its rule at its top, as the owner put it on 2026-12-17: the details
  of the current release are kept, everything before is compressed, and nothing is lost,
  because every detail remains with its commit.
- ROADMAP: the tree of tasks of `examples/` is no longer named in 0.4 as the first
  candidate for fair work stealing. By the owner's decision of 2026-12-17 it is one of the
  benchmarks of the engine optimizations after 1.0 (*After 1.0*, *Engines that scale*).

## [0.3.0] - 2026-12-17

The third alpha release, *Knowledge at scale*: rules with negation and aggregates over facts
read from files or held by a task as a value, evaluated on the devices and explained answer
by answer; the seven programs that 0.3 names run, three of them on public data; and the
bulk layer is proved, for the language of v0.11 and again for that of v0.12.

Implements StreamLog Formal Specification v0.12.1; `0.2.0` implemented v0.11. v0.12
(2026-12-15) adds negated calls and the aggregates `count`, `sum`, `min` and `max` in pure
clauses, stratification and the perfect model, and a wider fragment for `tabled all` and
`@gpu all`, with relations as arguments and values computed outside recursion; v0.12.1
(2026-12-16) corrects the three errata the implementation reported. Both machines, the bulk
engine and every device run all of it. As of `0.3.0`: 351 tests; 336 conformance cases on
the parallel runtime and on every device of the M4 Max, and of the two machines with NVIDIA
GPUs as of `0.2.46`; 326 on the reference machine; the Lean build 120 jobs and 5578
constants (2647 theorems), on the three standard axioms only.

Between the releases, each push to `main` raised the last number: `0.2.1` to `0.2.3`
(2026-12-13), `0.2.4` to `0.2.23` (2026-12-15) and `0.2.24` to `0.2.48` (2026-12-16).
Their entries are compressed below, each item with the versions it came in; in full they
are in the commits and in the changelog of `0.2.48`, the last push before the release:
[`ca2adae`](https://github.com/bojingler/StreamLog/blob/ca2adaef5e3f351d946da4478699fb462de0039d/CHANGELOG.md).

What 0.3 leaves is in the ROADMAP (*0.3*, *What 0.3 leaves*). The owner decided on
2026-12-16 that the engine optimizations, the measurements *Where a GPU pays* and *The
gigalips*, the formats XML, RDF and CSV, and `--io-encoding` for standard input and output
are not part of this release; the engine work and the two measurements moved to *After
1.0* (*Engines that scale*). Under `@gpu all`, the predicates that make rationals, strings
or sets, and the instances of predicates with relation arguments, are still computed on the
CPU and read by the device as tables. Lemma 7(a), finiteness, stays outside Lean, as for
v0.11.

### Added

- **Specification v0.12** (`0.2.23` to `0.2.36`), slice by slice, the reference machine
  first:
  - the syntax and the checker (`0.2.23`): negated calls (`¬item(x)`, in KL1
    `not item(X)`) and aggregates (`(n = count{y:node | move(x, y)})`, in KL1
    `N = count{Y | move(X, Y)}`) in both syntaxes, none of the new words reserved; (p-not),
    (p-agg), stratification over the groups of the dependency graph, and the flat fragment
    of §3.6 for `tabled all` and `@gpu all`;
  - the reference machine (`0.2.24`): S-NOT and S-AGG, decided by the reference traversal
    of the call or the atom, at most 100,000 of its steps to one step of the machine
    (`Machine::with_sub_steps`, `0.2.26`), so that a search that never ends leaves its
    task searching while the others go on; `tabled all` and `@gpu all` read `ext(p)(V̄)`
    by components;
  - the parallel runtime (`0.2.25`, `0.2.26`): the search of a negated call or of an
    aggregate's atom runs in the task's own store above a choice point that marks it, and
    is not handed over to idle workers; `tabled all` over the predicates that only v0.12
    makes eligible computes their relation instances when a query first asks
    (`relations.rs`);
  - the bulk engine, on every device: a negated call is an anti-join of the existing
    primitives, so no device needed a new kernel (`0.2.28`); aggregates and computed values
    were computed on the CPU at load (`0.2.29`) until `0.2.36` moved aggregates and the
    integer built-ins onto the devices (*Devices*, below); a predicate with relation
    arguments is computed for each instance `p[V̄]` on the CPU when a request first names
    it, and uploaded as a store with a dictionary of its own (`streamlog_delta::Instances`,
    `0.2.32`);
  - `streamlog explain` of negated calls and aggregates (`0.2.27`);
  - the cases N43–N55 (`0.2.23`), B28–B34 and G22–G33 (`0.2.24`) and N56 (`0.2.38`) in
    `conformance/`; since `0.2.32` no case is listed as not yet run;
  - generated programs (`0.2.26`, `0.2.30`, `0.2.31`; registers C19, C22):
    `streamlog_gen::eligible_v012` writes stratified programs with negated calls, the four
    aggregates and relation positions; the differential test runs them under every query
    form on both machines, 300 of its 1,200 runs of `tabled all` and of `@gpu all` each at
    set values, and 521 of them run on every device (`0.2.32`).
- **Specification v0.12.1** (`0.2.38`), which its author issued on 2026-12-16, corrects the
  errata E2–E4 that the implementation had reported against v0.12 (`0.2.23`, `0.2.24`;
  `spec/ERRATA.md`): (p-agg) asks that the atom ground every tuple variable, with the new
  case N56 (E2); N18, flat by §3.6, is *accept* (E3); N46, N53, G28 and G30 use names that
  are no constants of `node` (E4). The checker and the machines already followed all three.
- **Tools** (`0.2.9` to `0.2.15`), as the owner decided them on 2026-12-15 (ROADMAP,
  *Decided*, item 33):
  - tables read from files (`0.2.9`, `0.2.11`), `table edge : −node × −node from
    "edges.tsv"`: tab-separated text, JSON and JSON Lines by the extension; UTF-8, UTF-16
    and UTF-32 by the byte order mark, else as declared, else UTF-8, never guessed;
    decimals read exactly, as the rationals they denote; and program sources by their byte
    order mark too (`0.2.10`);
  - sets written to files (`0.2.12`): `run` and `ref run` take `--write <channel>=<file>`,
    in the same formats and encodings, so that a written file reads back as the same
    table, rationals exact or with `--decimals` places rounded half to even;
  - `streamlog explain` (`0.2.13`, `0.2.15`): why each answer of a query over GPU-eligible
    predicates holds, as one derivation drawn as a tree with each clause and row at its
    file and line, the shortest and the same on every run; why there is no answer; and the
    workspace server's tool `explain`;
  - `streamlog plan` and `run --bulk-report` (`0.2.14`): how the bulk engine evaluates
    `ext(p)` for a query, and what it did round by round;
  - `streamlog ref run --steps` and `% validate: off` in test files (`0.2.22`), asked for in
    the skills evaluation of 0.2.
- **Programs**, the seven that the ROADMAP names for 0.3 (`0.2.16` to `0.2.18`, `0.2.29`,
  `0.2.37`):
  - in `examples/knowledge/`, on data written by hand and held to their traces on both
    machines: a points-to analysis after Andersen, an RDFS closure, the products that a
    package with an advisory reaches, and a chart parser for a left-recursive grammar
    (`0.2.16`); an authorization check with rules that deny, its requests answered in
    batches, and the triangles of a graph, counted (`0.2.29`); the reachability service,
    whose links arrive and go as inputs, held by one task as a set value, each question an
    `@gpu all` over the set it was given (`0.2.37`), which the bulk-queries skill teaches
    as *Knowledge that changes*;
  - on public data, each licence read first: the RDFS closure of FOAF 0.99 (CC BY 1.0,
    committed) and of schema.org 30.1 (CC BY-SA 3.0, fetched by `public-data/fetch.sh`),
    3,151 sub-class pairs (`0.2.17`); the points-to analysis on the facts that Doop
    generated from antlr 2.7.2 (DaCapo 2006), 111,000 rows, which since `0.2.29`
    dispatches precisely: 23,779 points-to pairs and 9,659 call edges, where `0.2.18`
    over-approximated with 24,340 and 10,233; RustSec's advisories (CC0 1.0, a few CC BY
    4.0) against the `Cargo.lock` of ripgrep 13.0.0, three of which reach it (`0.2.18`).
- **Devices**:
  - the GPU devices on Windows (`0.2.1`): `opencl` and `cuda`, their libraries loaded at run
    time by `LoadLibraryExW`, still without a dependency or an SDK; and one CUDA device per
    GPU, `cuda`, `cuda:1`, …, each a member of `xpu`;
  - values on the devices, as the owner decided on 2026-12-16 (ROADMAP, *Decided*, item
    34): typed `int` columns, which hold the number itself in place of its rank
    (`0.2.33`); the primitive `reduce`, a count, a sum, a least or a greatest element per
    group, with the kernel `sl_reduce` (`0.2.34`); the primitive `arith`, the five integer
    operations per row, with the kernel `sl_arith`, a row that divides by zero dropped
    (`0.2.35`); and with them aggregates and the integer built-ins evaluated on the device
    (`0.2.36`, register C23 closed). A number outside −2³¹ … 2³¹ − 2, in a table, a rule
    head or a result, is never wrapped: the evaluation goes to the CPU, with the same
    result;
  - instances kept while their sets are alive (`0.2.39`, register C21): what is computed
    for an instance is released once no task holds a set that asked for it
    (`streamlog_delta::Kept`). Run through 32 sets of links, the reachability service keeps
    at most two instances, so a service that runs long no longer grows with every change.
- **Proofs** (Lean 4), the bulk layer; `proofs/README.md` lists the hypotheses and readings.
  - For v0.11 (`0.2.4` to `0.2.8`, `0.2.19` to `0.2.21`): the least model and `ext(p)`
    defined from the clauses as written, and Lemma 7, `ext(p)` is that model (`0.2.4`).
    Theorem 5 complete: (a) soundness (`0.2.5`), (b) completeness (`0.2.6`), both on the
    search tree with (c) for a finite tree (`0.2.7`); (c) for an infinite tree, (d), (e)
    and (f) (`0.2.19`). Theorem 4 complete: (a) (`0.2.7`, over states `0.2.20`); (b) at the
    level of results (`0.2.8`), as a weak bisimulation with the same traces (`0.2.20`) and
    completed traces, outcome labels included (`0.2.21`, register D14 closed); (c), a
    divergent `all` (`0.2.20`).
  - For v0.12 (`0.2.40` to `0.2.47`, register D4, which the owner put into 0.3.0 on
    2026-12-16): negated calls and aggregates in the goals, S-NOT and S-AGG in the search,
    (p-not), (p-agg) and Lemma 5 for them (`0.2.40` to `0.2.42`); the perfect model, built
    level by level, and Theorem 5(a)(b) for it (`0.2.43`, `0.2.44`); 5(f) and Lemma 7(b),
    proved directly, since names come from the inputs (`0.2.45`); Theorem 4(b), with the
    same traces and completed traces (`0.2.46`); and the outcomes of the sub-searches,
    built level by level from their traversals (`0.2.47`), so that Theorem 5(a)(b) need no
    hypothesis on them. R31 to R33 are checked as examples; R34's claim is an instance of
    5(f). Named hypotheses: the standing ones (among them `Program.AggTyped`), stratified
    clauses (`Stratified`), and `agg(S)` a function of the set (`Program.AggSet`) and a
    value of its result type (`Program.AggValues`); Theorem 4(b) also takes the outcomes
    to be those of the traversals (`Program.SubSearchOk`), as the built ones are, and reads
    `bulkExt q`, on rows without names, as the perfect model of the empty world.
  - `lake build` 120 jobs, no warning; 5578 constants (2647 theorems), only `propext`,
    `Classical.choice` and `Quot.sound`; about 31,900 lines.

- **The second evaluation of the skills** (`0.3.0`, `docs/evaluations/0.3.md`): three
  assistants with only the four skills, the binary and their data wrote all seven programs
  of 0.3, each from files, with the tools of 0.3 where the task asked for them; every
  answer was checked against known results and is right, and every program passed
  `streamlog test` at its first attempt, after three to five commands and no diagnostic.
  The skills now give the grammar of negated calls and aggregates in both syntaxes (a
  section of the syntax reference; idiom 14 in KL1 too), what an aggregate gives for a
  group with no answers, which derivation `explain` shows and how to explain an answer a
  negated call removes, why `query` does not end on a left-recursive relation, where
  batches are recorded, the form of files written with `--write`, and that `fmt` leaves
  out comments. Three passages that predated v0.12 are corrected: the built-ins a
  predicate under `@gpu all` may call, the checker's message for arithmetic in recursion,
  and `/`, `div` or `mod` in the query of `@gpu all`, which runs on every device (also in
  `docs/syntax.md`).

### Changed

- GPU eligibility is the flat fragment of v0.12, which contains that of v0.11, so nothing
  accepted before is rejected; the messages are new (`0.2.23`). `streamlog --version`
  names specification v0.12.1 (`0.2.38`).
- For hosts: `streamlog_devices::engine` and `xpu_engine` take the instances of relation
  arguments, `engine(name, &code.extensions(), code.instances())` (`0.2.32`); one function
  computes the value of an aggregate for both machines, `AggKind::apply` in
  `streamlog-core` (`0.2.25`).
- `streamlog mcp` reads its messages with the reader of table files, and its own reader is
  gone (`0.2.12`); `define` writes a file back in the encoding it was read in (`0.2.10`).
- README: *Status* is a brief of the current state, and *Speed* holds the latest numbers of
  each machine side by side (`0.2.1`). The entries of `0.1.1` to `0.1.35` were compressed
  into the section of `0.2.0` (`0.2.1`).
- The GitHub release `v0.2.0` has the five packages of its release run and their checksums
  attached (`0.2.4`).
- The grammars for editors mark negated calls, `not` and `¬`, and the words of an aggregate
  before its braces, `count{…}` (`0.3.0`, register C16).
- ROADMAP: 0.3 is released, with what it leaves; the engine optimizations and the
  measurements that 0.2 and 0.3 named move to *After 1.0*, row *Engines that scale*, and
  *The gigalips* with them, as the owner decided (`0.3.0`).

### Fixed

- An aggregate whose destination an earlier atom of the clause binds, and which nothing
  after it reads (`d(h) :- t(l, h) . (l = max{a:n | t(a, a)}) . 0`), was not compared with
  that value under `tabled all` and `@gpu all`: the bulk engine dropped the variable after
  the atom that bound it and bound it anew, on every device, so the clause held for every
  row of `t`. The parallel runtime's search and the reference machine were right. Found by
  the verification of the release, in the differential test's heavy runs (seed 1107 of
  2000 generated v0.12 programs), and fixed before the release reached `main` (`0.3.0`;
  `datalog.rs`, the variables a later step needs).
- `streamlog run --help` took `--help` for a file name (status 66); `--help` and `-h`
  print the usage wherever they stand on the line (`0.3.0`, found by the evaluation of the
  skills).
- A command whose reader closes standard output early (`streamlog run p.sl | head -1`)
  panicked; it ends quietly with status 141, as a shell reports a broken pipe (`0.2.30`,
  register C24).
- A UTF-8 source with a byte order mark, which an editor on Windows may write, failed at its
  first character (`0.2.10`).
- `xpu` left CUDA out where it spreads the components of `ext(p)` over its members
  (`0.2.1`).

### Measured

In timed runs, each machine given to StreamLog alone (README, *Speed*, which since `0.2.3`
holds numbers of the current code for all three machines):

- On the M4 Max (`0.2.2`; 2026-12-13, 23:11 to 23:28): top-down 9.23 M LIPS on one worker
  and 102.24 M on sixteen; `ext(path)` of 20.4 M rows in 1.388 s on `cores`, the fastest
  device of all three machines (RTX 5090 3.418 s, RTX 4090 4.076 s, Metal 8.391 s); the
  classics for the first time: the queens of twelve 37.98 s on one worker and 5.46 s on
  sixteen, the ring 0.655 s, the tree of a million tasks 0.889 s on four workers.
- On Linux, x1 (Threadripper PRO 9985WX, RTX 4090; `0.2.2`; 2026-12-13, 23:12 to 23:20):
  top-down 4.39 M LIPS on one worker and 347.24 M on 128; `ext(path)` of 5.1 M rows in
  0.765 s on CUDA and 1.501 s on `cores`.
- On Windows 11, ds0 (the same processor, of which a program sees 64 threads, and two RTX
  5090; `0.2.1`; 2026-12-13, 17:35 to 18:11, the median of five runs): top-down 5.34 M LIPS
  on one worker and 119.64 M on 64; `ext(path)` of 5.1 M rows in 0.691 s on `cuda` and
  1.172 s on `cores`, CUDA on the RTX 5090 10 to 19 % faster than on the RTX 4090 from
  five million rows on; a second GPU does not help a single closure. With the same code as
  under Linux, batches take two to six times as long, and one worker 1.6 times as long
  for the queens; why is not known yet, and the memory allocator is the first suspect.

### Verified

- `0.3.0` on the M4 Max (macOS 27.2), 2026-12-17. The first release commit (`765103a`):
  `verify.sh full` green from 06:16: 350 tests; all 336 conformance cases on the parallel
  runtime and on `cpu`, `rows`, `host`, `cores`, `metal`, `opencl` and `xpu`, 326 on the
  reference machine; `device check` on each device (`xpu` 900 rounds). On a fresh clone of
  it, 06:19 to 06:30: `verify.sh all` green (the generated programs on every device, the
  Lean build and the proof scan, loom), and the heavy property runs
  (`STREAMLOG_PROPERTY_RUNS=2000`, `STREAMLOG_PIM_REPEATS=50`) found the bug under
  *Fixed*. With the fix, 351 tests, and the differential test of v0.12 programs passes at
  2000 programs. The verification of the fixed release on a fresh clone follows this commit
  and is recorded with the next push, as for `0.2.0`.

- `0.2.1` on Windows 11, ds0 (two RTX 5090, driver 621.01, CUDA 13.0), on 2026-12-13 from
  17:30, and on Linux, x1 (RTX 4090, Ubuntu 26.04), from 18:42 to 18:47 (`0.2.2`): 285
  tests; 265 conformance cases on the parallel runtime and on `cpu`, `rows`, `host`,
  `cores`, `opencl`, `cuda` and `xpu`, on ds0 also `cuda:1`; `device check` on each; the
  generated programs on every device; loom.
- `0.2.46` (`0ea7485`) on both on 2026-12-16 (`0.2.48`), x1 (driver 620.73.04) from 20:11
  to 20:16 and ds0 from 20:07 to 20:13: 348 tests; all 336 conformance cases on the
  parallel runtime and on `cpu`, `rows`, `host`, `cores`, `opencl` and `xpu`, and on
  `cuda` (x1) or `cuda` and `cuda:1` (ds0); `device check` on each device, and the
  generated programs on every device. So `sl_reduce` and `sl_arith` compile under NVRTC
  and agree with `cpu` bit for bit on all three GPUs, where aggregates, integer built-ins
  and relation arguments now run. CUDA had last run on x1 with `0.2.31`, on ds0 with
  `0.2.22`.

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
