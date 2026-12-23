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
before it shrinks to a summary with a link to the changelog at its tag. A release within a
series, such as `0.4.7`, has a section of its own and leaves the others of the series as they
are. Nothing is lost: every detail remains with its commit, in the commit message and in this
file as it stood at that commit.

## [Unreleased]

Version `0.4.21` (2026-12-23) implements specification v0.13.11. It makes three things easier to read, and corrects the reader of the
conformance scripts.

### Changed (0.4.21)

- **`streamlog ref explore` tells what led to a deadlock**: which task started, sent, received, kept a promise or ended,
  with the message or the value, and then which tasks remain and what each waits for. Before, it printed every move by its
  rule, 57 of them for an example of the guide that now takes 13 lines. `--moves` prints them all. The page in the
  browser and the tool `explore` of `streamlog mcp` tell it the same way; the data of the tool hold every move, as before.
- **The diagnostic of a run that did not halt** is worded more plainly: "the run was waiting for input on ask (the state
  was quiescent); no error was shown (no `err` label); 1 task remained".
- **The clauses of a refused declaration** no longer bring an error each: the declaration's own is enough.

### Fixed (0.4.21)

- `streamlog conform` cut a string in a script apart at a blank or a parenthesis, and took an input whose string holds a `!`
  for an output. `streamlog test` was not affected.

### Documentation (0.4.21)

- `docs/syntax.md` names the one exception to what Beta promises: a program that the checker accepts and the specification
  refuses may be refused by a repair, and this file says so then.

### Verified (0.4.21)

- On an Apple M4 Max (macOS): 540 tests, 385 conformance cases on the parallel runtime, also with `metal` and `xpu`,
  and 375 on the reference machine. Every deadlock found in 400 random programs with tasks can be told.
- On an Apple M3 Ultra (macOS): 24,000 fuzz edits, 5,550 of them accepted and run, 77 without a conclusion; 3,000 random
  programs that pass values in and out in every form.
- Version 0.4.20 under Windows 11 with two NVIDIA GeForce RTX 5090, the first run on these cards since 0.3.26: the device checks
  of `opencl`, `cuda`, `cuda:1` and `xpu`, 385 conformance cases on each, and the generated programs. The same with an RTX
  4090 under Linux (Ubuntu 26.04), and 534 tests there.

Version `0.4.20` (2026-12-23) implements specification v0.13.11. It brings the compatibility corpus, to which every version from
Beta on is held, and repairs two faults that were found while it was made.

### Added (0.4.20)

- **A compatibility corpus** (`corpus/`): 582 accepted programs with the traces they may show, from the conformance suite,
  the examples, the library's tests, the skills, the guides, `docs/syntax.md`, and a sample of 200 accepted edits. A test
  holds the checker, both machines and `streamlog run --trace` to it, and one command records it anew. This is a trial
  recording; the one that counts is made at Beta. `corpus/README.md` says what it can and cannot find.
- **The library's tests** also cover `rat::of_int`, `rat::sub`, `string::code`, `string::of_code`, `set::inter`,
  `mapkit::put_all`, and of the module `host` `append_file`, `list_dir`, `connect`, `receive` and `finish`: no program used
  these names before.

### Fixed (0.4.20)

- **`streamlog ref explore` could leave traces out and still say that every run was explored**, in a program that can come
  back to a state it was in. If a run could show an event any number of times before it ended, a few of its traces were
  listed as if they were all; now it says that there are more than those shown. In other programs with such a cycle a
  trace could be missing. The deadlocks it lists, and "deadlocks: none", were right: they come from the states and not from
  the traces. Its exit status counts an `err` in a trace that is not printed now, too.
- **The checker crashed on a constructor declared twice with different arguments** (`data t = p(int) | p`) if a set of
  clauses was over it, and for one declared in two types it could complain about the clauses. The declaration is refused
  now, as it was elsewhere.

### Verified (0.4.20)

- On an Apple M4 Max (macOS): 536 tests, 385 conformance cases on the parallel runtime, also with `metal` and `xpu`,
  and 375 on the reference machine. The corpus test takes about 10 s in a debug build; recording twice gives the same
  bytes. Eleven kinds of faults were put into the corpus, the checker, the machines and the library, and each was caught.
- The traces of an exploration agree with those of all paths on 2,000 random graphs.
- On an Apple M3 Ultra (macOS): 24,000 fuzz edits, 5,488 of them accepted and run, 90 without a conclusion; 3,000 random
  programs that pass values in and out in every form.

Version `0.4.19` (2026-12-23) implements specification v0.13.11. It brings the guide for newcomers, and makes clearer what they
stumbled over first.

### Added (0.4.19)

- **First steps, a guide for newcomers** (`docs/guides/first-steps.md` and three further parts), for programmers who
  know no logic programming: from a first line to a server on TCP, with programs that grow from page to page, and at the
  end of each part how the programs of `examples/` for 0.2, 0.3 and 0.4 are built. The test suite saves its programs,
  runs its commands, compares what they print, and calls its server over TCP.

### Fixed (0.4.19)

- **The guides for people who know Prolog, KL1, Datalog or actors** said that negation, aggregates, facts from files,
  closing channels, groups, supervision and timers were missing or planned. They show them now, each with a program that
  the tests run.
- **`streamlog run --inspect <ms>` was silent while every task waited for an input**, which is when one wants to know what
  a run waits for. It lists the tasks then too, once per wait, also with `--inputs eager`.
- **Messages.** A refused input is shown at its place in the line and not in the value (`1:3` for `i?x`). `proc p()` is told
  that a parameter is missing; a promise kept twice, that it is kept exactly once; `not p(X, _)`, how to ask for "no answer
  for any value"; a `.kl1` file without an initial process, how one is written there.

### Verified (0.4.19)

- On an Apple M4 Max (macOS): 502 tests, 385 conformance cases on the parallel runtime, also with `metal` and `xpu`,
  and 375 on the reference machine.

Version `0.4.18` (2026-12-23) implements specification v0.13.11. A test file whose expectation would not be
read fails, input values have no limit on their nesting, and the promise of Beta is stated in two sentences.

### Changed (0.4.18)

- **`streamlog test` fails a file with an expectation that it would not read**: a misspelt line (`% event:`,
  `% expect-eror:`) with the line that was meant, an empty one, one that is indented or stands after code, and
  one in a file without an initial process, which was skipped. Such a file passed until now, whatever the
  program did. A run that shows no event is expected with `% events: none`. No file of this repository
  needed a change; a remark that looks like such a line (`% inputs: …`) is written without the colon.

- **An input value may nest as deep as memory allows.** A list is written as its constructor term,
  `cons(1,cons(2,nil))`, and stays so; one of more than 10,000 elements could be written and not read back: the
  input line was skipped with a message. Values are read in a loop now, on both machines, in test scripts and by
  hosts in Rust, whatever data type they are of. If the memory limit is reached, the run ends with status 5. `[1,2]` is
  read as before.

- **`streamlog query` shows values in their written form** (§1.2): `X = cons(1,cons(2,nil))`, as a run writes it
  on a channel, and no longer `X = [1, 2]`. `explain` and `plan` keep the list notation.
- **What Beta promises** is said in two sentences in `docs/syntax.md`: what is covered, one way of running a
  program included, and what is not, such as the other options and the output of `explain` and `plan`.

### Verified (0.4.18)

- On an Apple M4 Max (macOS): 497 tests, 385 conformance cases on the parallel runtime, also with `metal`, and
  375 on the reference machine. The new reader of values agrees with the old one on 200,000 random texts, and reads
  a list and a tree of a million levels.
- On an Apple M3 Ultra (macOS): 18,000 fuzz edits, 4,155 of them accepted and run, 56 without a conclusion; 3,000 random
  programs that pass values in and out in every form.

Version `0.4.17` (2026-12-23) implements specification v0.13.11. It refuses, before Beta, the forms
that the parsers read by accident: a refusal can be lifted later, and what is accepted then stays.

### Changed (0.4.17)

- **Specification v0.13.11**, by its author: a numeral has no leading zero, except `0` itself, in a program and in
  an environment input (§1.2; case N70). v0.13.10 says in §6 what the later check for deadlocks answers: "free
  of deadlock" means that no run ends in `δ`, runs with failures included. No rule and no required trace changes.
- **Refused now**, each with a message that says what to write:
  - a numeral with a leading zero, in a program and in an input line: `main = 00`, `007`, `01/2`. Table files and
    `string::to_int` still read them. `examples/sudoku.kl1` takes its rows as strings therefore;
  - `rows` with no row after it, and a comma after the last row. A table without rows is declared without
    the word;
  - a receive with parentheses around its variable, `c((x))`;
  - a data type with a name such as `φ`, which is a type parameter wherever a type stands;
  - in the KL1 syntax, an aggregate over a name in small letters, `count{y | p(y)}`;
  - a JSON object that has a member twice: an input line of `--io json` is skipped with a message, a table file
    is refused.
- **The replay of programs without ends, groups or capabilities in messages** takes time in proportion to the
  record too, and no longer with its square: a record of 84,007 steps in 0.6 s instead of 91 s (one run each on an
  Apple M4 Max, not a timed run).

### Verified (0.4.17)

- On an Apple M4 Max (macOS): 490 tests, 385 conformance cases on the parallel runtime, also with `metal` and
  `xpu`, and 375 on the reference machine, N70 in four files included. The older replay and the new one gave
  the same answers for 596 records of the conformance cases and the examples, whole and altered.
- On an Apple M3 Ultra (macOS): 24,000 fuzz edits, 5,458 of them accepted and run, 87 without a conclusion, before
  the files of N70 were added.

Version `0.4.16` (2026-12-23) implements specification v0.13.9. It repairs a false deadlock in programs with
groups, and the replay of long records takes far less time and memory.

### Fixed (0.4.16)

- **A run no longer ends in a deadlock that the program does not have.** Several senders wait at a full mailbox,
  or several receivers at an empty one; one of them is woken, and its group fails before it runs. It was
  removed, and the wake-up with it: the next in the queue slept for ever, and the run ended with status 2 or 3
  although a message or a free slot was there. Every version with groups has this fault, the releases `0.4.0`,
  `0.4.7` and `0.4.10` among them. It needs a group that fails while one of its members waits together with a
  task outside; a test program made for it failed about once in a hundred runs. The removed task now passes the
  wake-up on.
- **`--inputs eager`: no input goes to a task that is being removed.** Such a task could still take an input in
  the moment after the failure of its group, and another task that waited for the same input never got it.

### Changed (0.4.16)

- **The replay of programs with ends, groups or capabilities in messages** takes time in proportion to the
  record, and holds about a hundred states instead of every one it tried: 20,000 entries of
  `examples/soak.kl1` in 4 s and 18 MiB instead of two minutes and 3.7 GiB, a million entries of a service in
  43 s and 110 MiB (one run each on a shared Apple M3 Ultra, not a timed run). Between its steps it drops the
  channels and futures that nothing can reach any more. Verdicts and messages are unchanged.
- **`Machine::offer_if_receiving`**, for a host in Rust that offers inputs while the run goes on: it tells whether
  a task took the input.

### Verified (0.4.16)

- On an Apple M4 Max (macOS): 489 tests, 381 conformance cases on the parallel runtime, also with `metal` and
  `xpu`, and 371 on the reference machine. The program that showed the false deadlock in 25 of 3,000 runs
  (on an Apple M3 Ultra) showed it in none of 30,000.
- On an Apple M3 Ultra (macOS): the model checker's 28 tests, each new one seen to fail without its part of the
  repair, and 24,000 fuzz edits, 5,420 of them accepted and run, 83 without a conclusion. The new replay and the
  old one were compared on 1,379,800 records of generated programs, whole, cut and altered: no difference.

Version `0.4.15` (2026-12-23) implements specification v0.13.9. The document of the concrete syntax is
complete, and what checking it against the implementation found is repaired. Theorem 4 and Corollary 1.1 are
proved for the calculus of v0.13.

### Fixed (0.4.15)

- **A reply of the host is never lost.** Strings were written with escapes that the reader refused: `\r`, `\0`
  and `\u{…}`. A reply with such a string never reached the program, which waited for it for ever and without a
  message: `host::read_file` of a text with CR LF line ends, `host::list_dir` of a name with a combining
  accent, `host::receive` of `hello\r\n`. For the same reason `fmt` could print a program that `check`
  refused, a value printed by one run was no input of the next, and the record of such a run could not be
  replayed. Strings are now written in one fixed form (`docs/syntax.md`, *Lexical rules*), and all of it is
  read.
- **Long lists come in.** A list of more than about 10,000 elements was refused as nested too deeply, in an
  input line of `--io json`, in `host::args` and in `host::list_dir`.
- **KL1: a constructor may stand on the left** of an equation or a comparison between goals:
  `cons(X, _) = [1, 2]`. It was read as a call.
- **A row whose first cell starts with `#`** is written `\#…` in a tab-separated file; it read back as a
  comment, and the row was gone. A row whose only cell is the empty string, which such a file cannot hold, ends the
  command with status 73 instead of being lost.
- **Input lines.** In `s "what?"` the value was split at its question mark. A line that was not UTF-8 ended the
  input without a word; it is now reported and skipped. A byte order mark at the start of the input made its
  first line invalid; it is ignored.
- **The arguments after `--` are the program's**, `--help`, `-h` and `--max-memory` included; the tool took
  those for itself.

### Changed (0.4.15)

- **Specification v0.13.9**, by its author, says when a public type of a library module may get new cases: never
  if it is closed; at its end, and keeping what the type can be used for, if it is open. The library has
  kept to this since `0.4.13`.
- **A number directly followed by a letter or `_` is refused**: `1then`, `2x`, `1e5`, `1_000` (§1.1; `_` is an
  addition of the concrete syntax). `1then` was read as two words. No program in this repository was written so.
- **Specification v0.13.8**, by its author, corrects the two errata E8 and E9 (below): a well-typed state is a
  settled one, so an abandoned channel has an empty queue (§4.1), and what Theorem 4(c) says about halting
  concerns a task in no group. No rule, no verdict and no required trace changes. The reference machine now
  checks the new condition after every transition, and the regression cases R41 and R42 are tests.
- **`docs/syntax.md` is complete and becomes normative with Beta.** A new section says what it defines, that
  the specification decides where both speak, and what Beta promises and what not. The lexical rules, both
  grammars, the values of the line protocol, JSON at the boundary, the exit statuses and the lines of
  `streamlog test` were checked against the implementation and completed, and the limits stand in one table.
- A string literal may contain `\r`, `\0` and `\u{…}`, and a string cell of a tab-separated file `\#`.

### Added (0.4.15)

- **Proofs: Theorem 4 and Corollary 1.1 for the calculus of v0.13**, with ends, capabilities in messages,
  groups, and settling after every step. `@gpu all` and `@tabled all` have the same transitions in every state.
  In a well-typed state an `all` that ends is weakly bisimilar to both, and one that does not end
  to a task that never answers. Theorems 1 and 3 are proved for the well-typed states of v0.13.8. A call that returns has made its outputs values of their types, in every execution.
- **Two errata, E8 and E9** ([`spec/ERRATA.md`](spec/ERRATA.md)), found by these proofs and corrected in
  v0.13.8: Theorem 4 needs a settled state, and a divergent `all` in a group does end when another member fails. No
  program and no machine was affected.
- Programs in `docs/syntax.md` that use every form of both grammars. Tests run them, require a program for
  every word and sign of a grammar, and compare the reserved words, the reserved namespaces and the limits with
  the parsers.
- Tests of the boundary (`crates/streamlog/tests/boundary.rs`): every string that is written is read back, as
  text, as JSON, in a printed program, in a record and in a reply of the host.

### Verified (0.4.15)

- On an Apple M3 Ultra (macOS): 478 tests, 381 conformance cases on the parallel runtime and 371 on the
  reference machine, the model checker's 25 tests, and 24,000 fuzz edits, 5,355 of them accepted and run. The
  proofs built from nothing: 7,826 constants, 3,766 of them theorems, and no axiom but the three of Lean's core.

Version `0.4.14` (2026-12-23) implements specification v0.13.7. It repairs a leak of memory in processes
that start and stop many runs.

### Fixed (0.4.14)

- **A run that is stopped from outside gives all its memory back.** If a search that several workers shared
  (`all`, `once` or `if`) was under way when the run was stopped, its record and the part of the search kept
  with it could hold each other for as long as the process lived: 60 endless searches with `all`, each
  stopped after some ten milliseconds, left 256 MB. It concerns processes that run many programs, `streamlog
  mcp` and hosts in Rust, and every version so far. A run that goes on, or ends by itself, always
  gave the memory back, and `streamlog run` ends with its process.

### Added (0.4.14)

- The fuzz test edits programs over random data types too, for every fourth edit, and has one more kind of
  edit: a predicate gets a further input of a type that holds itself, such as `+set(list(int))`, at its
  declaration, in its clauses and in its calls. With the crash that `0.4.10` repairs put back, either
  addition alone finds it within 57 edits; the test before passed all 600. After every edit it now
  checks that both machines have given their memory back. That is how the leak above was found.
- A test that a run stopped anywhere gives its memory back (`crates/streamlog-pim/tests/stopped.rs`), and one
  that no text with a mark such as `@2` after a type is a program, in either syntax. A later check for
  deadlocks may want to write its annotations there (§6, item 1a).

### Verified (0.4.14)

- On an Apple M3 Ultra (macOS): 459 tests, 381 conformance cases on the parallel runtime and 371 on the
  reference machine, the model checker's 25 tests, and 24,000 fuzz edits, 5,355 of them accepted and run.
- `0.4.13` on Linux with an RTX 4090, on a fresh clone: 455 tests, the two of the Neural Engine being for
  macOS alone; 381 conformance cases on `cpu`, `rows`, `host`, `cores`, `opencl`, `cuda` and `xpu`; the device
  checks and the generated programs for every device.

Version `0.4.13` (2026-12-23) implements specification v0.13.7. A program that includes a module of the
standard library is held to the module's public names, and eleven helpers are no longer among them.

### Changed (0.4.13)

- **Specification v0.13.7**, by its author: what holds between a program and a library module that it
  includes (§1.1, *Library modules*, L1 to L4). No rule of typing or of the machines, no verdict and no
  required trace changes.
- **A program uses only the public names of a module it includes**, those that `docs/syntax.md` lists. It
  declares nothing in the module's namespace, and it does not use the channels `host_out` and `host_in`
  itself. The constructors of `host::message` and `host::order` belong to the module. Each refusal says which
  of these it is. A program that does not include the module is free to do all of that, as before.
- **Off the public list**: `listkit::reverse_onto`, `deal`, `merge`, `max_from` and `min_from`;
  `mapkit::with_key`, `firsts` and `seconds`; `numkit::gcd_nat` and `isqrt_from`; `host::ask`, and with it the
  type `host::request`; the case `host::opened`, which no program ever received. The modules still use them.
- **`host::reply` is an open type**: later versions may add cases at its end. A clause set over it ends with
  a clause that has a variable in its place, and that clause is accepted after all of today's cases, where it
  was refused before as one that can never apply. `host::link` is closed. The specification is to say what an
  open type is in its next version.

### Added (0.4.13)

- What the library promises, in `docs/syntax.md`: for given inputs the sequence of the answers of a public
  predicate and that its search ends, with the measure that falls at each recursive call, for every one of
  them. This is an argument by hand, not a proof in Lean.
- Tests that the modules keep to their namespaces and their stated channels and include no other module, that
  public signatures name public types only, that published types keep their cases in their order, and that
  the tables of `docs/syntax.md` list exactly the public predicates and procedures.
- The notation cases O42 and O43 in seven files: 381 conformance cases on the parallel runtime, 371 on the
  reference machine.

### Verified (0.4.13)

- On an Apple M3 Ultra (macOS) on 2026-12-23: 457 tests; the conformance cases on the parallel runtime, on
  `cores`, `metal` and `xpu`, and on the reference machine. No machine and no proof changed.

Version `0.4.12` (2026-12-23) implements specification v0.13.6. One text that was a program is
refused now, `1.0` for `1 . 0`, and more names are free than before.

### Changed (0.4.12)

- **Specification v0.13.5**, by its author: what a later version may take from a program, which is
  nothing that is a program (§1.1); the names of all built-in types reserved as names of data types
  (N68, N69); the strict rule for the members of a failed group fixed for good (§5, §6). No rule of
  typing or of the machines and no trace changes. **v0.13.6** keeps the place of a decimal numeral
  free (§1.1), as the third entry here describes.
- **`int`, `rat`, `string`, `set`, `ch`, `snd`, `rcv`, `fut` and `prom` are free names** for
  predicates, procedures, constants, variables and channels, in both syntaxes. Only a data type
  cannot have them. The tools refused them everywhere, which the specification never asked for.
- **`1.0` is refused in the formal syntax**: a number, a full stop and a digit without a space, also
  after a sign and in `3/4.0`. It was `1 . 0`, a number and the end of the process, and with that
  reading decimal literals could never have come (§6, item 14). The message says what to write. No
  program of the repository had it. The KL1-flavoured syntax refused it already.

### Added (0.4.12)

- Tests of the names a program can give and of the places it leaves free: the names of the types in
  nine roles in both syntaxes, printed and read back; ten words that later forms might begin with in
  the places where a goal, an action or a declaration begins and after `=`, 640 programs that must
  all be refused, with controls; and decimals (`crates/streamlog-check/tests/names.rs`).
- The cases N68 and N69 of §2.6, in seven files: 374 conformance cases on the parallel runtime, 364
  on the reference machine.

Version `0.4.11` (2026-12-23) implements specification v0.13.4, which changes no rule. The
language, the machines and the library are those of `0.4.10`.

### Changed (0.4.11)

- **Specification v0.13.4**, by its author: depth-first search is the meaning of `all`, `once`,
  `if`, negated calls and aggregates for good (§0, item 1). A complete strategy can come only as a
  form of its own, and §6 says what has to be settled for it. No rule, verdict or trace changes, so
  no machine and no proof does.
- ROADMAP: the first decisions on what Beta closes (*Decided*, item 42).
- `0.4.10` is released on GitHub (tag `v0.4.10`) with its five packages and their checksums, and the
  page at <https://bojingler.github.io/StreamLog/> is that of `0.4.10`. The notes of the releases
  `0.3.0`, `0.4.0` and `0.4.7` now begin with a warning of the crash that `0.4.10` repairs.

### Added (0.4.11)

- A model-checked test of the strict rule for failed groups (§5, *Groups*): an output of a member
  comes before the failure of its group or not at all. The runtime holds the lock of the group over
  the check of the mark and the effect; with the lock given up in between, the test finds an output
  after the failure.

### Verified (0.4.11)

- `0.4.10` (`eac688d`) on 2026-12-22 and 2026-12-23:
  - on an Apple M3 Ultra (macOS): 448 tests; the conformance cases on the parallel runtime, the
    reference machine and every device, `metal` and `ane` included; the Lean build (158 jobs, 7,296
    constants) and the proof scan; the 24 loom programs; the heavy property runs, 448 passed;
  - on Linux with an RTX 4090, on a fresh clone: 446 tests, the two of the Neural Engine being for
    macOS alone; 367 cases on the parallel runtime and on `cpu`, `rows`, `host`, `cores`, `opencl`,
    `cuda` and `xpu`, 357 on the reference machine; the device checks and loom;
  - 27,000 generated programs over random data types, on which both machines agree;
  - the macOS package on the Apple M3 Ultra and the Linux package on the Linux machine. The packages
    for Windows and for Linux on ARM had only the example and the check of contents that GitHub runs.

  Continuous integration was green on all five checks. The GPUs under Windows were not run; `0.3.26`
  was the last version verified there.

## [0.4.10] - 2026-12-23

A repair within 0.4. The language, the library, the command line and the formats are those of
`0.4.7`, and every program for `0.4.7` runs unchanged.

Implements StreamLog Formal Specification v0.13.3. As of `0.4.10`: 448 tests; 367 conformance
cases on the parallel runtime, 357 on the reference machine; the Lean build 158 jobs and 7,296
constants (3,504 theorems), on the three standard axioms only.

**If a predicate of a program takes a set of lists or of trees, take this version**: the releases
`0.3.0`, `0.4.0` and `0.4.7` crash on such a program (*Fixed*, first item).

It brings together the pushes `0.4.8` and `0.4.9` of 2026-12-22, compressed below, and one test. In
full they are in the commits and in the changelog of `0.4.9`, the last push before the release:
[`c72830c`](https://github.com/bojingler/StreamLog/blob/c72830cdae2731aafbc6f686ec1915ea93e48fa5/CHANGELOG.md).

### Fixed

- **A program with a predicate that takes a set of lists or trees runs** (`0.4.9`). `run` and
  `ref run` ended with a stack overflow before the first step if any predicate of the program had an
  input `+set(τ)` for a type `τ` that holds itself, such as `+set(list(int))`, called or not; `check`
  accepted the program. The question whether a predicate is a relation over flat rows (§3.6) looked
  into the type of the elements without end. With the versions concerned, give such a predicate the
  elements as a list (`set::to_list`).
- **A value that holds one part many times costs what it weighs in memory**, not what it would weigh
  written out (`0.4.9`). `node(t, t)` made two hundred times over is a value of two hundred nodes.
  Before, a query that made one of some twenty-four levels ran out of 2 GiB, and comparing two of them
  took twice the time for every level, with no limit to end it. Printing such a value still needs its
  whole text and ends at the memory limit, with status 5 (`docs/syntax.md`, *Memory*).

### Added

- **Tests that would have found both.** Programs over random data types that hold themselves and
  each other, with sets, lists, options and pairs in them (`streamlog_gen::values_program`,
  `crates/streamlog-pim/tests/values.rs`): both machines send the same values, and `tabled all` and
  `@gpu all` give what `all` gives where the checker takes them. The generators before knew one
  enumeration and flat rows. 3,000 programs agree; with the check of `0.4.7` the test overflows the
  stack. And terms with shared parts against the same terms written out
  (`crates/streamlog-pim/tests/shared.rs`, `0.4.9`); ten injected faults are caught.

### Verified

- `0.4.9` on fresh clones, on an Apple M3 Ultra (macOS) and on Linux with an RTX 4090: all tests, the
  conformance cases and device checks on every device of either machine, `ane` and `cuda` included, and
  loom; on the M3 Ultra also the Lean build with its audit and 2,000 random programs per property.
  Continuous integration on Linux, macOS and Windows. The verification of this release itself is in its
  release notes on GitHub. The GPUs under Windows were not run; `0.3.26` was the last version verified
  there.

## [0.4.7] - 2026-12-22

A release within 0.4: programs that serve over TCP, a repair of the host's library, and a
runtime that no longer slows down with the size of the values it carries. With the two servers
below, every program that 0.4 names runs (ROADMAP).

Implements StreamLog Formal Specification v0.13.3, which corrects erratum E7 in the wording of
Lemma 11; no rule, verdict or trace differs from v0.13.2. A program for `0.4.0` that calls the
procedures of the library needs no change. As of `0.4.7`: 442 tests; 367 conformance cases on
the parallel runtime, 357 on the reference machine; the Lean build 158 jobs and 7,296 constants
(3,504 theorems), on the three standard axioms only.

**If a program uses the module `host` inside groups that can fail, take this version instead of
`0.4.0`** (*Fixed*, first item).

It brings together the pushes `0.4.1` to `0.4.6` of 2026-12-22, compressed below, each item with
the version it came in. In full they are in the commits and in the changelog of `0.4.6`, the last
push before the release:
[`69d00d9`](https://github.com/bojingler/StreamLog/blob/69d00d973c3a5e62619c7417ba96dc37e650f28f/CHANGELOG.md).

### Added

- **TCP** (`0.4.4`; `docs/syntax.md`, *TCP*). The module `host` has `listen`, `connect`, `accept`,
  `receive`, `receive_line`, `send`, `send_line` and `finish`. A listener or a connection closes by
  itself when no task holds it any more, so a worker that ends, fails or is removed with its group
  closes its connection. Every request that can wait has a time limit, after which the reply is
  `host::late` and nothing is lost. Addresses are granted with `--allow-listen` and
  `--allow-connect`; `--max-connections` (256) limits how many are open. A run that uses the
  network can be recorded, and replays without one. Text in UTF-8 only, and no encryption.
- **A key-value server under a supervisor** (`0.4.5`; `examples/kv-server.kl1`). Its test kills 60
  workers at random moments while eight clients work: every `put` that was answered is kept, and
  only the clients of killed workers notice.
- **A program analysis that serves an editor** (`0.4.6`; `examples/knowledge/analysis-server.kl1`,
  with `tools/facts.py` in the editor's place): undefined names, unused definitions and the uses of
  a definition, from rules with negation over the facts as they are at that moment. Its test
  changes a project at random and compares every answer with a computation of its own.

### Changed

- **Specification v0.13.3** (`0.4.2`). The proofs have the new regression case R40 and the added
  sentence of Lemma 11. All seven errata found so far are corrected.
- Terms share their arguments (`0.4.5`). A term that holds the same part many times is small in
  memory, while whatever looks at all of it still takes the time of the whole tree
  (`docs/syntax.md`, *Memory*).

### Fixed

- **The host survives its clients** (`0.4.3`). When a group removed a task that was waiting for a
  reply of the host, the module's server failed with it, and every other task lost the clock,
  timers, files and the rest. This concerns `0.3.14` to `0.4.2`, the release `0.4.0` included.
- **Time that grew with the square of the size, or with the length of the run.** No result was
  wrong:
  - a server slowed down with every connection it had served, in programs with channel ends or
    groups (`0.4.4`);
  - a walk down a list that came in a message or from a built-in copied the rest of the list at
    every element (`0.4.5`);
  - a search through a set with `member` copied the set at every element (`0.4.6`);
  - a task that carried a large value paid for its size at every step, in programs with channel
    ends (`0.4.6`).

### Measured

On an M4 Max with other work on it, so the factors are the result and not the times:

| | before | after |
| --- | --- | --- |
| 400 calls of `mapkit::put` on a map of 800 keys | 10.6 s | 0.17 s |
| the facts of one file out of 16,000 | 5.7 s | 0.03 s |
| a set of 10,000 numbers carried through 20,000 rounds | 1.4 s | 0.06 s |

A server that took 8,000 connections one after the other stayed at 46 MiB (`0.4.4`).

### Verified

- Each push on the M4 Max and by continuous integration on Linux, macOS and Windows; `0.4.4`
  failed two tests on Windows and came to `main` only with `0.4.5`, which repairs them. The code of
  the GPU devices has not changed since `0.4.0`. The verification of this release on fresh clones, GPUs
  included, is in its release notes on GitHub and in the entry of `0.4.8`.

## [0.4.0] - 2026-12-22

The fourth alpha release, *Systems that stay up*: channels that close, promises carried by
messages, and groups of tasks that report one outcome; a host that gives programs time,
files and chance; runs that can be recorded, replayed, inspected, counted and stopped; and a
runtime whose memory stays bounded, shown by a run of 72 hours. The process layer is proved
in Lean, for the language of v0.12 and again for that of v0.13.

Implements StreamLog Formal Specification v0.13.2; `0.3.0` implemented v0.12.1. v0.13
(2026-12-17) adds channel ends, closing and abandonment, capabilities in messages, `on`, and
groups; v0.13.1 and v0.13.2 correct the errata E5 and E6 that the implementation reported.
Both machines run all of it. As of `0.4.0`: 419 tests; 367 conformance cases on the
parallel runtime and on every device, 357 on the reference machine; the Lean
build 158 jobs and 7,291 constants (3,501 theorems), on the three standard axioms only.

Between the releases, each push to `main` raised the last number: `0.3.1` to `0.3.24`
(2026-12-17), `0.3.25` to `0.3.37` (2026-12-18), `0.3.38` (2026-12-20), `0.3.39` to `0.3.42`
(2026-12-22). Their entries are compressed below, each item with the versions it came in;
in full they are in the commits and in the changelog of `0.3.42`, the last push before the
release:
[`6dcca31`](https://github.com/bojingler/StreamLog/blob/6dcca31038384e703b4240b515cb20bccb817a9f/CHANGELOG.md).

What 0.4 leaves is in the ROADMAP. TCP follows in 0.4.x. A budget for groups and a check for
freedom from deadlock are not in v0.13. Erratum E7, a gap in the wording of Lemma 11, awaits
the specification's author. The owner decided that making the engines fast comes after 1.0,
and with it where dense rounds run, from a measurement at startup.

### Added

- **Specification v0.13** (`0.3.7` to `0.3.11`, `0.3.23`), slice by slice, the reference
  machine first:
  - the syntax and the checker (`0.3.7`): channel ends `c⁺` and `c⁻` with the types `snd(μ)`
    and `rcv(μ)`, message types `τ ; prom(σ̄)`, sends and receives that carry capabilities,
    `on … then … else`, `group φ! q(ē)`, and `std::error` and `std::outcome` in the prelude;
  - the reference machine (`0.3.8`): reachability, settling after every step, the nine new
    rules, `caught(e)`, which is no error of the run, and the validator for the three kinds
    of owner of a promise;
  - the parallel runtime: groups (`0.3.10`), whose members notice a failure before any
    effect outside their task and are removed; ends and capabilities in messages (`0.3.11`),
    with books of which names each task, mailbox and future holds, kept only by programs
    that can reach such a construct, never early, and exact at a send;
  - v0.13.2 (`0.3.23`): a send on a channel that is abandoned but not plainly so may go
    through, and a fair run does not go on sending for ever; the reference machine gives a
    task both steps, and `ref explore` follows both;
  - the cases N57–N67, B35–B46 and C13, and R35–R39 of §4.5.
- **The process layer in Lean** (`0.3.5`, `0.3.6`, `0.3.12`, `0.3.29` to `0.3.35`; ROADMAP
  *Decided* 38):
  - for v0.12: Theorem 2 (progress), Theorem 3 (one owner per unresolved future, no second
    bind, and what a task waits for in a fair execution), and Corollary 1.1 (ground outputs
    on normal return) for every execution, by the lifting (L1) and (L3);
  - for v0.13: the syntax and typing in place, every static lemma with the new constructs;
    the dynamics, with settling; Lemma 11 (closed stays closed, abandoned stays abandoned);
    Theorem 1 with three kinds of owner; Theorem 2; Theorem 3 with all three clauses of
    fairness. Each result names its hypotheses (`proofs/README.md`).
- **The host** (`0.3.13` to `0.3.15`, `0.3.20`), as the owner decided it (*Decided* 36):
  - `--io json`: events and inputs as JSON lines, mapped as `--write` maps values, with a
    rational that has no finite decimal as `{"rat": "1/3"}`;
  - `--inputs eager`: a line is offered as soon as a task receives on its channel;
  - the library module `host`: the clock, timers, cancellable alarms, random numbers
    (`--seed`), arguments, environment variables (`--allow-env`) and files
    (`--allow-read`, `--allow-write`), each denied unless granted, every failure a value. A
    path must lie inside a grant as written and with its links followed.
- **Tools** (`0.3.16` to `0.3.24`, `0.3.37`, `0.3.40`):
  - `run --record` and `streamlog replay` (`0.3.19`; every program since `0.3.24`): the
    record names the steps on each channel and the visible events by task, and the reference
    machine must be able to follow it. The differential test replays every run it makes.
    A run that is cut off replays as far as it went (`0.3.40`);
  - SIGTERM and Ctrl-C end a run, not the process (`0.3.40`): it prints what it had shown,
    says where it stood, gives its counters and its record, and exits with status 4;
  - `run --counters` and `--batches` (`0.3.17`), with where the instances of relation
    arguments were computed (`0.3.37`); `run --inspect <ms>` (`0.3.22`) and the workspace
    server's `inspect` (`0.3.20`), every task with what it waits for;
  - tasks have the same names on both machines, by the path by which they came to exist
    (`0.3.18`); `fmt` keeps comments (`0.3.16`).
- **Bounded memory** (`0.3.36`, `0.3.38`; *Decided* 39): futures and channels that nothing
  reaches are collected at safe points, once their table has doubled; their numbers are
  used again; an output waits while the command line has 65,536 unprinted
  (`Config::collect`, `Config::max_pending`, `Machine::resources_live`).
- **Dense relations** (`0.3.25` to `0.3.28`, `0.3.37`; *Decided* 35, 37): a recursion over a
  dense binary relation of 256 to 16,384 constants runs its rounds as products of bit
  matrices, with the rows, rounds and inferences of the joins, on every device (the
  primitive `product`) and on the Apple Neural Engine through Core ML (the device `ane`);
  over numbers as well as constants since `0.3.37`. `streamlog plan` says so, `streamlog
  bench --dense` measures it, `device check --dense-max` checks the largest size.
- **Relation instances on the device** (`0.3.37`; *Decided* 40): what a program asks about a
  set that a task holds is computed on the device that the run names, joins, closures by the
  dense plan, aggregates and all; without `--device` on the CPU, as before.
- **Programs** (`0.3.20`, `0.3.24`, `0.3.36`, `0.3.37`), in `examples/`: a pipeline whose slow
  consumer holds its producer back, a workflow with a deadline and a compensation, a publish
  and subscribe hub, a logic circuit, an authorization service whose memberships change, the
  agent of the ROADMAP's *Outlook* with a stand-in for the model, the hub round after round
  for a run of days (`soak.kl1`), and a network exposure service large enough to keep a GPU
  or the Neural Engine at work (`knowledge/exposure.kl1`).
- **The browser page is online** (`0.3.22`, `0.3.23`): <https://bojingler.github.io/StreamLog/>,
  published from a release's package by a workflow that is started by hand.
- **The evaluation of the skills** (`0.3.41`, `docs/evaluations/0.4.md`): three assistants with
  only the skills and the binary wrote nine programs of streams, failures, time, stopping,
  knowledge and JSON, all with the answers derived beforehand. What they found is under
  *Fixed*; the skills now have the forms of v0.13 in both grammars, whole programs with ends,
  groups and a deadline, and the module `host` with its types.
- **Random programs with v0.13's features** (`0.3.42`): the reference machine checks Theorems 1
  to 3 on them after every step, and every run of the parallel runtime on them must replay on
  the reference machine. What they found is under *Fixed*.
- `docs/features.md`, the detailed description of what the language has; the README names
  each item in one line (`0.3.25`).

### Changed

- **The trace of visible labels is kept only when asked** (`Config::trace`,
  `Config::traced()`): `Machine::trace()` of an embedding host is empty otherwise (`0.3.36`).
- **A rational without a finite decimal is `{"rat": "1/3"}` in every JSON StreamLog writes**,
  no longer the string `"1/3"`; JSON tables read both (`0.3.13`).
- `streamlog run` reads standard input on a thread of its own, at most 1,024 lines ahead
  (`0.3.40`).
- `streamlog_devices::engine` computes relation instances on its device (`0.3.37`).
- CI and the release workflow build with Rust 1.100.1 (`0.3.17`).

### Fixed

- **Input lines were lost while a timer was pending** (`0.3.41`): with the module `host`, a line
  that came while no task received on its channel was dropped, though the timer would have
  brought the program to its receive. It waits now, and the lines behind it. Found by the
  evaluation of the skills.
- **The parallel runtime could show traces that the specification does not allow** (`0.3.42`),
  in programs with channel ends or groups and with unlucky timing: a send went through on a
  channel that nobody could read any more, because the task that had handed the receive end to
  a new task, or had failed, still counted as its holder; a channel took its mark from the
  second of two failures; and what a removal in a group caused was shown before the failure.
  Found by the random programs, about one in a thousand; six loom programs hold it now.
- **`--inputs eager` lost outputs and ended runs with status 4** when an input was read after
  the runtime had reported that it waited (`0.3.26`), and could hold outputs back until the
  next input line (`0.3.42`).
- **`streamlog replay` refused correct runs** of programs with `on` or groups (`0.3.42`). The
  record's format is now 2; a record of format 1 must be made again.
- **The memory limit counted memory that ended threads had freed** (`0.3.38`): a program whose
  threads come and go drifted towards its limit with nothing allocated. The first copy of
  the exposure service on the Neural Engine was stopped so after 2 h 10 min.
- **Programs with ends, capabilities in messages or groups grew slower the longer they ran**
  (`0.3.36`): settling looked at every future and channel ever made.
- `device check` did not have the shape of rule behind the bug that `0.3.0` fixed shortly
  before its release; it has now (`0.3.4`).

### Measured

- **The dense plan against the joins**, in timed runs of 2026-12-18, the median of five, the
  machine given to StreamLog alone (`0.3.27`, `0.3.28`). Seconds of the rounds alone, on a
  *ring* of 16 parts and a *random* relation of 5 % of the pairs:

  | Graph, n | M4 Max: joins, `cores` | dense, `cores` | `metal` | `ane` | Linux: joins, `cores` | dense, `cores` | `cuda` |
  | --- | --- | --- | --- | --- | --- | --- | --- |
  | ring, 1024 | 0.313 | 0.014 | 0.038 | 0.022 | 1.524 | 0.021 | 0.012 |
  | ring, 2048 | 2.036 | 0.066 | 0.074 | 0.077 | 11.598 | 0.091 | 0.041 |
  | ring, 4096 | over the row limit | 0.309 | 0.253 | 0.465 | over the row limit | 0.447 | 0.142 |
  | ring, 8192 | over the row limit | 1.853 | 1.187 | 5.652 | over the row limit | 2.675 | 0.668 |
  | random, 4096 | over the row limit | 0.229 | 0.148 | 0.152 | over the row limit | 0.315 | 0.094 |
  | random, 8192 | over the row limit | 1.443 | 0.502 | 0.955 | over the row limit | 1.644 | 0.377 |

  Where a GPU starts to pay depends on the machine: from about 4,096 constants on the M4 Max,
  from about 1,024 with the RTX 4090.
- **The run of several days** (`0.3.36`, `0.3.39`), on an Apple M3 Ultra that did other work
  meanwhile, to 2026-12-21: 472,950,000 rounds of `soak.kl1` in 72 hours. The resident size
  rose from 47.4 to 67.5 MiB in the first 2 h 36 min and grew by no more than 0.03 MiB in the 69
  hours after (it fell once, to 61.5). **It missed the criterion set beforehand**, 10 % around
  the first hour's value, by reaching 26 %; the owner accepted it on 2026-12-22, because what
  the program holds does not grow: in four hours more, with the runtime's counts, never more
  than 65,542 futures and channels, 8,846 collections, and a heap between 1 and 31 MiB.
  Trials show that other work on the machine raises the resident size in a step while the heap
  stays the same; they do not show the size of the steps in the long run.
- **The exposure service beside it**, 4,096 hosts: 185,000 changes of its policy in 69 hours on
  the GPU, 120,500 in 33 hours on the Neural Engine, without a trend in memory that can be told
  from zero.

### Verified

- `0.3.42` (`6dcca31`), whose code this release has, on 2026-12-22:
  - on an Apple M3 Ultra (macOS): formatting and lints; 419 tests; 367 conformance cases on the
    parallel runtime and on `cpu`, `rows`, `host`, `cores`, `metal`, `opencl`, `ane` and `xpu`, 357
    on the reference machine; the 24 loom programs;
  - on Linux with an RTX 4090: 417 tests; the same cases on the parallel runtime and on `cpu`,
    `rows`, `host`, `cores`, `opencl`, `cuda` and `xpu`; the device checks of `host`, `cores`,
    `opencl`, `cuda` and `xpu`;
  - 34,080 random programs with v0.13's features, four runs of each on the parallel runtime: the
    reference machine could follow every record.
- The Lean proofs are those of `0.3.35`: a build without a warning, and an audit of all 7,291
  constants, which rest on the three standard axioms only.
- Not run: the GPUs under Windows, whose machine was not available. `0.3.26` was the last version
  verified there; CI runs the tests and the CPU devices on Windows at every push.
- The release commit itself was verified on fresh clones; `0.4.1` records it.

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
