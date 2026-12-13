# Changelog

All notable changes to the StreamLog implementation are recorded here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and the implementation follows
[Semantic Versioning](https://semver.org/spec/v2.0.0.html).

Implementation versions are separate from the version of the specification. Each entry names
the specification version it implements. The specification keeps its own change history in
`spec/foundation_specification.md`.

## [Unreleased]

Version `0.1.35` (2026-12-13), the thirty-fifth push after the release; `0.1.34`, `0.1.33`,
`0.1.32`, `0.1.31` and `0.1.30` (also 2026-12-13), `0.1.29`,
`0.1.28`, `0.1.27`,
`0.1.26`, `0.1.25`, `0.1.24`, `0.1.23`, `0.1.22`, `0.1.21`, `0.1.20`, `0.1.19`, `0.1.18`, `0.1.17`, `0.1.16`, `0.1.15`, `0.1.14`, `0.1.13`, `0.1.12` and `0.1.11` (2026-12-11), `0.1.10`, `0.1.9`, `0.1.8`, `0.1.7`, `0.1.6`, `0.1.5`, `0.1.4`,
`0.1.3`, `0.1.2` (all 2026-12-10) and `0.1.1` (2026-12-09) came before. Implements
specification v0.11 (since `0.1.12`); `0.1.9`
to `0.1.11`, v0.10.1 as its author revised it on 2026-12-10; `0.1.8`, the first text of
v0.10.1; `0.1.7`, v0.10; `0.1.6`, v0.9; up to `0.1.5`, v0.8.

### Added (0.1.35)

- Proofs: Lemma 5(e2) at its final instances and Lemma 5(e3)
  (`proofs/StreamLog/Witness.lean`). A path with history is taken head first with the
  unifiers of its S-UNIFY steps (`HPath`); the final instance of a term is the term under
  the unifiers from its step on. On a path to a success leaf every earlier history entry
  has a value of its declared type as final instance, the variable chosen at an S-EXISTS
  step has the entry of the final history at that position (`lemma5_e2_final`,
  `lemma5_e2_intro`, `lemma5_e2_terms`). (e3) as soundness: the goal of every step holds in
  a ground proof tree (`Holds`) whose calls are instances of the clause variants the path
  selected, whose `∃` witnesses are those final instances and whose built-in atoms are in
  their interpretations (`lemma5_e3`); at the query, the answer is the final instance of
  the arguments and the query has such a tree (`lemma5_e3_answer`). Hypothesis, as for
  Lemma 6: the interpretations of built-ins are sets of values (§1.8). Not formulated: that
  every free variable of a goal on the path occurs in the tuple or the history, which would
  make every instance in the tree ground through (e2). With this, every fact, lemma and
  theorem of §4 in the scope of the proof track is proved.
- `lake build` 82 jobs; 4,383 constants (2,019 theorems, 1,825 definitions), only the three
  standard axioms.

### Added (0.1.34)

- Proofs: Lemma 10(c), finitely many instances, and R28 (`proofs/StreamLog/Instances.lean`).
  The dependency graph of §1.9 is data (`DepGraph`: the declarations, their type
  parameters, and their uses with the instance of each); a group is a set of declarations
  that reach each other, and the rule on recursive groups is that a use inside a group has
  parameters of the using declaration as type arguments (`DepGraph.WF`). The least set of
  pairs that contains finitely many given pairs and is closed under uses is finite
  (`lemma10_c`). The proof follows the sketch, with the acyclic order of the groups given
  by the number of declarations reachable from a declaration, which falls when a use
  leaves its group. R28 for `k = 4`: each declaration is a group of its own, `Inst` from
  `d₁(0)` has one pair per declaration, and the type argument of `dᵢ₊₁` has `2^i`
  occurrences of `int` for every `i`. Not modelled: that the graph is the one of the
  program's clauses, and the admissible typing of §2.7 that supplies the first pairs.
- `lake build` 80 jobs; 4,291 constants (1,980 theorems, 1,796 definitions), only the three
  standard axioms.

### Added (0.1.33)

- Proofs: Lemma 10(d) for the rules of §3.3 to §3.6 (`proofs/StreamLog/ObserveProc.lean`),
  as `Observe` had it for the pure search. The erasure of a process replaces every type
  written in a binder by `int` and every instance recorded at a call by the identity; of a
  state, its tasks' (the future store and the mailboxes hold no types). A variant `Bσ` has
  the erasure of `B`. Every transition of a task, error, transition of a state and halt is
  matched on a state with the same erasure, with the same label and a result with the same
  erasure (`lstep_erase`, one case for each of the 25 rules of `LStep`; `raises_erase`,
  `tstep_erase`, `step_erase`), and so is every finite execution (`exec_erase`): the
  traces of a program are the same at every instance of its initial process
  (`lemma10_d`). The hypothesis: the variants of a predicate or procedure at two
  instances differ only in written types and instances (`VariantsUniform`,
  `ProcVariantsUniform`), as variants `Gσ`, `Bσ` do. R-IN reads the type of the
  environment channel's declaration, which erasure does not touch.
- `lake build` 78 jobs; 4,097 constants (1,890 theorems, 1,722 definitions), only the three
  standard axioms.

### Added (0.1.32)

- Proofs: Lemma 8 is complete, with its second part (`proofs/StreamLog/Traverse.lean`).
  - A node whose subtree is finite is traversed in finitely many steps,
    `(N :: Ξ, Y) ↦* (Ξ, Y · η_{l₁} ⋯ η_{lₘ})`, yielding the answers of the success leaves
    below it in left-to-right order, one per leaf (`traverse_finite`). The proof is by
    induction on the length of a list holding the subtree, the children one after the other;
    it takes a step at every node that is not an answer (Lemma 5(b) with the variants of
    §1.7, which exist) and an answer substitution at every success leaf.
  - A node whose subtree is infinite is never left: every configuration reachable from
    `(N :: Ξ, Y)` has a stack longer than `Ξ` (`traverse_infinite`), because an answer's
    subtree is finite and a node with finitely many children whose subtrees are finite has a
    finite one. The coinductive sketch of the specification is stated as an invariant of
    every finite sequence of steps.
  - At the root: a finite tree is exhausted with all its answers in order, an infinite one
    never (`lemma8_finite_root`, `lemma8_infinite_root`); with `lemma8_exhausted`, a
    traversal is exhausted exactly when its tree is finite.
- Proofs: Lemma 6(c) is complete, with its collection and action levels
  (`proofs/StreamLog/Levels.lean`). At exhaustion an `all` in a well-typed state has
  collected `{ tη | η ∈ Y }` (`lemma6_c_collection`); the set value that R-ALL-DONE and
  R-ALL-FAIL compare with the destination is one term for the query and the template
  (`lemma6_c_action`), so whether the task continues or raises `fail` is a function of the
  query, the template and the destination. That needs `≺` to be a strict total order on
  the collected values (`Program.StrictTotalOn`), which §1.2 states for the name-free values
  of a type and the development does not assume of its parameter `Program.lt`: a
  hypothesis, named.
- `lake build` 76 jobs; 3,921 constants (1,758 theorems, 1,688 definitions), counted by the
  module that defines them, and only the three standard axioms.

### Added (0.1.31)

- `streamlog bench` measures integer arithmetic (docs/syntax.md, *Host interface*):
  one task sums a thousand consecutive integers by a pure predicate, `--rounds` times, from
  a start of one machine word, two, six and 52 words, once adding the numbers and once
  their squares. The calls, built-ins included, are counted and must be the number known in
  advance. The CLI test checks the eight rows.

### Measured on the M4 Max (0.1.31; 2026-12-13)

In a slot that the other sessions on the machine had made silent (CPU 3.5 % before the
start), from 12:51 to 12:54; the median of five runs (README, *Speed*).

- Arithmetic, in numbers summed per second: from 0, 1.67 M adding the numbers and 1.31 M
  adding their squares; from 10^30 (two words) 1.40 M and 1.09 M; from 10^100 (six) 1.35 M
  and 1.03 M; from 10^1000 (52 words) 1.20 M and 0.41 M. Leaving the machine word costs
  about a sixth; addition grows slowly with the length, multiplication with its square.
- Or-parallel search, the first timed run since 0.1.11 changed the hand-over: one `all`
  1.683, 0.433, 0.243, 0.197, 0.198 s on 1, 4, 8, 12, 16 workers (0.1.3: 1.682, 0.436,
  0.249, 0.203, 0.197 s); one `once` 1.685, 0.436, 0.251, 0.201, 0.216 s (0.1.3: 1.684,
  0.435, 0.263, 0.217, 0.213 s).
- Top-down 9.13 M LIPS on one worker, 97.97 M on sixteen (0.1.3: 9.09 M, 92.39 M).
  `ext(path)` of 5.1 M rows: `cpu` 3.588 s, `cores` 0.346 s, `metal` 2.333 s, `opencl`
  3.984 s, as with 0.1.3; its batches 0.393, 0.329, 2.223 and 2.829 s.

### Fixed (0.1.30)

- **On the parallel runtime, a list built by a recursive clause with an output pattern
  cost a square of its length, and the naive reverse a cube.** An output pattern in a
  clause head stands for an equation at the front of the body that is repeated at its end
  (`docs/syntax.md`, *Patterns and clause sets*). The repeated equation unifies the term
  the first one bound with itself, and unification walked the whole output built below
  it to find that out. Now the same term of the code read in the same frame unifies at
  once, and so does a value with itself (`Store::unify_step`). On the Linux machine,
  single runs: a list of 8,000 elements 2.06 s before, 0.013 s after; 64,000 elements
  more than a minute before, 0.052 s after; the naive reverse of `examples/nrev.kl1` on
  1,000 elements 9.33 s before, 0.258 s after. Found by timing the classics. Two tests in
  `crates/streamlog-pim/tests/unify.rs`: the first waits in vain on the old engine; the
  second compares the same term of the code bound in two frames, `cons(1, nil)` and
  `cons(2, nil)`, which a shortcut that ignores the frame takes for equal. That fault
  passed every other test of the workspace.
- The differential test of generated queries failed on the Windows machine (64 cores,
  among the other tests): it requires that idle workers take over a part of some
  generated `all` and of some `once` or `if`, and there 1 part and none were taken in
  36,808 runs, although long searches split well (the queens of eleven 24.7 times as fast
  on 63 workers as on one, untimed). A waiting worker wakes there more slowly than these
  searches end. When no generated search of a kind is split, the test now requires a long
  search of that kind, over the 4,096 lists of twelve bits, to be split and to give its
  known answer, and says so in its output; forced on that machine, each was split into 22
  parts. Where short searches split, on the M4 Max, under Linux and on GitHub's Windows
  runners, nothing changes.

### Measured on Linux (0.1.30; 2026-12-13)

On the machine x1 (AMD Threadripper PRO 9985WX, 64 cores, 128 threads; NVIDIA GeForce RTX
4090; Ubuntu 26.04), given to StreamLog alone, from 10:05 to 10:20; the median of five
runs each.

- The classics of `examples/` with `streamlog run <file> --workers n`, the wall time of the
  whole command (README, *Speed*, *The classics*). The queens of twelve: 40.744 s on one
  worker, 3.536 s on sixteen, 1.566 s on 128 (26 times as fast). The ring of 10,000 tasks,
  a million passes of the token: 1.094 s on one worker, slower on more (3.633 s on 128).
  The tree of a million tasks: 2.998 s on one worker, 1.368 s on eight, 3.172 s on 128,
  with 355 s of CPU time. The naive reverse, one task: 2.1 to 2.4 M LIPS.
- `streamlog bench`, against 0.1.2 and 0.1.3 on the same machine: top-down 4.45 M LIPS on
  one worker (4.47 M), 77.41 M on sixteen (78.59 M), 368.12 M on 128 (348.18 M); one `all`
  3.196 s on one worker, 0.256 s on sixteen, 0.179 s on 32, 0.194 s on 128 (0.1.2: 0.259,
  0.187, 0.191 s): the change of 0.1.11 to the hand-over left a wide tree as fast as it
  was. `ext(path)` of 5.1 M rows: `cpu` 5.455 s, `cores` 1.334 s, `opencl` 1.043 s, `cuda`
  0.762 s, as with 0.1.3.

### Fixed (0.1.29)

- The browser page (`web/index.html`) set the example's text but not the menu: a browser
  that restores form fields on a reload showed one example's name over another's program.
  Loading an example now sets the menu too. Found on a screenshot of the page in a
  headless Chrome.

### Added (0.1.28)

- Proofs: the ordered search tree, Lemma 8 (I2) and (I3), and Lemma 6(c) for the traversal
  (`proofs/StreamLog/Tree.lean`).
  - Paths in left-to-right order (`PathLeft`, under which neither path is a prefix of the
    other). Nodes stay what `Node` made them, any branch that S-steps put at a path; two
    nodes at one path are variants (`Node.variant`, Lemma 6(a) along the path) and have as
    many children (`Node.child_lt`).
  - Every configuration of the traversal is a prefix of the tree (`Trav.prefix`): its
    entries with their paths, the success leaves to its left with their answers, and a
    finite list holding every node to its left. One more invariant carries the induction:
    every node is to the left of the stack, a proper ancestor of an entry, or an entry or a
    descendant of one.
  - Lemma 8 (I2) (`lemma8_I2`): the entries are nodes, at paths pairwise in left-to-right
    order, so distinct and none an ancestor of another. (I3) (`lemma8_I3`): the nodes to the
    left of the stack are finitely many and closed under descendants, `Y` lists the answer
    substitutions of the success leaves among them in left-to-right order, one per leaf,
    and every other success leaf is an entry or below one. The exhausted case
    (`lemma8_exhausted`): the whole tree is finite and `Y` lists all its success leaves.
    "Completely visited" is read as this; that each such node once stood on a stack is not
    stated.
  - Lemma 6(c), the traversal (`lemma6_c`): two traversals that exhaust the tree end with
    the same `Y`; two configurations with one answer yielded have the same answer, the first
    answer substitution; exhaustion without an answer excludes any answer. So what `once`
    and `if` see is a function of the query. The collection and action levels follow from
    the rules of §3.5 and are not formulated.
  - Hypotheses as for Lemma 6 (`TreeOk`): the program well-typed, S-CALL with the variants
    of §1.7, the built-ins' interpretations of values, the root well-moded.
  - `lake build` 72 jobs; 3,884 constants (1,732 theorems), only the three standard axioms.

### Added (0.1.27)

- StreamLog in the browser (`web/`, `crates/streamlog-web`; README, *In the browser*): the
  front end, the checker and the reference machine built for WebAssembly, with a page
  that checks a program, runs it and explores every interleaving, with the texts and exit
  statuses of `check`, `ref run` and `ref explore`, input lines read as `run` reads them,
  and a few examples. It runs in a worker, so a long run does not freeze the page and
  *Stop* ends it. The module has no imports and is about 2 MB; the standard library is
  in it. Not in it: the parallel runtime and the devices.
  - A browser's stack is smaller than the command line's: a program nested more than
    about a thousand levels deep is refused with status 70, and the module is renewed,
    so the next call works.
  - Tested natively (`cargo test -p streamlog-web`), through the glue under Node or
    JavaScriptCore (`web/test.js`, 11 cases), and as a page in a headless Chrome
    (`web/selftest.sh`, 7 cases, through the worker). CI builds it, lints it for
    WebAssembly and runs `web/test.js` under Node on Linux; the release workflow packs the
    page with its module.
  - `streamlog-web` is the third crate with `unsafe` code, in its WebAssembly exports only
    (`src/wasm.rs`), each block with its reason.
  - Putting the page on the web is a publication and has not been done.

### Added (0.1.26)

- Release binaries (`.github/workflows/release.yml`): the `streamlog` command line built for
  Linux on x86-64 and on ARM, macOS on Apple silicon and Windows on x86-64, checked on the
  sieve example, and packed with `LICENSE`, `README.md`, `THIRD-PARTY-NOTICES.txt` and a
  SHA-256 checksum. It runs when a tag `v*` is pushed, and by hand; the packages are the
  artifacts of the run. It publishes nothing: making the GitHub release is the publisher's
  step (README, *Building and testing*).

### Added (0.1.25)

- Proofs: Lemma 6, search determinism up to variant equivalence
  (`proofs/StreamLog/MguVariant.lean`, `Determinism.lean`).
  - Mgus are unique up to renaming: for two mgus of one problem some renaming, which leaves
    every variable outside the problem alone, relates them variable by variable
    (`IsMgu.variant`). It rests on `Ren.extend`: an assignment injective on a finite set
    extends to a renaming.
  - Variant equivalence of branches and stacks as §3.4 defines it (`Stack.Variant`:
    branch-wise, each pair by its own renaming).
  - Lemma 6(a): two variant stacks step to variant stacks, and one head is an answer iff the
    other is (`lemma6_a`); all successors of one stack are variants, whatever mgu
    representative and fresh variables are chosen (`SStep.det`).
  - The step-for-step part of Lemma 6(b): two traversals of a realized query of the same
    length have variant stacks and the same answer substitutions (`lemma6_b`), so the
    answer sequence of the reference traversal is determined uniquely.
  - Hypotheses: S-CALL takes the variants of §1.7 (now renamings of variables only, since a
    pure clause has no names), the built-ins satisfy (B1)–(B4) with interpretations of
    values, and the branches are well-moded (the root, or for 6(a) the head of the second
    stack, which enters only through the freshness of its goal's binders).
  - `lake build` 70 jobs; 3,774 constants (1,661 theorems), only the three standard axioms.

### Added (0.1.24)

- The generated programs with notation (`streamlog_gen::concurrent_twin`) now write
  rational expressions too: rational literals such as `3/4`, integers at type `rat`,
  `+`, `-`, `*`, `/` and negation, and variables of type `rat` bound by an equation, with
  the calls of `rat::add`, `rat::sub`, `rat::mul` and `rat::div` as their meaning written
  out. A literal on the right of `/` is written in parentheses, `x / (3/4)`, as the reader
  requires.
- The twin test (`streamlog-psi/tests/notation.rs`) also prints each program with notation in
  the KL1-flavoured syntax, reads it back with that front end and requires the same traces,
  deadlocks and runs that never end as the meaning written out: 150 programs by default,
  1,998 of 2,000 at `STREAMLOG_PROPERTY_RUNS=2000` (two too large to explore). Two more
  injected faults are caught: rational division elaborated as multiplication, and the KL1
  printer leaving out the parentheses around a right operand.

### Changed (0.1.23)

- A message of the checker about one action or atom of a body now stands at it, line and
  column, where it stood at the start of the clause before (`docs/syntax.md`,
  *Diagnostics*). The lowering records where each node of each body was written
  (`Sources::spans`, one entry per node in the order the checker visits them), and the
  checker says which node a message is about (`CheckError::at`; `Sources::spot_at` gives
  the position). A mistake in a clause of a clause set points into that clause, though the
  checker sees the set as one chain of `if`s; a capability used twice points at the earlier
  use; a message about the end of a body (an output left unbound) or about a declaration
  still stands where the clause or declaration begins, and so does one about the expansion
  of operator notation, whose nodes are not those of the source. The command line, `streamlog
  mcp`'s `check` and the embedding API show it. `tests/positions.rs` in streamlog-check holds
  the two counts together for every program of the repository (138) and checks six messages
  at their columns; two injected faults (the lowering skipping `0`, the checker not counting
  the nodes of a goal) are each caught.

### Added (0.1.22)

- Proofs: fresh variants exist (`proofs/StreamLog/Variants.lean`). That S-CALL can always
  take variants of the clauses apart from a branch was the hypothesis `VariantsExist` of
  Lemma 5(b). For the variants of §1.7 as a relation it is now a lemma: one renaming, built
  from transpositions, moves every variable of the clauses of a predicate outside any
  finite set (`Ren.apart`), and the clauses renamed by it are variants
  (`variantsExist_of_clauses`). Lemma 5(b), "an S-rule applies", holds without hypotheses
  for such a program (`lemma5_b_progress_clauses`). `lake build` 66 jobs; 3,671 constants
  (1,618 theorems), only the three standard axioms.

### Added (0.1.21)

- Proofs: typing is invariant under renaming (`proofs/StreamLog/Rename.lean`,
  `RenameTask.lean`), the first item of the proofs that release 0.2 names.
  - Renamings are bijections of the variables and of the names, applied to every
    occurrence, binders included. They preserve every judgment: terms, queries, pure goals
    and processes (`Typed.ren`).
  - A variant of a well-typed clause is well-typed (`PureClauseOk.ren`,
    `ProcClauseOk.ren`; for a procedure, the names of `Ext` are left alone). Until now
    this was part of the hypothesis `Program.Ok`. `Program.OkC` states the standing
    hypotheses on the clauses as written, with the variants that R-PROC and S-CALL take
    being those clauses renamed at an instance substitution; it implies `Program.Ok` and
    the hypothesis `VariantsClosed` of Theorem 1 for v0.10.1, so Theorem 1 holds under it
    (`theorem1_clauses`, `theorem1_closed_clauses`).
  - The typing of a task is invariant under its renaming, its search status included
    (`TaskTyped.ren`, `WT.ren_task`): Theorem 1 holds for every representative of a task
    identified up to renaming, as §3.1 identifies them (`theorem1_ren`). For a searching
    task this rests on the reference traversal being equivariant (`Trav.ren`, with
    `SStep.ren` and `IsMgu.ren`) and on two facts about the program as a parameter,
    which stay hypotheses: a renaming of a list of variants is a list of variants
    (`VariantsRen`; proved for the variants of §1.7 as a relation, `clauseVariants_ren`),
    and the interpretations of the built-ins consist of values (`InterpGround`).
  - `lake build` 64 jobs; every one of the 3,618 constants of the development (1,591
    theorems) depends only on `propext`, `Classical.choice` and `Quot.sound`.

### Added (0.1.20)

- Guides for programmers who come from a related language (`docs/guides/`): from
  Prolog (modes and types, `findall` and `setof` against `all`, cut, negation, `is`,
  assert, I/O), from KL1 and GHC (guards and `otherwise`, streams as channels, shared
  variables as futures, merging, shoen, perpetual suspension as a deadlock, the search KL1
  left out), from actors (mailboxes as channels, request and reply, futures, supervision,
  stopping, the actor nobody stops), and from Datalog (tables and rules, bottom-up queries
  on the CPU and on devices, left recursion, comparisons, aggregates and why sets need
  care). Each starts with a table of idioms, with the StreamLog form or the reason there is
  none. Their seventeen programs are held to their traces on both machines by the test
  suite (`tests/skills.rs`), as the skills' programs are.
- Syntax highlighting (`editors/vscode/`): TextMate grammars of the formal and the
  KL1-flavoured syntax (declarations and the names they declare, clause heads, keywords,
  the built-ins of the reserved namespaces, types and type parameters, numbers and
  rationals, strings, comments, operators, and KL1's variables), with a language
  configuration for comments and brackets, as an extension that Visual Studio Code loads
  from the directory; JetBrains IDEs import it as a TextMate bundle. Its patterns compile
  in Onigmo, the engine of the TextMate family. `tests/editors.rs` requires a pattern for
  every keyword and reserved namespace, and the extension's version to follow the
  workspace. It is not published anywhere.

### Added (0.1.19)

- Generated programs with notation. `streamlog_gen::concurrent_twin` writes a program
  twice from one sequence of draws: with the notation of the concrete syntax (integer
  expressions with `+`, `-`, `*`, `div`, `mod` and negation in actions and equations;
  comparisons of expressions and of constants as conditions, in ASCII and Unicode; conditions
  of several atoms after `if` and `once`; lists, with `[h | t]`; predicates with patterns in
  their heads; procedures written as clause sets with guards), and in the language of the
  specification, spelled out by the generator itself, so that the front end's elaboration
  is not consulted. `tests/notation.rs` in streamlog-psi explores both forms under every
  interleaving and requires the same traces, deadlocks and runs that never end: 150
  programs by default, 1,999 of 2,000 with `STREAMLOG_PROPERTY_RUNS=2000` (one too large
  to explore). The differential test of the parallel runtime against the model and the
  theorems as properties now take every other program with notation. Five faults injected
  into the elaboration are each caught: `>` and `>=` with their operands not swapped,
  negation as `a - 0`, `-` as addition, a clause's guard dropped. `concurrent_program` draws
  as before, so the older tests keep their programs.
- Conformance case O41 (below).

### Fixed (0.1.19)

- A condition without variables that needs a generated predicate, such as
  `if 1 div 0 > 0 then … else …` (a `div` stays in the condition, since it has no answer for
  some values), was refused: the predicate generated for it had no parameter, and a
  predicate has at least one (§1.6). It now gets an input of type `int` that it does not
  use, called with `0` (docs/syntax.md, *Where the calls go*; O41). Found by the first
  generated programs with notation.

### Added (0.1.18)

- `streamlog mcp`, its second step (ROADMAP, *Decided*, item 32), which completes it as
  decided. **Live runs**: `start` runs a program as `run` does, but leaves it open,
  *waiting*, when it is quiescent with no input left, with the channels it receives on;
  `offer` gives it an input (R-IN) and lets it go on, refusing one for a channel that no task
  of the waiting run receives on; `events` returns what it kept and lets a paused run go on;
  `stop` ends it from outside (status 4), with what the machine says of its last state. On
  both machines. **The reference machine one transition at a time**: `ref_start`, `ref_step`
  (by task, by rule, or the next ready task in turn; `input` takes R-IN with its value; up to
  10,000 at a time, ending early at R-HALT, when only inputs are enabled, or when what was
  named has nothing enabled) and `ref_state` (every task with its status, process and the
  rule of the transition it has enabled; mailboxes; futures; and the validator's verdict,
  the search invariant checked by the traversal witness, never by searching for a prefix,
  R19). Every state the stepper reaches is validated.
- Cancellation of every evaluation: a cancelled `explore` stops within 256 states
  (`streamlog_psi::every_run_with`, which asks whether to stop), a cancelled `test` after
  the file under way (`test_files` asks after each file); neither gets a response.
- Tests in conversation: a live run on both machines (waiting, a refused input, offers, a
  waiting run that does not move, the halt, a stop while waiting, and `run` ending where
  `start` waits); the stepper (rules in order, by rule and by task, a task that is gone,
  R-HALT, R-IN with its value, a searching task validated by its witness, a handle of
  another kind refused); a cancelled exploration that gets no response.

### Added (0.1.17)

- `streamlog mcp`, the workspace server (docs/syntax.md, *The workspace server*; ROADMAP,
  *Decided*, item 32), first step: StreamLog over the Model Context Protocol on standard
  input and output, for an assistant, on the files of one directory, which stay the source.
  Nine tools: `check`, `definitions` (every name with kind, signature, file and line, or one
  name as written and expanded), `define` and `remove` (a file is written only when the
  whole program from the given root checks with the change, atomically, and only if no file
  the check read changed meanwhile; the result counts the clauses removed and added and
  gives the warnings, a message about the new text at its line there), `query` and `next`
  (answers in the order of the reference traversal, a handle while the search has
  alternatives left), `run` (the parallel runtime with one worker by default, or the
  reference machine; inputs up front), `explore`, `test`. Every evaluation is bounded by a
  budget of steps, with a backstop of time marked as not reproducible; a run ends each call
  halted (0 to 3), stopped from outside (4), in a resource stop (5), or paused, without a
  status. Events keep the canonical form of `--trace`. At most 16 handles; one closed to
  make room is reported, a run as stopped from outside. A cancelled call gets no response,
  and what it found stays with its handle. Reads and writes stay inside the directory,
  symbolic links resolved. Every call goes to `.streamlog/transcript.log`, one write per
  entry, rotated at 10 MiB under a lock that a crashed server cannot hold for ever. The
  protocol is MCP 2026-07-28 (`server/discover`, per-request versions, `resultType`,
  `serverInfo`, cache fields) together with the handshake of 2025-11-25 and 2025-06-18 and
  `ping`. The memory limit of the server is 2 GiB. JSON is read and written by a module of
  the crate, without a dependency.
- The plugin `streamlog` declares the server (`mcpServers` in its manifest, with
  `--root ${CLAUDE_PROJECT_DIR}`).
- A budget for the parallel runtime: `Config::budget`, the transitions a run may take;
  `Event::Paused` when it is spent, with every task held at a safe point (a worker takes a
  turn's transitions from the budget first and gives back what it did not use, so a run
  takes exactly its budget); `Machine::resume`, `set_budget`, `hold` and `budget_left`,
  which, once no task can move, waits for the turns still under way, so that the count is
  exact after any event (the first CI run on Linux showed the refund of a turn arriving
  after the outcome was read).
  With a budget no search hands parts to other workers. Tests in `tests/pause.rs` (a run
  pauses and goes on with the same labels on one, two and four workers; on one worker it
  pauses at the same point every time; a pause is neither quiescence nor a deadlock; a
  budget of exactly the transitions of a run completes it; nothing moves while paused;
  `hold`), and a loom model, `a_paused_run_loses_no_wake_up`: a channel's wake protocol
  under a budget of two transitions, so that the run pauses at every point of it. It runs
  at one preemption (37,451 executions); at two it passed once with 3,930,083 executions
  in six minutes, and at three it did not end in twenty.
- The parser records where every item ends; `streamlog_syntax::item_spans` gives the items
  of a file with their kind, name and extent, and `load_with` loads a program with every
  file read through a given function.

### Changed (0.1.17)

- Loading for the command line goes through one module (`loading.rs`) that returns the
  messages as data, for the command line to print and the server to return. The output of
  the command line is unchanged.
- `streamlog test` keeps its results as data per file (passed, failed, skipped, and for
  the server's runs with a budget, not concluded).

### Fixed (0.1.16)

- `streamlog ref explore` reported "some run never ends" for every cycle of states, fair
  or not. Under §3.7 a run that never ends is a fair infinite execution, judged per task:
  two tasks that pass a ball forever while a third could stop them are not one, since a
  fair scheduler lets the third act. Only fair runs are reported now, as a shortest schedule
  into a cycle and the cycle, which repeated is a fair run.
- It compared states as they are, so a server that answers on a fresh reply channel every
  round, or a search `p(x) :- p(x)` that takes a fresh variant at every call, never came
  back to a state it had seen and ran into `--max-states`. States are now taken up to
  renaming (§3.1): task identities, allocated names and variables (a search stack branch by
  branch) are numbered canonically, mailboxes and futures that nothing can reach any more are
  dropped (the specification never deallocates them), and bookkeeping that no rule reads is
  left out (the traversal witness, the types of a search, the counters of fresh names).
- An exploration cut off by `--max-states` or by the memory limit was an error without a
  result. It now prints what it found and says that it is incomplete (status 5 as before):
  what it found is real, but a `none` is not concluded.

### Added (0.1.16)

- `streamlog_psi::fair`: fair runs in a graph of states taken up to renaming. Tasks are
  numbered by age, so a surviving task keeps its number, and every edge records the task
  that acted, whether it was R-WAKE, and the task that ended. In a strongly connected
  component, every task numbered at or above the least number `m` at which a task ends in
  it disappears after finitely many rounds and owes nothing; for those below `m`, (i) a
  task enabled and idle throughout rules the component out, and (ii) a task suspended
  throughout while R-WAKE for it is enabled somewhere has those states removed and the rest
  asked again, with `m` computed again. The cycle reported is built through every edge and
  state an obligation needs and checked by the rule for a single cycle first. Unit tests on
  hand-made graphs, among them a refinement that raises `m` and so gives a task an
  obligation it did not have.
- `streamlog_psi::canon`: the canonical form of a state, and `Exploration`, the options of
  `every_run` (`max_states`, `max_transitions`, `keep`, `validating`, `up_to_renaming`).
- `tests/explore.rs` in streamlog-psi: a ping-pong with a stopper (no fair run never ends;
  the old exploration said one did), a spinning task and two identical ones (both act in
  the cycle reported), starvation (a receiver woken every round and never served is a fair
  run that never ends, and is reported), a fresh reply channel and an endless search (cycles
  only up to renaming), the search of R21 (§4.5: the witness gains a copy of the answer at
  every yield, so it must stay out of the state), a server whose handlers end every round
  with an older task that is idle (none never ends) or acting (one does), explored to a
  bound since such a program has infinitely many states (a finished handler can wait for
  its R-END while the server goes on), and a cross-check: on the examples of the
  specification, the programs of the file and generated programs, the exploration up to
  renaming and the one without it agree on every trace, on deadlocks and on runs that never
  end wherever both are complete. Seven injected faults are each caught: no fairness at all,
  edges merged across the tasks that acted, variables not renamed, unreachable mailboxes
  kept, the witness kept in the state, `m` not computed again after a refinement, and the
  refinement for (ii) left out.

### Changed (0.1.16)

- Continuous integration runs on pushes to `next` (and pull requests) only. A round goes to
  `next` first and `main` moves to the same commit once the checks are green there; the
  checks belong to the commit, so the run that the move to `main` started tested the same
  tree a second time.
- ROADMAP, *Decided*, item 32: `streamlog mcp`, as the user decided it, and the three rounds
  it comes in.

### Added (0.1.15)

- `streamlog query <file> <query>`: a pure query asked of a program, with its answers
  printed one per line, `X = [1, 2], Y = []`, `yes` for a query without variables, `no`
  when there is none (status 0 with an answer, 1 without). `--answers <n>` stops after `n`,
  `--max-steps <n>` stops a search without end with status 5. Without a query, a prompt
  `?- ` reads queries from standard input and gives the answers one at a time: `;` asks for
  the next one, any other line stops with `yes`, and `no` says there is no further answer;
  an answer after which the search has no alternative left is followed by `yes` at once.
  The file is read again for every query (ROADMAP, 0.2, *Tools*; docs/syntax.md, *Queries*).
- A query is a condition as after `once`, in the syntax of the program, with notation. It
  becomes the clause of a generated predicate `query` whose parameters are its variables,
  all of mode `−`, and the initial process asks it: so it is checked as a clause is
  (well-typed, determined, well-moded, which means ground answers), and elaborated as a
  clause body. Its variables are found as those of a clause head are, and their types are
  inferred as those of implicit variables are. A call of a library predicate that the
  program does not include is refused with the include line it needs. Messages about the
  query stand under the file name `<query>`.
- The answers come from the pure engine, one at a time (`streamlog_pim::Answers`, with
  `next(steps)` and `more()`), in the order of the reference traversal: a test holds them
  to `Traversal` of the reference machine, in order and multiplicity, on thirteen queries
  over tables, recursion, enumerating library predicates and both syntaxes, and an injected
  fault (the values of an answer reversed) is caught. `Search::has_alternatives` says
  whether a choice point is left after an answer.
- `streamlog_syntax::load_query(src, syntax, path, query)` gives the program asked a query
  and the names of its variables.
- Messages about a program show the line of the source with a mark under the column
  (docs/syntax.md, *Diagnostics*): those of the reader and the front end at their column, a
  warning of `check` at the variable, and a message of the checker, which names a place
  such as `clause 2 of p`, at the line where that place begins, now also with its line and
  column (`file.kl1:6:1: clause of greet: …`). The loader records where every place begins
  (`Sources::spots`, `Sources::spot`); `streamlog_syntax::excerpt(src, line, col)` draws the
  lines. A message about an included file shows that file's line, one about a module of
  the library the module's.

### Changed (0.1.15)

- Two `Sources` that differ only in where their places stand are equal: a position is no
  part of a program's meaning.
- ROADMAP said the version was `0.1.12` since `0.1.13`.

### Added (0.1.14)

- **Included files** (docs/syntax.md, *Included files*; ROADMAP, *Decided*, items 28 and
  29). `:- include("shapes.kl1").` in the KL1-flavoured syntax, `include "shapes.sl"` in
  the formal one, relative to the including file. A program is its root file and every file
  it includes, transitively, each read once by its canonical path, so a double include and
  a cycle are harmless; each file is read in the syntax its name says. Every name is
  declared once, in one file, and the clauses of a predicate or procedure stand in the file
  that declares it; the initial process stands in the root. Messages name the file and the
  line: `shapes.kl1:4:1: …`, and for the checker's messages about an included declaration,
  `shapes.kl1: clause 1 of area: …`. `include` is a reserved word.
- **The standard library** (docs/syntax.md, *The standard library*): `listkit` (lists:
  `length`, `append`, `reverse`, `nth`, `last`, `take`, `drop`, `elem`, `select`,
  `permutation`, `split`, `zip`, `concat`, `sum`, `rat_sum`, `msort`, `to_set`, `max`,
  `min`, and their helpers), `mapkit` (finite maps as `set(pair(k, v))`: `get`, `has`,
  `put`, `del`, `keys`, `values`, `of_list`, `put_all`) and `numkit` (`between`, `numlist`,
  `abs`, `sign`, `min`, `max`, `gcd`, `lcm`, `pow`, `isqrt`, `divides`, `even`, `odd`,
  `rat_ceiling`, `rat_abs`, `rat_sign`). Written in StreamLog in `lib/`, built into the
  binary, included with `include listkit`. Every name is qualified with its module,
  `listkit::append`, so a program keeps its own `append`. The documentation says which
  predicates enumerate and pins the edge cases: `zip` of unequal lengths fails, `get` of a
  key with two pairs gives both values, the least first, `pow(0, 0)` is 1 and a negative
  exponent fails, `gcd(0, 0)` is 0, `divides(d, n)` says that `d` divides `n`. The tests
  in `lib/tests` hold each module to these answers on both machines, in both syntaxes.
- **`streamlog_syntax::load_file(path)`** and `load_in(text, syntax, path)` for hosts.
  `load_formal` and `load_kl1` include modules of the library and refuse an included
  file with a pointer to `load_file`; `Diag::file` and `Diag::located` name the file of a
  diagnostic.
- **Notation cases O38 to O40**, in 9 files and three included ones
  (`conformance/notation/include/`): three files in both syntaxes with a double include and
  a cycle (O38); a name declared in two files, a clause apart from its declaration, an
  initial process in an included file, a missing file (O39); the library, a program's own
  `append` beside `listkit::append`, a clash with a module, an unknown module (O40).
  `streamlog conform` runs 264 cases on the parallel runtime.

### Changed (0.1.14)

- `streamlog fmt` prints the file it is given, with its include lines; `fmt --expand`
  prints the whole program in the order the files were read. `fmt --kl1` refuses a program
  in which any file declares a name the KL1-flavoured syntax cannot spell.
- `streamlog test` skips a file without an initial process, a file to include, and counts
  only the files it tests.
- The examples hull and sudoku use `listkit`; hull's heads are patterns now. Their traces
  are unchanged.
- A diagnostic without a position is printed with a space after the file name.

### Added (0.1.13)

- **Patterns in clause heads** (docs/syntax.md, *Patterns and clause sets*; ROADMAP,
  *Decided*, items 23 to 26). A head argument may be any term without operators:
  `app([H | T], M, [H | U]) :- app(T, M, U).`, `d(num(_), num(0)).`, `code(1/2, "half",
  -1)`. Each pattern becomes an equation at the front of the body, the inputs first; an
  output pattern whose variables the inputs leave unbound is equated once more at the end,
  for the mode rules (Appendix C). A variable twice in a head is a test of equality,
  literals compare by value (`2/2` is `1`), and a set pattern must be a value.
- **Clause sets for procedures.** A `proc` may have several clauses, standing together,
  with patterns at its `+` value parameters and a guard before `|`, written like a
  condition after `if` (with `(∃x:τ)` binders before it in the formal syntax). The first
  clause that matches and whose guard holds is taken. They translate to one clause whose
  body is a chain of `if`s over generated predicates, and the last clause becomes plain
  actions, with no failing branch: N42 shows that none could be typed. So the front end
  proves that the clauses cover every value (a Maranget usefulness check, with a missing
  call such as `q(ping, _)` in the message; a clause with a guard or a repeated variable
  covers nothing) and that every clause can apply, comparing values, not spellings. In the
  formal syntax a misspelt constant in a head is a variable, and the message on the clause
  it hides says so.
- **The anonymous variable `_`**, in both syntaxes: a variable of its own at each
  occurrence, bound at the front of its clause. Printers keep `_`; `fmt --expand` numbers
  each occurrence.
- **A warning for a named variable that occurs only once in its clause**, from `streamlog
  check`, on standard error and with status 0, in both syntaxes. Names that start with `_`
  are exempt.
- **The guard bar.** In the formal syntax `x < y | …` begins a guard and `x<y> . …` a
  send; the parser looks for a `|` at bracket depth zero before the clause ends, and reads
  a body with a `|` of its own as a body, so that the checker still refuses it with §1.6.
- **Notation cases O25 to O37**, in 21 files and two expansions: patterns, their
  expansion and answer order (O25), a bound output that fails at the head (O26), repeated
  variables and literals (O27), the rejections of unbound output patterns, `_` at an
  output, operators, set patterns with variables and guards in pure clauses (O28, O29), GPU
  eligibility with a constant and with a constructor in the head (O30), clause sets with
  guards and the bar (O31, O32), non-exhaustive sets and a guarded last clause (O33), an
  unreachable clause and a misspelt constant (O34), patterns at a promise or output (O35),
  an error reported against the clause as written (O36), and clauses apart (O37).
  `streamlog conform` runs 255 cases on the parallel runtime.

### Changed (0.1.13)

- The examples bank, derivative, nrev, quicksort, queens, sudoku, money and zebra use
  patterns, clause sets and `_`, with their traces unchanged; no example has a warning.
  So do the idioms of the streamlog-programming skill, which gains an idiom of a clause set
  with a guard, rejections for patterns and clause sets, and a sixteenth rule.
- Checker messages name what was written: an output pattern that the body leaves unbound
  (`the output pattern pair(x,z) leaves z unbound`), the clause of a clause set that fails
  to type (`clause 2 of q: …`), the head pattern that keeps a predicate from GPU
  eligibility, and `_` as `_`.
- A clause head with an operator is refused with *a pattern has no operators* (O22).

### Added (0.1.12)

- **Qualified names that a program declares** (specification v0.11, §1.1). In every
  namespace but the twelve reserved ones (`int`, `rat`, `string`, `ord`, `set`, `list`,
  `option`, `pair`, `ch`, `fut`, `prom`, `std`), a program declares `ns::name` for data
  types, constants, constructors, tables, predicates and procedures, in both syntaxes. The
  namespace is spelling only: `lists::len` and `len` are two predicates. Values with
  qualified constructors print and are read on input lines as written, and a predicate with
  a qualified name runs under `@gpu all` on every device. Nothing can be declared in a
  reserved namespace, and a name there that is not built in is not a predicate. Variables,
  type parameters, channel names and future names are never qualified, and a name with two
  `::` is refused.
- **The cases N40 to N42 of §2.6**, in six files: N40 and a second program that declares
  `len` beside `lists::len` (accepted), N41 with its three programs (`pred int::twice`,
  `data set::bag = set::empty`, a call of `std::now`), and N42, a procedure whose only
  branch fails and which still has to use its promise parameter. `static/` has 59 files,
  and `streamlog conform` runs 234 cases on the parallel runtime.

### Changed (0.1.12)

- **Specification v0.11**, copied verbatim to `spec/foundation_specification.md`. Besides
  qualified names, it states which orders in a program carry meaning (§1.6: the
  constructors within a data declaration and the clauses of one predicate, nothing else),
  folds in the corrections of v0.10.1, and adds to Appendix C a note on patterns, clause
  sets and included files. No typing rule and no rule of §3 changed, so the proofs, the
  machines and the devices are untouched; `streamlog --version` names v0.11.
- The messages about reserved names say which namespace is reserved, and the decisions on
  patterns, clause sets and included files are recorded in ROADMAP, *Decided*, items 23 to
  31, for the next round.

### Added (0.1.11)

- **The programs that release 0.2 names**, in a new top-level `examples/`: the sieve of
  Eratosthenes as a chain of filter tasks, Hamming's problem from three streams, quicksort
  (pure, and with a task per partition), the N queens with all solutions, the Towers of
  Hanoi, naive reverse, SEND+MORE=MONEY, the zebra puzzle, sudoku, a symbolic derivative
  with simplification, the convex hull of points with rational coordinates, a bank account
  as a server, a ring of tasks, and a tree of tasks that sums its leaves. Each states its
  trace in `% events:` lines and is held to it on both machines;
  `crates/streamlog/tests/examples.rs` also runs the sizes the reference machine is too
  slow for, on the parallel runtime: a tree of a million tasks, the queens of ten, a ring of
  ten thousand tasks, the primes to 2000, the first thousand Hamming numbers, and the
  classic sudoku with 51 empty cells. `examples/README.md` says what each shows.
- **`streamlog test <file or directory>…`**, which holds programs to the lines written in
  them: `% events:` (allowed traces), `% input:` (standard input), `% expect-error:` (the
  program must be rejected with that message) and, new, `% max-steps:` (the step limit of
  its reference runs). Each file with `% events:` runs on the reference machine round-robin
  and under `--runs` random schedules, and on the parallel runtime `--runs` times each with
  one worker, four, four with a quantum of one, and the default. `--device` evaluates the
  batches of the parallel runs on a device, and `--no-validate` leaves out the check of
  configuration typing after every transition of the reference runs, which takes most of
  their time on a search (about 90 % on SEND+MORE=MONEY). It replaces the shell script
  `sl-expect` of the skill streamlog-run-and-test, which needed a POSIX shell (on Windows,
  the one of Git).
- **`streamlog ref explore <file>`**: every interleaving of a small program on the
  reference machine, with the inputs of standard input offered to each run in order. It
  prints the traces of all runs that end, a shortest schedule for each deadlock as numbered
  moves (`task 0.s1 R-RECV-EMPTY`, with the rule names of the specification), and whether some
  run never ends, with a schedule into a cycle of states. Options `--max-states`, `--traces`
  and `--no-validate`; status 0, 1 (a deadlock, an `err` or a run that never ends) or 5.
  Underneath, `streamlog_psi::every_run`, beside the explorer the suites use.

### Changed (0.1.11)

- The running of a program by the command line moved into `crates/streamlog/src/runs.rs`,
  with its input and output passed in, so that `streamlog test` runs programs in its own
  process. The line protocol is unchanged; reading an input line is one function
  (`input_line`) that `run`, `ref run` and `ref explore` share.
- The skills test runs `streamlog test` on the programs of the skills instead of
  `sl-expect`, and needs no shell on any system. The rule names of the reference machine
  print as the specification writes them (`R-SEND`, `R-ALL-ANS`).

### Fixed (0.1.11)

- **A long pure search on the parallel runtime took time that grew with the square of its
  length, or worse, when workers were idle.** Or-parallel search hands the alternatives at
  the oldest choice point of a search to a waiting worker, with a copy of the store as it
  was there. Two things made that quadratic. With a choice point left at every step (a
  clause guarded by a comparison, such as `k > 0`, before the clause for `k == 0`), the
  choice points were handed over one after the other, each hand-over taking time in their
  number: one `once` of 100,000 steps did not end within a minute on four workers. With
  only the newest choice point open, its part copied the whole store, which holds every
  frame since the search began, at every pause of the search: 800,000 steps took 16 s on
  sixteen workers and 0.56 s on one. Now the choice points are a double-ended queue, and a
  part that copies more than 256 cells, trail entries and continuations is handed over
  only when the search has taken, since its last such part, at least as many steps as the
  part copies; a smaller part is free, as it costs about a few steps. A part needs a
  choice point, which takes a step, so the copies of a search stay within a constant
  times its steps. Both searches now take as long on sixteen workers as on
  one, and so does sudoku from `examples/` (30 empty cells: 79 s before, 1.2 s now, on the
  M4 Max, untimed). The wide search trees that or-parallel search is for still use the
  workers: the queens of ten take 1.4 s on one worker and 0.20 s on sixteen, before and
  after. A new test in `crates/streamlog-pim/tests/orpar.rs` fails on the old engine.
  Small parts are free so that short searches still use idle workers: with every part
  paid for, the model check no longer reached the hand-over to a waiting owner, and the
  differential test of generated queries found a split only now and then. Found by the
  classics; the speeds of or-parallel search in README, *Speed*, are still to
  be measured again in a timed run.

### Added (0.1.10)

- **Operator and list notation** in both syntaxes, as decided on 2026-12-10 (ROADMAP,
  *Decided*, item 22; Appendix C of the specification). Arithmetic `+ - *`, negation, `/` on
  `rat`, and `div` and `mod` on `int`; the comparisons `< =< > >= == \==`, with `≤ ≥ ≠`;
  lists `[]`, `[a, b]`, `[h | t]`. The condition of `if`, the query of `once` (in
  parentheses) and the query of an all form may be a sequence of calls, comparisons and
  equations. `div` and `mod` are not reserved.
- **The elaboration** (`streamlog_check::elaborate`), a step between lowering and
  running. It types the program as written, choosing `int::` or `rat::` by the types of the
  operands after literals are read at `int` where they can be, then places the calls: before
  the atom in a pure goal; in `once`s before an action without a query; in the query, as a
  call of a generated predicate (`main_if1`, `q_all2`, …), in a query position, except for a
  total expression with operands ground before the form, which moves before it. Generated
  predicates take their modes from groundness, all-output first under `tabled all` and
  `@gpu all`. The core checker then checks the expansion; it must accept it.
  `check_program` elaborates a copy of a program with notation, and `streamlog_pim::load`
  elaborates one before it compiles it; the reference machine asks for an elaborated
  program.
- **Diagnostics in the terms of the source**: mixing `int` and `rat` (naming
  `rat::of_int`), `/` on `int`, `div` on `rat`, an operand not ground where its calls stand
  (naming the expression), a comparison with an unbound operand, `==` on channels,
  chained comparisons, `x / 3/4`, an expression in a clause head, a set value, a table row,
  or the template or destination of an all form, a condition that binds a variable to no
  value (`if x = y` with both unbound), and a condition that mentions a type parameter only
  in an ascription. A generated predicate that is not GPU-eligible is reported with the
  query it stands for.
- **Printing**: `fmt` keeps the notation, prints lists in list notation and reads back to
  itself; `streamlog fmt --expand` (with `--formal`, `--ascii` or `--kl1`) prints the
  program that runs. Input lines accept list notation; outputs and traces keep the
  constructor form, so no trace changed.
- **Conformance**: `conformance/notation/`, the family O: O1–O24 in 40 files, with the
  expected expansions in 18 more. Each case is judged in its own syntax and in the other one,
  printed and read back; `streamlog conform` runs them on both machines (228 cases on PIM,
  222 on PSI). Breaking an expected expansion, an event or a reason makes its case fail.
- **Tests**: the loaders of the test suites elaborate, so the random edits of the fuzz test,
  which now produce notation (a `-` before a variable is a negation), run as expanded on
  both machines. The fuzz test's check of its corpus now requires every program not marked
  as a rejection to be accepted as written (183 of 253; before, three quarters of all
  programs, which the rejection cases of O would have broken). `fmt --expand` is tested in
  each syntax against the run of the source.

### Changed (0.1.10)

- **Lexer**: `<` and `>` are tokens of their own, read as a send or as a comparison by
  position; a `/` that is not inside a rational literal is the division, and `3/0`
  points to `3 / 0`.
- **Documents**: `docs/syntax.md` has the section *Operators and lists* and the grammars
  with expressions, comparisons, sequences and lists; `conformance/README.md` describes the
  family O; the skills teach the notation.

### Changed (0.1.9)

- **Specification v0.10.1, revised by its author** without a new number, in `spec/` as
  written. §1.9 names the third place where a name-free parameter is needed: a marked
  parameter of another declaration, so the mark propagates. It also says that `δ(τ̄)` is a
  type only as an instance, wherever it is written. §2.6 adds N38 and N39. Appendix C, on
  operator notation, is tightened: in a query position the calls of an expression stay in
  the query, and only a total expression with operands ground before the form may move in
  front of it (Appendix A, items 10 and 11). No verdict changed.
- **Conformance**: N38 (`data wrap(α) = w(bag(α))` for `data bag(⋄α)`) and N39 (a clause
  of `pred p : +α` that calls `same : +⋄α × +⋄α` on its argument), each with its control;
  `static/` has 53 files. The checker already rejected both, for the reasons §2.6 gives.
- **Checker messages**: where an unrestricted parameter `α` stands at a name-free
  position, in a data declaration or at a call, the message now says to mark it `⋄α`,
  since the mark propagates.
- **Skill streamlog-programming**: rule 13 and the rejections name the third place to
  mark a parameter.
- **ROADMAP**: the decisions on operator notation (*Decided*, item 22) and the translation
  they give, in the 0.2 item on the concrete syntax. Nothing of it is implemented yet.

### Changed (0.1.8)

- **Specification v0.10.1** in `spec/`, unchanged from its author's text: v0.10 with
  erratum E1 corrected. A well-typed state has closed types in the contexts and the binders
  of its tasks, not only in its world (§4.1); a variant taken in a state is at a closed
  instance (§1.7); R30 is the counterexample (§4.5). No program, verdict or trace changes.
  `spec/ERRATA.md` records E1 as corrected.
- **The reference machine** takes the variants of S-CALL, like those of R-PROC, at the
  closed instance of the call, found from the types of its arguments; a search keeps the
  types of the variables its branches bind for that (`streamlog_psi::instance`). Its
  validator rejects a state whose world, task contexts or the types written in the
  processes of its tasks are not closed (§4.1), and checks what §4.1 derives: the goals of
  a search have closed types. Two mutation tests: R30, and a search whose variant keeps its
  parameter; without the instance at S-CALL the second fails.
- **Proofs**: Theorem 1 is proved for the corrected definition (`theorem1_closed`,
  `theorem1_closed_star`, with `initial_wtc` for the initial state; `WTC` in
  `ConfigTyping.lean` is the well-typed state of v0.10.1), from `theorem1'` and Lemma 10(a).
  R30 is a checked example: the state is well-typed by the definition of v0.10 and not by
  that of v0.10.1, and no closed world types its successor. That the goals of a search
  have closed types, which §4.1 derives, is proved too (`WTC.search_closed`). `lake build`
  passes (60 jobs), no `sorry` or axiom of its own; the audit of 3351 constants (1449
  theorems) finds only the three standard axioms.
- `streamlog --version` names specification v0.10.1.

### Added (0.1.7)

- **Specification v0.10** in `spec/`, unchanged from its author's text. It adds type
  parameters with a prelude, determined instances with type ascription, and the type `rat`
  with nine built-ins, and Lemma 10; no rule of the operational semantics changed.
- **Type parameters** (§1.9). `data tree(α) = …` lists its parameters; a `pred` or `proc`
  has those of its signature, in scope in its clauses. Two kinds: `α`, and the name-free
  `⋄α`, whose instances are name-free; a set element type, an argument of `member`, the
  `ord::` tests and the `set::` built-ins need it. In the concrete syntax a parameter is a
  Greek letter (`α`, `⋄α`) or an ASCII spelling (`'a`, `''a`). Declarations are checked
  once, with each parameter as a type of its own (`x = 1` is rejected for `x : α`), and used
  at every instance. Recursive groups are the strongly connected components of the
  dependency graphs of data types and of predicates and procedures; a use inside its own
  group must be at the user's own parameters, permuted or not (no polymorphic recursion).
  Tables, `Ext` channels, the initial process and GPU-eligible predicates have closed types.
- **The prelude**: `list(α)` with `nil` and `cons`, `option(α)` with `none` and `some`, and
  `pair(α, β)`, in every program. Their names are reserved: a program that declares them
  is rejected with the reason.
- **Determined instances** (§2.7). Each clause and the initial process is a unit, checked
  by unification with unknowns for the instances the rules leave open
  (`streamlog_core::Infer`). Integer literals still open at the end are read at `int`;
  then a term with several types (`nil`, `{}`, `none`) or a call whose instance is still
  open is an *open instance*, and the program is rejected, naming the term. A type
  ascription `(t : τ)` determines it. Ascriptions belong to the program as written:
  printers show them, and what runs is the program without them (`Program::as_written`).
- **Rationals** (§1.2, §1.8): the base type `rat`, exact, with the integers among its
  values; rational literals `n/d` as one token (a zero denominator is a parse error); the
  built-ins `rat::add`, `sub`, `mul`, `div`, `make`, `num`, `den`, `of_int`, `floor`; and
  `set::to_list`, which lists a set in canonical order, so that folds go over lists. A
  rational is written in lowest terms with the sign in front, an integral one as an
  integer. An `Ext` channel of type `rat` reads `4/2` or `2`; one of type `int` reads `2`
  only. The canonical order compares `int` and `rat` values numerically.
- **The KL1-flavoured syntax** infers the type of an implicit variable by unification over
  the whole clause, with fresh instances at every call, constructor and built-in; an
  integer literal nothing else fixes is `int`.
- **The reference machine** gives the binders of a procedure body closed types at R-PROC,
  from the types of the values of the call, so that the validator types closed
  configurations (Lemma 10(b)). `ext(p)` computes the active domain per variable type: a
  constant belongs to every type it has (§3.6).
- **Conformance**: N19–N37 (27 new files in `static/`, 49 in all), B18–B27, and the
  changes of §5.3 to the fixtures (`absent` for the control constant `none`, the prelude
  `pair` in place of a declared one). All of them pass: 184 cases on the parallel runtime,
  178 on the reference machine, and 184 with bulk queries on each of `cpu`, `rows`, `host`,
  `cores`, `metal`, `opencl` and `xpu` here; `device check` passes on every device here
  (300 rounds, `xpu` 900). No verdict of §2.6 or §5.3 disagrees with the machines.
- **Generated programs** call a predicate with a type parameter at two instances, list
  sets with `set::to_list`, and compute with rationals.
- **Proofs**: the Lean development follows v0.10. A call carries its instance, an integer
  literal also has the type `rat`, name-free types are defined for types with parameters,
  and (set) asks for a name-free element type. **Lemma 10(a)** is proved (instantiation
  keeps terms, queries, goals, processes and clauses typed, under well-formed data
  declarations), and **10(b)** (every state reachable from a closed well-typed state is
  typed under a closed world, `lemma10b`); **10(d)** for the pure search and the reference
  traversal (the answers are the same at every instance). R26, R27 and R29 are checked
  examples. All earlier results still hold. Not formulated: Lemma 10(c) and R28 (the
  development has no dependency graph of declarations), and 10(d) for the rules of
  §3.3–§3.6. `lake build` passes (60 jobs) with no warning, and no `sorry` or axiom of its
  own; an audit of 3294 constants (1420 theorems) finds only `propext`, `Classical.choice`
  and `Quot.sound` (`proofs/README.md`).
- **Erratum E1** (`spec/ERRATA.md`, the first): with the definition of `Δ ⊢ S` in §4.1 of
  v0.10, which asks for closed types in `Δ` only, Theorem 1 fails for a well-typed state that
  no program reaches (a task that writes `(νc:⋄α,1)`). The paragraph *Type parameters* of §4
  already reads the states as closed; §4.1 would say so too. Found by the proofs; reported
  to the author.
- **Application skills**: type parameters, the prelude, ascriptions and rationals in
  streamlog-programming (rules, grammar, built-ins, rejections, and an idiom with a generic
  predicate, a fold over a set and rationals whose trace the tests check);
  streamlog-bulk-queries says that GPU-eligible predicates have closed signatures.

### Changed (0.1.7)

- `rat` is a reserved word, like `int` and `string`; `list`, `option`, `pair`, `nil`,
  `cons`, `none` and `some` can no longer be declared. Programs that declared their own
  `list` or `pair` use the prelude.
- `Ty::Data` carries type arguments, and `Ty` has `Rat`, `Param` and `Meta`; `Term` has
  `Rat` and `Asc`; `DataDecl` has `params`. A host that builds types or terms itself
  changes accordingly.
- `streamlog --version` names specification v0.10.

### Not verified yet (0.1.7)

- Nothing beyond what `0.1.6` left unverified (below); the Linux and Windows machines run
  the new code first on Friday 2026-12-11 morning.

### Added (0.1.6)

- **Specification v0.9** in `spec/`, unchanged from its author's text. It adds built-in
  predicates as one schema (§1.8), with one search rule, S-BUILTIN, in place of S-MEMBER
  (§3.4). No erratum was found.
- **The built-ins of §1.8**, all 24, on both machines: `member`; `int::add`, `int::sub`,
  `int::mul`, and floored `int::div` and `int::mod`; the tests `ord::lt`, `ord::le`,
  `ord::eq`, `ord::ne` in the canonical order; `string::length`, `concat`, `slice`, `code`,
  `of_code`, `of_int`, `to_int`; `set::insert`, `union`, `inter`, `diff`, `card`, `min`,
  `max` (`crates/streamlog-core/src/builtin.rs`, one table that both machines read). The
  reference machine applies S-BUILTIN as written. The parallel runtime opens a choice
  point only for `member`, the one built-in with several answers, and evaluates every
  other one at once (§5, *Pure engine*). A call without an answer fails its branch.
- **Integers without a size limit**: `streamlog_core::Integer`, a machine word while the
  value fits and as many 64-bit words as it needs beyond, with exact arithmetic and floored
  division. Integer literals of any size are read. A result too large for the memory limit
  ends the run with a resource stop (status 5), as before for every other allocation.
- **Concrete syntax**: qualified names `ns::name` in both syntaxes, with the class reserved
  (a name of that form that is not built in cannot be declared, bound or called); set values
  written in a program, normalized (`{2, 1, 2}` is `{1, 2}`), with values as elements only
  (`docs/syntax.md`, *Built-ins*). The KL1-flavoured syntax infers the type of an implicit
  variable from the signature of a built-in, as from a declared predicate.
- **Type checking**: (query) admits an instance of a built-in's schema at name-free types.
  A call that no instance types, an unknown qualified name, a built-in declared or given
  clauses, a built-in with an output in a GPU-eligible predicate, and a built-in used as an
  action are rejected with the reason.
- **Tests in GPU-eligible predicates** (§3.6). A device primitive `filter` flags the rows
  that pass a list of order tests on codes, which are numbered in the canonical order
  (`docs/device-abi.md`). Its kernel `sl_filter` is the fourteenth of the C source, it is
  on `cpu`, `host` and `cores`, and two injected faults that only it catches bring the
  device faults to 18. `ext(p)` on a device applies each test as soon as the atoms that
  bind its variables are joined, and the CPU evaluation of `tabled all` applies it in the
  search.
- **Conformance**: N13–N18 (22 files in `static/`), B10–B17, G20 and G21, and the fixture
  additions of §5.1 and §5.3. All of them pass: 147 cases on the parallel runtime, 141 on
  the reference machine, and 147 with bulk queries on each of `cpu`, `host`, `cores`,
  `metal`, `opencl` and `xpu` here. `device check` passes on `metal`, `opencl`, `cores`,
  `host` and `xpu` (300 rounds each).
- **Generated programs** use the built-ins. Of the first 300 concurrent programs the generator
  makes, 150 call integer
  arithmetic, division by zero included, 168 choose a branch by a test, and 21 use the set
  built-ins; 117 of 300 eligible programs have tests in their clauses, 152 tests in all.
  They pass the theorems as properties on the reference machine, the differential tests of
  the parallel runtime against it, and the generated-program tests of every device here.
- **Proofs**: the Lean development follows v0.9. Built-in symbols are apart from declared
  ones by construction; schemas, name-free types and instances are defined; S-BUILTIN
  replaces the case for `member`; the conditions (B1)–(B4) are a hypothesis of every result
  that assumes a well-formed program; `member` is proved to be an instance of the schema
  and to satisfy them, and so is a fixture table with `set::card`, `ord::lt` and
  `int::div`. No proof has a case for a particular built-in. R20 is restated with
  S-BUILTIN, and R23 and R24 are checked examples. R25 is checked of the search (the branch
  fails, without an answer and without an error); its statement about the least model is
  not, because the development does not define the least model. `lake build` passes with
  no warning, and no `sorry` or axiom of its own; an audit of 2848 constants finds only
  `propext`, `Classical.choice` and `Quot.sound` (`proofs/README.md`).

### Changed (0.1.6)

- `Term::Int` holds an `Integer`, where it held an `i64`; `Term::int(n)` makes one from a
  machine integer. A host that builds terms itself changes accordingly.
- `streamlog --version` names specification v0.9.
- The limit of 64 bits on integer literals is gone.

### Not verified yet (0.1.6)

- The kernel `sl_filter` has run on the Apple GPU through Metal and OpenCL only. On the
  NVIDIA GPU of the Linux machine, through CUDA and OpenCL, it has not run yet, so `cuda` is
  unverified for predicates with tests until it has. The Linux and Windows machines were not
  available; continuous integration runs the CPU devices and the proofs on both.
- What arithmetic on large integers costs is not measured yet. Multiplication and division
  take time in the square of the length of their operands.

### Changed (0.1.5)

- Continuous integration is required: the branch protection of `main` lists its five jobs
  (Rust on Linux, macOS and Windows, the Lean proofs, the loom model check) as required
  checks, so a push to `main` lands only when all of them have passed on its commit. Pushes
  to the branch `next` run them too; a change goes there first, and `main` moves to the
  same commit once they are green (README, *Building and testing*).
- The example of `streamlog --version` in `docs/syntax.md` lists `cuda` among the devices
  built in, as every build has since `0.1.1`.

### Fixed (0.1.5)

- The first run of continuous integration on `next` failed on Windows, again by a test of
  the kind `0.1.4` fixed: the differential test of generated queries compared all 5,394
  runs with the reference without a difference, but required that some `all` search of
  its one pass be split, and on the four processors of the runner none of 1,100 was.
  If none of a kind is split, the or-parallel runs are now repeated, each result checked
  again, for up to 20 more rounds until one is. (On the M4 Max the first pass splits 100
  to 200 of them; with its counts set to zero, 284 repeated runs were enough.)

### Fixed (0.1.4)

The first run of continuous integration, on `0.1.3`, failed on Linux and on Windows; the
tests were at fault, not the programs.

- Two tests of the parallel `all`, `once` and `if` required that the first run of every
  configuration hand a part of the search to another worker. On a runner with four
  processors, among the other tests, a search sometimes ends before a worker is free. Now
  some run of up to 20 per configuration must hand a part over, and every run is checked.
  On a machine of 128 threads limited to four by `taskset`, the tests passed five times in
  five.
- On Windows the skills test found no frontmatter in `SKILL.md`, because Git there checks
  files out with CR LF line ends; it accepts them now. `.gitattributes` keeps the script
  `sl-expect` at LF in every checkout, since a POSIX shell refuses CR LF. A checkout with
  CR LF line ends (`core.autocrlf=true`) passes every test and the conformance cases on
  `cpu`, `rows`, `host` and `cores` (on Linux, on four processors).

### Added (0.1.3)

- Continuous integration (`.github/workflows/ci.yml`): every push to `main` and every pull
  request runs the format check, the lints, every test, the conformance cases on both
  machines and on `cpu`, `rows`, `host` and `cores`, and the device checks of `host` and
  `cores`, on GitHub's runners for Linux, macOS and Windows; on Linux also the Lean proofs
  with the scan for `sorry`, and the loom model check. The runners have no GPU. It is not
  yet required before a push lands. The two tests that require a Metal device on Apple
  silicon accept its absence on GitHub's runners, whose Macs are virtual machines.
- A pool of threads for `cores` (`streamlog-devices`, `pool.rs`): started once, at its
  first use, with a thread for every core but one; the caller of a step takes parts too, so
  steps inside steps and steps from several threads at once always finish, and a panic of
  a part is passed on after every part has returned. `cores` hands the parts of each step
  to its `Workers` (`streamlog-delta`): scoped threads per step by default, the pool in the
  device that `streamlog-devices` opens by name. The pool lends the data of a step to
  threads that outlive it, so it needs `unsafe`, and lives in the crate that already had
  it. Tested on its own, and with the conformance tests of `cores` with every step cut into
  parts of one element.

### Changed (0.1.3): shorter checks, and `cores` on many cores

No result changes. The test step of the verification took 120 s on the Linux machine with
0.1.2 and 64 s now; the slowest tests are named below with their times there.

- The reference machine looked, after every step, at how deeply every goal of every branch
  of a search nested, which made a search quadratic in its size; it now measures only what
  the step changed (the branches it made, and the process unless the step was a search
  step), and stops at the same step as before. A search step substituted into the whole
  goal of a branch by building it anew; the substitution is now made in place, so nothing
  is allocated where nothing changes, and `▹` reuses the goals it is given. With both, the
  differential test of generated queries against the reference went from 41.4 s to 15.1 s
  and the test of Theorem 4 from 20.9 s to 7.2 s.
- The validator: a search stack and its traversal witness draw the same fresh variables,
  so their branches are mostly equal, and equal branches are now accepted as variants
  before a renaming is searched for; the free variables and names of a process are
  collected by walking it instead of building a copy; looking at a term without subterms
  allocates nothing. The deep tests went from 11.8 s to 6.9 s.
- `ext(p)` on a device found the rules of each component, the relations it reads, and the
  tables it may use by looking through all of them, for every component: a chain of `n`
  predicates cost `n²`. They are now found once, and a component is given only the tables
  it reads. The tests of `ext(p)` (`streamlog-delta`, `--test datalog`), nearly all of
  their time in a long chain, went from 10.0 s to 0.4 s.
- `ext(p)` on a device turns a large result back into terms in parts, on as many threads as
  the machine has (`datalog::decode`); on one thread this took 0.67 s of 2.3 s at 5.1 M
  rows on `cores` on the Linux machine, and the same on every device. Errors are reported
  as before. On Linux it costs `cpu` about 0.1 s at 0.8 M rows (below).
- `cores` hands its steps to the pool (above). On the Linux machine one benchmark run
  started 82,668 threads before and 290 now.

### Measured on Linux (0.1.3; 2026-12-10)

On x1, otherwise idle, `streamlog bench`, release builds, each the median of five runs
(three at 20.4 M rows), 0.1.2 and 0.1.3 in turn (01:34 to 01:59). README, *Speed*, has the
table.

- Bottom-up, 5.1 M rows, two rounds, before and after: `cpu` 5.556 s and 5.755 s, 5.161 s
  and 5.371 s; `cores` 2.141 s and 2.273 s, 1.257 s and 1.380 s; `opencl` 1.488 s and
  1.497 s, 1.044 s and 1.055 s; `cuda` 1.248 s and 1.256 s, 0.758 s and 0.771 s; `xpu`
  2.158 s and 2.289 s, 1.266 s and 1.398 s. At 826,330 rows `cores` 0.359 s and 0.206 s,
  `cuda` 0.195 s and 0.135 s; at 20.4 M rows `cores` 8.926 s and 5.739 s, `cuda` 5.973 s
  and 4.078 s.
- `cores` of 0.1.3 at 5.1 M rows, its threads limited by `taskset`, two rounds: 16
  threads 1.248 s and 1.224 s, 32 threads 1.230 s and 1.212 s, 64 threads 1.193 s and
  1.206 s, 128 threads 1.347 s and 1.359 s. It no longer starts threads, but gains nothing
  past 16 (ROADMAP, 0.3).
- `cpu` at 826,330 rows, nine runs of each with `cpu` alone: 0.76 to 0.91 s before
  (median 0.81 s), 0.83 to 0.93 s after (median 0.92 s); 0.77 to 0.80 s in three runs of
  a build of 0.1.3 that decodes on one thread. The decoding in parts costs `cpu` about
  0.1 s there and saves CUDA 0.06 s; the cause is not known yet (ROADMAP, 0.3).
- Batches (64 of 256 requests, four at a time) on 5.1 M rows, after: `cpu` 0.605 s and
  0.675 s, `cores` 0.691 s and 0.727 s (0.536 s and 0.599 s on 16 threads), `cuda` 0.766 s
  and 0.767 s.

### Measured on the M4 Max (0.1.3; 2026-12-10)

A timed run of 0.1.3 at 01:48, on a machine that the other sessions had made silent; the
system's own load remained (total CPU 6.5 to 7 % before the start, samples up to 18 %).
Against the timed run of 0.1.2 at 00:24:

- Bottom-up: `cores` 0.344 s at 5.1 M rows (0.570 s), 0.069 s at 826,330 rows (0.118 s);
  `cpu` 3.632 s (3.843 s) and 0.552 s (0.584 s); `metal` 2.388 s (2.555 s); `opencl`
  3.977 s (4.122 s). Three independent closures on `xpu` 0.101 s (0.228 s).
- Top-down and one `all`, which 0.1.3 did not change: one worker 9.09 M LIPS (9.06 M),
  sixteen 92.39 M (94.16 M); one `all` on sixteen 0.197 s (0.183 s). 0.1.3 changed no code
  there; this run had the higher load above.

### Verified (0.1.3)

On the final sources: the whole verification on the M4 Max (165 tests, 124 conformance
cases on PIM and on every device, Metal and OpenCL included, every device check, the
generated programs, the Lean proofs with nothing outside `Open.lean`, loom) and the heavy
property runs there (`STREAMLOG_PROPERTY_RUNS=2000`, `STREAMLOG_PIM_REPEATS=50`,
`STREAMLOG_DEVICE_RUNS=300`: 165 passed in 429 s); on Linux the whole verification with
OpenCL, CUDA and `xpu` on the RTX 4090, without Lean. Windows was not run on a machine of
ours; CI runs the tests there from this push on.

### Changed (0.1.2): faster, most of all on Linux

No result changes; the whole verification passes on the final sources (below).

- The parallel runtime allocates almost nothing per inference. Unification and the occurs
  check (`Store::unify`, `Store::scan`) allocated their work stack at every call, grew it
  and freed it; the stacks now stay in the store, empty between calls. A variable bound to
  part of a ground term written in the program, such as the tail of a list, was bound to
  a copy of that part, freed again on backtracking; ground constructor terms of the code
  are now compiled node by node (`CTerm::Closed`), so the variable is bound to the node,
  and the occurs check still does not look inside. Found with `perf` on Linux, where
  glibc's allocator took half of a worker's time: one worker there went from 2.11 M to
  4.47 M LIPS.
- Terms compare in the canonical order without allocating unless the comparison reaches
  a subterm of a subterm (`streamlog-core`). Building the dictionary of a bulk query and
  checking the order of its result compare millions of times, and each comparison
  allocated a stack.
- `cores`: in the merge rounds of its sort, every thread writes its own piece of the
  result, finding where the piece starts in both runs by binary search. The last rounds,
  which merge the longest runs, no longer run on one or two threads. The result is the
  same, element for element.

### Measured on Linux (0.1.2; 2026-12-09 and 2026-12-10)

On x1 (an AMD Threadripper PRO 9985WX, 64 cores and 128 threads; an NVIDIA GeForce RTX
4090; Ubuntu 26.04), otherwise idle, `streamlog bench`, release builds, each the median of
five runs, 0.1.1 and 0.1.2 in turn, twice (23:46 to 00:15). The tables are in README,
*Speed*.

- Top-down: one worker 2.11 M LIPS before, 4.47 M after; 16 workers 39.03 M and 37.91 M
  before, 78.59 M and 79.13 M after; 128 workers 156.79 M and 156.88 M before, 348.18 M
  and 346.46 M after.
- One `all`: one worker 5.836 s and 6.151 s before, 2.722 s and 3.084 s after; 16
  workers 0.635 s and 0.644 s before, 0.259 s and 0.275 s after; 128 workers 0.234 s and
  0.236 s before, 0.191 s and 0.193 s after. It no longer gains past 32 workers (0.187 s).
- Bottom-up, 5.1 M rows, before and after: `cpu` 5.659 s and 5.835 s, 5.545 s and
  5.463 s; `cores` 2.305 s and 2.389 s, 2.083 s and 2.232 s; `opencl` 1.682 s and 1.713 s,
  1.488 s and 1.496 s; `cuda` 1.437 s and 1.471 s, 1.248 s and 1.254 s. At 826,330 rows
  `cuda` took 0.232 s before and 0.195 s after; at 20.4 M rows 6.815 s and 6.052 s.
  `cuda` is the fastest device here at every size.
- What was found and is not fixed yet (ROADMAP, 0.3): `cores` is little faster on 128
  threads than on 16, because every parallel step starts its threads anew (82,668 thread
  starts in one benchmark run, as much kernel time as user time) and the rows of the result
  are turned into terms on one thread (0.67 s of 2.3 s at 5.1 M rows). `xpu` times its
  members on one small batch, puts CUDA at 0.13 of the speed of `cores`, and so loses to
  CUDA alone (0.365 s against 0.195 s at 826,330 rows).
- What remains between one worker here and one core of the M4 Max with 0.1.2 (below),
  about 2, is the processor's: about 3,300 instructions per inference at 3.3 per cycle,
  with 0.4 % of loads missing the first-level cache.

### Measured on the M4 Max (0.1.2; 2026-12-10)

A timed run of 0.1.2 at 00:24, on a machine that the other sessions had made silent
(total CPU 4.7 to 5.9 % before the start), against the timed runs of 2026-12-08; README,
*Speed*, has the tables.

- Top-down: one worker 9.06 M LIPS (7.95 M on 2026-12-08), sixteen 94.16 M (83.34 M).
- One `all`: one worker 1.690 s (1.921 s), sixteen 0.183 s (0.221 s); one `once` on
  sixteen 0.207 s (0.225 s).
- Bottom-up, 5.1 M rows: `cpu` 3.843 s (3.706 s), `cores` 0.570 s (0.682 s), `metal`
  2.555 s (2.562 s), `opencl` 4.122 s (4.148 s); 826,330 rows: `cores` 0.118 s
  (0.133 s). `xpu` took what `cores` took, as before.

### Verified (0.1.2)

On the final sources: the whole verification on the M4 Max (161 tests, 124 conformance
cases on PIM and on every device, Metal and OpenCL included, every device check, the
generated programs, the Lean proofs with nothing outside `Open.lean`, loom) and on Linux
(the same with OpenCL and CUDA on the RTX 4090, without Lean), and on Linux the heavy
property runs (`STREAMLOG_PROPERTY_RUNS=2000`, `STREAMLOG_PIM_REPEATS=50`,
`STREAMLOG_DEVICE_RUNS=300`). Windows was not run for this push: the change is plain Rust
with nothing particular to a system.

### Changed (0.1.1)

- The device `cuda` opens in every Unix build: the feature `cuda` and the opt-in are gone.
  It passed every conformance test on an NVIDIA GPU (below), and wherever it opens it is a
  member of `xpu`.
- The CUDA device also loads NVRTC by the name of its version 13 (`libnvrtc.so.13`), for
  systems that have no unversioned `libnvrtc.so`.
- README and ROADMAP: the repository is public, and the plugin is added from GitHub
  (`claude plugin marketplace add bojingler/StreamLog`). The platforms verified are macOS,
  Linux and Windows. ROADMAP: continuous integration on GitHub's runners for Linux, macOS
  and Windows comes with 0.2; the GPU devices on Windows are planned with 0.3.

### Fixed (0.1.1)

- Windows: `cargo clippy` refused `streamlog-devices` (`built_in`, whose arms are `cfg!`
  values, all of them false there).
- Windows: the skills test wrote its programs to file names containing `\`, and needed `sh`
  on the path. It now uses the `sh` of Git for Windows when there is no other, and without
  any it still checks every program and says that the traces went unchecked. The skill
  streamlog-run-and-test says how to run `sl-expect` on Windows.

### Results on Linux and Windows (0.1.1, 2026-12-09)

- **Linux** (Ubuntu 26.04 on x86-64; an AMD Threadripper PRO 9985WX, 128 threads; an NVIDIA
  GeForce RTX 4090, driver 620.73.04), on the tag `v0.1.0`: the whole verification passes,
  the first run on Linux: formatting, lints, 161 tests, 124 conformance cases on PIM and on
  every device, the reference machine, every device check, the generated programs, the
  loom model check, and the Lean proofs (50 jobs, nothing outside `Open.lean`). The heavy
  property runs (`STREAMLOG_PROPERTY_RUNS=2000`, `STREAMLOG_PIM_REPEATS=50`,
  `STREAMLOG_DEVICE_RUNS=300`, CUDA included) pass: 161 tests.
- **CUDA ran for the first time** and passed items 1 to 5 of the conformance of
  `docs/device-abi.md` unchanged: `device check cuda` (300 rounds), `conform --device cuda`
  (124 cases), 2,766 generated programs against the reference and 300 in batches. **OpenCL**
  passed the same on the NVIDIA GPU. With this push `xpu` there has the members `cores`,
  `opencl` and `cuda`, and passes its check of 900 rounds and the conformance cases.
- **Windows 11** (x86-64, the same processor; Rust sees one processor group, 64 threads), on
  `v0.1.0`: all but the skills test and clippy (fixed above) passed: 159 tests, 124
  conformance cases on PIM and on each CPU device, the reference machine, the device checks,
  the generated programs, the loom model check, and the Lean proofs. The GPU devices are not
  built on Windows yet.
- **0.1.1 itself** passed the whole verification on all three systems before it was pushed:
  161 tests and 124 conformance cases on PIM and on every device each system has (Metal and
  OpenCL on macOS, OpenCL and CUDA on Linux, the CPU devices on Windows, where the skills
  test ran `sl-expect` with the `sh` of Git for Windows), and the Lean proofs on each.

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

### Added

- The Lean proof of (A3) (`proofs/StreamLog/Unify.lean`): most general unifiers exist
  (`exists_mgu`, by the Martelli–Montanari steps written as an induction on the variables
  and the size of the problem) and preserve types (`mguTyped`): the mgu it builds keeps an
  invariant that each equation has some common type, which needs no uniqueness of the type
  of `{}`, and every other mgu inherits it, without uniqueness of mgus up to renaming.
  Theorem 1, Lemma 4(iii), Lemma 5 and the progress of a search hold without hypotheses
  about unifiers (`theorem1'` and the other primed corollaries).
- `streamlog --version` (also `-V` and `version`): the version, its stage (alpha while the
  major version is 0), the commit the binary was built from, the specification it
  implements (v0.8) and the devices built in.
- A nesting limit for programs: a term, a type or one sequence of actions may nest at most
  10,000 levels (`streamlog_syntax::MAX_NESTING`), and a KL1 clause may have at most that
  many implicit variables. A deeper program is refused with a diagnostic (status 65), where
  the parser used to overflow its stack. Input lines of the line protocol go through the
  same parser and have the same bound.
- `streamlog_core::deep`: runs a closure on a thread with a stack of 256 MiB of address
  space. Loading, checking, compiling and printing a program run on it, so the deepest
  program the parsers accept goes through every pass on any thread.
- A memory limit: every command takes `--max-memory <MiB>` (default 8192) or
  `--max-memory none`. A run that passes seven eighths of it stops at its next safe point
  with status 5 and a report; an allocation that would pass the limit itself ends the
  process with status 5 and a message. Counted by the new crate `streamlog-memory`, an
  allocator that counts the bytes in use per thread, adds them to a total every 64 KiB, and
  passes every call on to the system allocator; an embedding host may install it too. It
  is the second crate with `unsafe` code, because the allocator interface of Rust is an
  unsafe trait. Before, a program that spawned or built without end grew until the system
  ran out of memory.
- A resource stop on the reference machine: `ref run` stops with status 5 when the process
  of a task, or a goal of its search, nests more than 50,000 levels
  (`streamlog_psi::MAX_TASK_NESTING`), where it used to overflow its stack.
- `crates/streamlog-pim/tests/fuzz.rs`: random edits of the programs of the conformance
  suite (assembled with their fixtures, once per query operator) and of the skills, in
  both syntaxes, four per property run: token edits, and edits of whole actions, clauses
  and literals, which keep about a fifth of the programs well typed. Each edit must be
  refused with a diagnostic or accepted, and an accepted program runs on the reference
  machine with the validator on and on the parallel runtime, whose run must be an
  execution of the reference machine. With `STREAMLOG_PROPERTY_RUNS=2000`: 8,000 edits,
  1,553 accepted, 1,497 of their runs shown to be executions of the model and 56 without
  conclusion, no failure (2026-12-09, 62 s, under a memory limit of 1 GiB in use).
- `crates/streamlog-pim/tests/deep.rs`: a list of a million elements built, sent, compared,
  typed and printed on both machines, values that deep offered by the host, programs as
  deep as the parsers allow, and a task and a search goal of the reference machine a tenth
  as deep as its limit, validated after every transition on a tenth of its stack.
- A test that the owner of an `if` searched in parts runs the first part in depth-first
  order while tasks fill every worker (`orpar.rs`), which no test caught before: with the
  owner running only the part it kept, the query was never decided.
- `SECURITY.md` (how to report a security problem, what counts as one, the trust model)
  and `THIRD-PARTY-NOTICES.txt` (the software of others the repository uses, and what of it
  is in a build: nothing outside the Rust standard library).

- Or-parallel `all` on the parallel runtime (`streamlog-pim`, module `orpar`), Stage 4.
  When a task's search for `all` ends a turn while workers wait with nothing to do, it
  hands them its oldest untried alternatives: each part gets a copy of the bindings as
  they were at that choice point and a trail of its own, so the parts share nothing. The
  idle workers search the parts (a part that ends a turn goes back on a list, and may be
  split again), and the answers of all parts join the task's own. A worker takes a part
  only when no task is waiting for it, so the tasks keep the run queue's fairness; the task
  that issued the query stays an ordinary task, and once its own part is done it searches
  the parts no worker has taken, in its own turns. With one worker nothing changes. The
  specification allows this (§4.3, the per-query obligation after Theorem 4): the whole
  tree is searched, so the set is the reference's when the tree is finite, and the query
  never ends when it is infinite, which is when the reference traversal is infinite.
  If the search faults while parts are out (an answer that leaves a variable in the
  template, which a well-moded program cannot produce), the parts end at their next turn
  instead of searching on; no test reaches that path. `Machine::splits` counts the parts
  handed over. Tested: a query of 4096 answers gives the
  same set with 1 to 16 workers and turns of 1 to 4096 steps; a query with an infinite
  tree stays open with 16 workers while parts are taken; the generated queries of the
  differential test are also run with four workers and turns of one step, and give the
  reference's events every time (2000 programs: 14,707 runs with `all`, 540 parts taken
  over); and a loom model of two workers and one query finds no lost answer and no lost
  wake-up in any interleaving within its bound of three preemptions (17,128 executions,
  12,940 of them with a part handed over, some with the owner waiting for a part under
  the other worker). Six
  faults were injected: bindings not undone in a copied part, a part not counted, answers
  dropped, and a part never counted as done were caught by the tests; the owner waiting
  without checking for a change since it looked was caught by the model check as a
  deadlock. Counting a part's turn as a change before the part is back on the list was
  not caught: it makes the owner wait only until the other worker takes the part again,
  and becomes a real wait without end only if a task that never ends occupies that worker,
  which no test sets up. The order is fixed in the code with a comment that says why.
- Or-parallel `once` and `if` on the parallel runtime (`orpar`), Stage 4. A search for
  the first answer hands its oldest untried alternatives to idle workers as `all` does,
  and the parts are kept in depth-first order: a part split off a search comes right after
  what that search keeps and before the parts it handed over earlier, so the task's own
  part is always first (each part has a key: the key of the search it came from and a
  count, compared lexicographically). A part that finds an answer stops there with its
  bindings, and every part after it is cancelled and ends at its next turn. The first part
  that is not exhausted decides: an answer of the task's own search is taken as before;
  an answer a part holds counts once every part to its left is exhausted, and then the
  task takes the bindings of its variables from that part's store; when every part is
  exhausted, `once` fails and `if` takes `else`. While the first part neither ends nor
  answers, the query stays undecided, whatever the parts to its right have found, so a
  query whose depth-first search diverges before an answer still diverges. The
  specification allows this (§4.3, the per-query obligation after Theorem 4). A worker
  takes a part only when no task waits for it, so the work done right of the answer costs
  no task a turn. Tested: six queries (the answer at the first leaf, at the last leaf,
  after a left branch that fails after the whole tree, in many parts but not the task's
  own, at the last leaf of the left branch while the right branch answers at its first,
  and an `if` without an answer) give the answer of one worker with 2 to 16 workers
  and turns of 1 to 4096 steps; a query whose first branch is infinite and whose second
  answers at once stays open on sixteen workers, as `once` and as `if`; the generated
  queries of the differential test are also run as `once` and `if`, against the
  reference and with four workers and turns of one step (2000 programs: 20,234 runs with
  `once` or `if`, 212 parts taken over); and a loom model of `once` over three
  alternatives, the first of which fails, gives the second in every interleaving
  (44,710 executions, 41,948 of them with parts handed over). Of six faults injected, four
  were caught: an answer taken while a part to its left is open, the parts to the left
  cancelled instead of those to the right, a new part put after the parts handed over
  before it, and the bindings of a part's answer not taken. Not caught: a part split off
  a part that was cancelled meanwhile is kept (it lies after the answer, so it costs only
  work), and the owner running the part it holds rather than the first one on the list
  (it costs time while workers are free, and would keep the query undecided only if tasks
  occupied every worker while the owner held a part that never ends, which no test sets
  up). After the clause guards (*Changed*), which change these trees (a leaf no longer
  leaves a choice point behind), the first and the third fault passed five runs of the
  five other queries; the query with the late left answer was added for them and catches
  both in the first run.
- The device `xpu`, begun (Stage 4): every conforming device of the machine at once.
  It holds an engine on each member, `cores` and the GPUs that open (`metal`, `opencl`;
  `cuda` is left out while it is unverified), and evaluates every batch, whole, on the
  member where it would be finished first: each member's speed relative to `cores` is
  measured once per process on a small closure (`xpu_calibration`, about 1 s here), and
  the requests already in flight on each member are counted
  (`streamlog_delta::engine::earliest`). A first placement, to the first free member, lost
  to `cores` alone in an informal run, as the GPUs here are many times slower than `cores`;
  with placement by speed `xpu` ran as fast as `cores`, giving the GPUs nothing. The batch record
  names the member, never `xpu`: `Engine` has a new provided method `evaluate_on`, which
  returns the device with the answers, and the batcher records that device, also when it
  falls back to `cpu`. `streamlog device check xpu` checks each member; `conform --device
  xpu` accepts any member in the record. Conforming on the development machine: `device
  check` (900 rounds, 300 per member), `conform --device xpu` (124 cases, 0 failed), and
  the generated programs (378 single queries; 573 shared batches of up to 33 requests),
  plus a test that sends the batches to the members in turn (181 batches on `cores`, 165
  on `metal`, 154 on `opencl`, every task with the events of its own query) and one with a
  member that fails on every batch (each of its 250 batches evaluated again on `cpu`, with
  a diagnostic, and the same events). At load, `xpu` spreads the components of `ext(p)`
  that can run at the same time over its members by the same rule, each component one unit
  of work (`datalog::evaluate_spread`, with `Site::speed`; `evaluate` is now the case of one device). Each member
  keeps the tables its components read; a relation computed on another member is
  downloaded once and uploaded where it is read. Tested against `cpu` on 600 generated
  rule sets spread over `cpu`, `cores` and `host`, on 300 over the members of `xpu`, and on
  the cases worked by hand. Four faults were injected: the wrong member recorded as a
  relation's owner, a relation not uploaded where it is read, and the components placed on
  the first member while the owners were recorded elsewhere, were each caught by several
  tests; every component on the first member, consistently, was caught only by the test
  that puts a device reversing its downloads in second place (it shows in 16 of 300 rule
  sets; with a speed of 0.01 that site gets no component). Timed (see *Measured*, 15:23):
  exactly as fast as `cores` on both workloads, so not the default.
- `streamlog bench`, two more parts and three options. *Or-parallel* (`--depth <n>`), between
  the top-down and bottom-up parts, measures one `all` over a search tree of `2ⁿ` leaves
  (default 1024), each thirty reversals, with one task and every number of workers, and
  checks the calls against the number known in advance. *Bottom-up* takes `--closures <n>`:
  the closures of `n` random graphs, independent of each other, which `xpu` computes on
  different members; every device must give the same relations and counts. *Batches*, the
  last part (`--batches <n>`, default 64, `--in-flight <n>`, default 4), sends requests
  `path(k, y)` in batches of 256 to each device, that many batches at a time, and requires
  every device to answer every request with as many rows; it reports requests per
  second.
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
- The device `cores`, the first step of Stage 4: the primitives of the device contract on
  every core of the machine, in safe Rust on scoped threads of the standard library, with
  algorithms suited to a CPU (a merge sort of packed keys; joins and differences by binary
  search) and no kernels. It passes the device check, every conformance case with its bulk
  queries and `ext(p)` on it, and the generated programs, on the development machine. Its
  own test cuts inputs into parts as small as one element, with 1 to 16 threads; six faults
  injected by hand at the boundaries between parts were each caught.
- `streamlog bench --workers <n>`, repeatable: the numbers of workers of the top-down part.
  The bottom-up part measures `cores` by default, with the other devices.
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

- Every walk over a term is iterative: comparing, ordering, hashing, cloning, dropping,
  printing, unifying, substituting and the occurs check in `streamlog-core`; the store,
  its occurs check and its type check in `streamlog-pim`; the checker's typing of terms;
  matching in the reference machine's search. A term built at run time may be as deep as
  memory allows: a list of a million elements used to overflow the stack.
- Dropping a program no longer recurses over its processes.
- `ROADMAP.md` is forward-looking only, and ordered by applications. It says what the KL1
  line left open and what people will want to try, to challenge and to build with
  StreamLog, by the three roles of reasoning, coordinating and knowing, with what works
  today and what is missing. It says what the project itself could not reach, and gives
  the application it steers by, an agent with an exact half: a model proposes, facts and
  rules decide, tasks act, and the record replays (*Outlook*). A second outlook asks the
  same of five fields, economists, biologists, chemists, physicists and mathematicians:
  what the project did there, what the field wants today, and what StreamLog could reach
  with each release; none of its items is a program that must run. What the page says
  about the project and about the work of others has its sources at the end. Then what
  remains for Alpha 0.1.0, and a proposal: the rules
  by which a feature lands; the releases 0.2 (first programs: numbers, order, strings,
  sets, type parameters, notation, an interactive query), 0.3 (knowledge at scale:
  negation, aggregates, relations as values, facts from files, Linux and NVIDIA, and a
  named measurement of bottom-up speed, the gigalips), 0.4
  (systems that stay up: closing channels, promises in messages, groups of tasks, a host
  library) and 0.5 (closing the language), each
  with its part of the proofs and the programs that must run; what Beta takes, with each
  open issue of §6 sorted by whether it would change programs accepted before; what comes
  after 1.0, with a check for replicas that agree without coordination and facts that
  carry a tag; and what is not planned. Decided on 2026-12-09 and recorded there: the
  language may grow from 0.2 on; integers have any size; type parameters belong to the
  specification; failure semantics starts with closing channels; knowledge (0.3) comes
  before systems (0.4); Beta waits for the programs of all three releases; knowledge that
  changes is passed to bulk queries as set values (0.3), and there is no store shared by
  all tasks. The record of the stages and gates is in this changelog; the reasons why `xpu`
  is a device and not a keyword moved to `docs/device-abi.md`.
- `streamlog_psi::admits`, the search for an execution of the reference machine with the
  labels of a run, counts the states waiting to be visited against its budget, and gives
  no conclusion when the memory limit is passed. A program that spawns without end has
  larger states at every step, and the search held 74 GB before its count of visited
  states reached the budget.
- The device `cuda` opens only in a build with the feature `cuda`
  (`cargo build --features cuda`): it is unverified, and a default build should not offer
  it. Without the feature it reports that it is unverified.
- `streamlog-syntax`: a constructor or procedure whose declaration was refused is reported
  as such, where the lowering stopped on an internal check (status 70). Found by the new
  fuzz test.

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
- `streamlog-delta`: `ext(p)` on a device is evaluated by the strongly connected components
  of the dependency graph of the derived predicates, each component after those it reads,
  and components that do not depend on each other at the same time, on threads of their
  own (Stage 4). Within a component the evaluation is the semi-naive one as before, with
  the relations of earlier components read as complete. The relations are the same; the
  rounds and inferences are now counted per component and summed, so a program with
  several components reports more rounds than before and, where a rule reads an earlier
  component, usually fewer inferences. Of two components that fail, the error is the one of the
  first, whichever thread ends first. Four faults injected by hand (all predicates in one
  component, the dependencies dropped, an atom on an earlier component read as a delta,
  the results of concurrent components taken out of order) were each caught; the last
  only once a test of that choice of error was added.
- `streamlog-pim`: the run queue is taken less often. A profile of the top-down benchmark
  on sixteen workers (macOS `sample`, informal) had about a fifth of the workers' samples
  waiting for the lock of the run queue, at the two places of every turn: putting the
  task back and taking the next one. Now a worker whose task has used up its quantum goes
  on with it without the lock when no task is waiting (that passes over no task, so F2
  holds as before), and otherwise puts it back and takes the head under one lock, without
  waking another worker. The queue is still the one first-in first-out queue. The model
  check, the suites with 50 random configurations per worker count and the differential
  runs pass; four faults injected into the new code (a stop ignored, last-in first-out,
  going on although tasks wait, a dispatch not counted) were each caught. **Timed** on a
  silent machine (see *Measured*, 15:23): sixteen workers 37.32 M LIPS and twelve 35.31 M,
  against 28.14 M and 26.75 M at 12:55 before the change, and a profile of sixteen workers
  shows no waits for the lock of the queue any more. The change is the only one to the
  top-down path between the two runs. Side by side in one slot (15:56, *Measured*), the
  build from before the change ran 28.75 M LIPS on sixteen workers, the current one
  33.0 to 35.1 M. (A first timed run, at 13:35, had found no gain; it was spoiled, see
  *Measured*.)
- `streamlog-pim`: or-parallel parts are cheaper to hand around (Stage 4), by what the
  profile of 15:23 showed: every part took the lock of the query's record at the start
  and at the end of each of its turns of 256 steps, and went back on the run queue's list
  after each. Now a part that has used its turn goes on under its worker, taking no lock,
  while nothing else wants that worker: no task waits, every part on the list has a
  waiting worker to take it, the run is not stopping, and the task that owns the query is
  not waiting for a part to end its turn. Otherwise it goes back on the list as before.
  A fault of the query is read from a flag, without the lock. A part keeps its answers
  until it is exhausted and hands them in together with the count of open parts, under
  one lock. Tested: the suites with 50 random configurations per worker count, the
  differential runs (2000 programs: 14,707 runs with `all`, 372 parts taken over), the
  loom model (15,364 executions of the or-parallel program, 11,176 of them with a part
  handed over), and a new test that stops a run while two parts search for ever without
  a choice point left to split, and requires every worker back within ten seconds. Of
  twelve faults injected, six were caught: answers not handed in, the count of open parts
  not lowered or not raised, a copied part that keeps later bindings, and a part that
  always goes on (by the new test); the owner waiting without looking for a change was
  caught by the model check. Not caught, because they cost only time: a part that goes on
  although a task waits, although parts wait without a worker, although the owner waits,
  or although the run is stopping (the owner is then back on the run queue, so a task
  waits anyway); a part put back without counting a change; no fault check at the start
  of a turn (no well-moded program faults there). **Timed** on a silent machine (15:56,
  *Measured*): one query 8.3 times as fast on twelve workers as on one, where it was 7.4;
  side by side in the same slot, 0.643 s against 0.716 s on twelve workers and 0.631 s
  against 0.708 s on sixteen, about a tenth less.
- `streamlog-pim`: or-parallel parts make fewer trips through the run queue's list, by
  what the profile of 15:56 showed: the waits left were for the run queue's lock, when
  parts went back on its list. One part that went back made the list longer than the
  number of idle workers, so the parts that ended a turn next went back too, until a
  worker took the first one again; and when the owner of the query waited, every part
  went back at once. Now a part that may not go on takes the next work under the same
  lock (`Shared::requeue_job`, as `requeue` does for a task): a task if one waits, or else
  the oldest part, so the list keeps its length and no other part sees more parts than
  idle workers. And when the owner waits for a part, the first part to end a turn answers
  it directly, not through the list: it splits off a piece of its own tree for the owner
  and goes on, or, with no choice point left, hands over itself. The owner keeps that
  part across its turns. Tested: `verify.sh full`, the suites with 50 random
  configurations per worker count, the differential runs (2000 programs: 14,707 runs
  with `all`, 839 parts taken over), and loom with a second or-parallel program of three
  alternatives, in which a part is split off for the waiting owner (25,616 executions,
  180 of them with such a part; the program of two alternatives: 8,344 executions, 360
  with a part handing over itself). Of ten faults injected, four were caught: a part
  given to the owner and not counted open, two parts answering the same wait (a part
  lost: the run hangs), the owner dropping its paused part, and a part that always hands
  over itself rather than a piece (by the new loom program). Not caught, because other
  protections cover them or they cost only time: no change counted when answering (the
  owner holds the record's lock from raising its flag until it waits, so the
  notification alone wakes it), a part left on the list without a change (it answers
  the owner when it next runs), a change claimed when the part did not stay, the
  requeue without its check for a stop (the owner is on the run queue then), the requeue
  taking a part before a waiting task (the owner keeps a worker that serves the queue),
  and the owner never running its own part. That last fault failed one test once; the
  failure did not come back in 64 runs of that build, nor in 260 runs of the correct one,
  200 of them four at a time. **Timed** on a silent machine (16:28, *Measured*), the
  two builds in alternating runs: on sixteen workers 0.538 s and 0.554 s against
  0.632 s and 0.623 s, 13 % less; on eight and twelve workers the pairs disagree (twelve:
  0.552 s and 0.591 s against 0.658 s and 0.570 s), within the drift of the slot. One
  query now runs 9.0 times as fast on sixteen workers as on one, and for the first time
  faster on sixteen than on twelve. A profile of sixteen workers has 5 % of its samples
  waiting for locks, against 12 % at 15:56.
- `streamlog-pim`: the pure engine does not try a clause whose body begins with an
  equation between a parameter and a term with a constructor when the argument there has
  another constructor (`ClauseCode::guard`, computed when the program is compiled). That
  branch would fail at its first step, so only the steps change. A choice point now ends
  when no clause after the one taken may match, so a predicate that its first equations
  make deterministic, such as `app` or `nrev` on a given list, leaves no choice point
  behind. Found with parallel `once` and `if`: the top-down benchmark runs its loop by
  `if` queries, and their searches, deterministic but full of such choice points, were
  split whenever a worker was idle, mostly into parts that failed at once or took the
  whole rest of the search with them (23,000 to 41,000 parts per run on sixteen workers,
  and about half the inferences per second, informally, on a busy machine). **Timed** on
  a silent machine (18:08, *Measured*), against the build before parallel `once` and
  `if`, in alternating runs: no part at any number of workers; sixteen workers 37.38 M LIPS
  against 37.31 M and 35.90 M; one worker 4 % less time, as fewer clauses are tried.
  Or-parallel parts of `all` are larger for the same reason: an alternative that can only
  fail at its first equation is no longer handed over (the "perhaps" of the ROADMAP's
  hand-over item). One `all` over 256 leaves on sixteen workers took 0.103 s with 91
  parts, against 0.182 s and 0.184 s with 5,695 and 5,389 parts; over 1,024 leaves it now
  runs 11.2 times as fast on sixteen workers as on one (9.0 times at 16:28). Two faults
  were injected, an unbound argument taken as a mismatch and the comparison of
  constructors inverted: the or-parallel tests catch each in their first run.
- `streamlog-pim`: the occurs check of unification does not look inside a term known to
  be ground (`store.rs`). It was the largest cost of the pure engine, 48 % of a profile of
  sixteen workers: binding a variable to a list walked the list to its end, so `app`, which
  builds its result one cell at a time, walked the result once per cell, and the naive
  reverse cost a cube of the length where it should cost a square. Now one walk does the
  check and finds out whether the term is ground, and a cell bound to a ground term is
  marked (`Cell::Ground`); later checks stop at a marked cell. The check is as exact as
  before, so the results are the same. A mark set with a binding is undone with it. A mark
  set later, when a check finds a bound cell's term ground, is set only on a cell created
  after the newest choice point: the term may be ground through bindings that
  backtracking undoes, but backtracking to any choice point that exists then removes the
  cell itself. Tested by `tests/occurs.rs`: a term that is not ground is not marked, a mark
  does not survive the backtracking that unbinds a variable under it, and a list of 400
  elements reversed twice comes back. Three faults were injected (the later mark set
  below the newest choice point, a term that is not ground marked when bound, an unbound
  argument of a constructor ignored): the new tests catch each, and the suites and the
  differential runs catch none. In a well-moded program a missed occurs check does not
  change an answer, since every variable is ground when its body finishes and a finite
  term never unifies with a cyclic one; it changes termination, so each new test runs a
  query that must fail at once, under a timeout. A fourth fault, a write capability
  counted as ground, is not caught and is believed to change nothing (a capability never
  becomes a variable); the code does not mark such terms. **Timed** on a silent machine
  (19:33, *Measured*), against the build before it in alternating runs: the top-down part
  on one worker 0.569 s against 1.337 s and 1.335 s (7.86 M LIPS against 3.35 M), on
  sixteen 0.878 s against 1.812 s and 1.863 s (81.55 M against 39.50 M and 38.43 M); one
  `all` over 256 leaves on sixteen workers 0.055 s against 0.102 s and 0.101 s. The
  occurs check went from 48 % of a profile of sixteen workers to 4 %.
- `streamlog bench`: the or-parallel part measures `once` too, over the same tree with
  its answer at the last leaf, so that the whole tree is searched before the first answer
  is known (the calls are known in advance as for `all`), and the top-down table counts
  the parts of its `if` searches that idle workers took.
- `streamlog-pim`: loading a program (`streamlog run` without `--device`) computes `ext(p)`
  with that evaluation on the device `cores`, on every core, where it was computed by the
  evaluation over terms on one core. If the program is refused there (a relation too large
  for 32-bit indices), the evaluation over terms computes it as before.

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

### Results of the whole machine (Gate 4)

All on the development machine, an Apple M4 Max (Darwin 27.2), on 2026-12-08, on the
sources of commit 973a0ea (`verify.sh all`, 19:38 to 19:42, and the runs named below).

- **Devices.** `cores` and `xpu` are conforming: `device check` (300 rounds; `xpu` 900,
  300 per member), `conform --device` (124 cases each, 0 failed) and the generated programs
  per device pass, beside `cpu`, `host`, `metal` and `opencl`. `ext(p)` is computed at load
  by components, on `cores`.
- **Or-parallel search.** `all` gives the reference's set on every generated query, and
  `once` and `if` its first answer, with four workers and turns of one step (2000
  programs: 14,707 runs with `all`, 715 parts taken over; 20,234 with `once` or `if`, 273
  parts). The generated concurrent programs, run with 1, 2, 4 and 16 workers, are
  executions of the reference machine (8000 runs). The or-parallel tests pass with 1 to 16
  workers and turns of 1 to 4096 steps, and a query whose depth-first search does not end
  stays open while parts are taken. The suites pass with `STREAMLOG_PIM_REPEATS=50`.
- **Model check.** Ten programs, 248,212 executions at three preemptions; three of them are
  of or-parallel search (two of `all`, one of `once`), and assert that parts were handed
  over.
- **Fault injection.** Each step injected its faults; what escaped is listed with it under
  *Added* and *Changed*: in the hand-over of `all`, a change counted too early (it costs
  only time); in `once` and `if`, a part kept after its parent was cancelled (work only)
  and the owner running its own part first (a liveness fault no test sets up); in the
  marks of the occurs check, a write capability counted as ground (believed to change
  nothing).
- **Timed** on silent machines, each step against the build before it (README "Speed",
  *Measured*): one worker 7.95 M LIPS and sixteen 83.34 M on the top-down benchmark; one
  query over 1,024 leaves 8.7 times as fast on sixteen workers as on one as `all`, 8.5
  times as `once`. The steps that did not pay are reported too: `xpu` placing work in
  turn lost to `cores`, and placed by speed it equals `cores` here, so it is not the
  default; parallel `if` halved the top-down rate until the clause guards; after the
  cheaper occurs check a single query gains less from the workers than before, in half
  the time.
- **Not done**: fair work stealing for the run queue. The profiles show no waits for the
  queue's lock since its fast path, so it is not called for.
- `cuda` is unverified, as before. No result disagrees with a verdict or a trace of the
  specification; there is still no `spec/ERRATA.md`.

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

The same benchmark with the device `cores` and the top-down part at five numbers of
workers, on 2026-12-08 from 12:55:04 to 12:57:11, the machine otherwise quiet; release
build of the sources with `cores` and before the evaluation by components (which changes
nothing for `ext(path)`, a single component). Each time is the median of five runs.

- Top-down: 1 worker 3.15 M LIPS (1.422 s); 4 workers 12.31 M (1.454 s); 8 workers
  21.61 M (1.656 s); 12 workers 26.75 M (2.007 s); 16 workers 28.14 M (2.543 s), 8.9 times
  one worker. A task slows down from eight workers on, before the efficiency cores are
  used; the cause is not known yet. Against the morning's run the numbers are 6 % (one
  worker) and 9 % (sixteen) lower.
- Bottom-up, 2,500 nodes and 6,500 edges: `cpu` 3.706 s (3.56 M LIPS), `cores` 0.682 s
  (19.36 M), `metal` 2.562 s (5.15 M), `opencl` 4.148 s (3.18 M).
- Bottom-up, 1,000 nodes and 2,500 edges: `cpu` 0.577 s (3.58 M LIPS), `cores` 0.133 s
  (15.56 M), `metal` 1.079 s (1.92 M), `opencl` 1.431 s (1.45 M).
- So `cores` is 5.4 and 4.3 times as fast as `cpu`, and 3.8 and 8.1 times as fast as
  Metal: on this machine and this program the CPU's sixteen cores beat its GPU at both
  sizes.

**Spoiled: the runs of 13:35 and 14:10.** From 13:15 to 15:22, four `streamlog conform`
processes of this project's own kept four cores busy. They belonged to a deliberately
faulty build (a fault injected to show that the tests catch a run that ignores a stop);
the test hung as intended and was ended by a time limit that killed only `cargo`, so its
processes went on. They were found at 15:22, when the machine was read before a timed
run, and ended. The two runs below were taken beside them, and their numbers and the
conclusions drawn from them (that the change to the run queue did not pay, that
or-parallel `all` flattens beyond eight workers) are withdrawn. Both were redone at 15:23.
The 12:55 run was before 13:15. Time limits now go through a guard that ends the whole
process group.

The top-down part once more after the change to the run queue, on 2026-12-08 from 13:35:00
to 13:35:48 (spoiled, see above), the median of five runs: 1 worker 2.96 M LIPS
(1.509 s); 4 workers 10.78 M (1.660 s); 8 workers 19.96 M (1.793 s); 12 workers 25.77 M
(2.083 s); 16 workers 28.14 M (2.543 s). Sixteen workers are where they were at 12:55, to
the millisecond; the smaller numbers are lower, one worker by 6 %, which the change
cannot cause (one worker never waits for the lock) and which is within the differences
between today's runs. The change to the run queue has no measurable effect here.

Or-parallel `all`, on 2026-12-08 from 14:10:00 to 14:10:47 (spoiled, see above), the
median of five runs: one query, `all` over a tree of 1,024 leaves, each thirty naive
reversals, 15,271,934 calls (counted, and equal to the number known in advance, in every
run). 1 worker 5.328 s, 2.87 M LIPS, no part handed over; 4 workers 1.461 s, 10.45 M (3.6
times one worker), 635 parts; 8 workers 0.943 s, 16.20 M (5.7 times), 3,003 parts; 12
workers 0.899 s, 16.98 M (5.9 times), 4,494 parts; 16 workers 0.870 s, 17.55 M (6.1
times), 5,285 parts. It scales up to eight workers and then hardly at all, while the
parts grow in number. Independent tasks reached 8.9 times on sixteen workers the same
day.

**On a silent machine**, 2026-12-08 from 15:23:58 to 15:26:07: the ManyTalk sessions had
stopped their agents for it, and total CPU was 5.1 % before the start, none of it this
project's. The sources of commit 3e18334, release build, each time the median of five
runs.

- Top-down: 1 worker 3.29 M LIPS (1.360 s); 4 workers 12.58 M (1.423 s), 3.8 times one
  worker; 8 workers 24.62 M (1.454 s), 7.5 times; 12 workers 35.31 M (1.520 s), 10.7
  times; 16 workers 37.32 M (1.918 s), 11.3 times. A task slows down by a tenth up to
  twelve workers, as many as there are performance cores, and by two fifths on sixteen.
- Or-parallel `all` (1,024 leaves, 15,271,934 calls, counted in every run): 1 worker 4.778 s
  (3.20 M LIPS); 4 workers 1.269 s (3.8 times), 931 parts; 8 workers 0.787 s (6.1 times),
  2,539 parts; 12 workers 0.642 s (7.4 times), 4,005 parts; 16 workers 0.667 s (7.2 times),
  6,181 parts. It gains with the performance cores and not beyond them, and trails
  independent tasks from eight workers on.
- `xpu` against the single devices. It measured its members first (0.694 s): Metal 0.007
  and OpenCL 0.006 of the speed of `cores`. Three independent closures of 1,000 nodes and
  2,500 edges (2,429,414 rows, 6,078,475 inferences): `cpu` 0.664 s, `cores` 0.211 s,
  `metal` 3.124 s, `xpu` 0.211 s. (`cpu` evaluates the three components on three threads
  too: the evaluation by components runs independent components at the same time on any
  device.) 64 batches of 256 requests `path(k, y)` on ext(path) of 826,330 rows, four in
  flight, 13,570,791 answer rows: `cpu` 0.150 s, `cores` 0.141 s, `metal` 1.579 s, `xpu`
  0.139 s. So `xpu` is `cores` here, as its placement predicts; it would differ only on a
  machine whose GPU comes near the CPU's cores.
- Profiles of sixteen workers in the same slot (macOS `sample`, 3 s each, informal). Top-down:
  the occurs check of unification (`Store::occurs`) is the largest entry, about a quarter of
  all samples; then reading the store, the search loop, unification; no waits for the lock
  of the run queue; workers idle at the end of the run, waiting for work. Or-parallel: the
  occurs check again first; then waits for the lock of the query's record (in
  `orpar::help`, which takes it at every turn of every part), for the run queue's list of
  parts (`offer_job`), copies of the bindings for new parts (`Search::split`) and their
  release.

**On a silent machine again**, 2026-12-08 from 15:56:20 to 15:58:58, granted by the
ManyTalk sessions (total CPU 6.1 % before the start, none of it this project's): the
cheaper hand-over of or-parallel parts (the working tree on commit 7da3037), the build
before it (3e18334; no source of the crates changed between the two commits), and the
build from before the change to the run queue (95d8643), in that order and then the new
build once more. Each time the median of five runs.

- The new build, top-down: 1 worker 3.22 M LIPS (1.391 s); 4 workers 12.58 M (1.422 s);
  8 workers 24.73 M (1.447 s); 12 workers 34.33 M (1.564 s); 16 workers 35.06 M
  (2.042 s). Or-parallel `all` (1,024 leaves, 15,271,934 calls, counted in every run):
  1 worker 4.775 s (3.20 M LIPS); 4 workers 1.219 s (3.9 times), 172 parts; 8 workers
  0.707 s (6.8 times), 2,080 parts; 12 workers 0.573 s (8.3 times), 4,279 parts;
  16 workers 0.591 s (8.1 times), 5,639 parts.
- The build before the cheaper hand-over, 12 and 16 workers: top-down 1.765 s and
  2.137 s; or-parallel 0.716 s and 0.708 s (4,149 and 6,152 parts).
- The build before the change to the run queue, top-down: 1 worker 3.21 M LIPS
  (1.394 s); 16 workers 28.75 M (2.490 s), as at 12:55 (28.14 M).
- The new build once more, 12 and 16 workers: top-down 1.804 s and 2.168 s; or-parallel
  0.643 s and 0.631 s (4,345 and 5,879 parts).
- So the machine slowed during the slot: the top-down part, whose code is the same in the
  three builds since the run queue changed, went from 1.564 s to 1.804 s on twelve
  workers. Against the runs next to it, the cheaper hand-over saves about a tenth of the
  time of one query (0.643 s against 0.716 s, 0.631 s against 0.708 s), and the run
  queue's fast path 13 to 14 % of the time of sixteen tasks (2.137 s and 2.168 s against
  2.490 s).
- A profile of the new build, sixteen workers, one query of 2,048 leaves (macOS
  `sample`, 2 s, informal): no waits for the record's lock in `help` any more (before,
  about a tenth of all samples); the occurs check first, as before; the waits left are
  for the lock of the run queue, when parts go back on its list (`offer_job` from
  `put_back`, then `next_work`), about a tenth of the samples.

**On a silent machine a third time**, 2026-12-08 from 16:28:44 to 16:32:02, granted by
the ManyTalk sessions (total CPU 7.7 % before the start, none of it this project's): the
build with fewer trips of the parts through the list (the working tree on commit
93911b0) and the build of that commit, alternating: new, before, new, before. Each time
the median of five runs.

- The new build: top-down 1 worker 3.23 M LIPS (1.385 s); 4 workers 12.51 M (1.431 s);
  8 workers 24.63 M (1.453 s); 12 workers 34.84 M (1.541 s); 16 workers 35.23 M
  (2.032 s). Or-parallel `all` (1,024 leaves, 15,271,934 calls, counted in every run):
  1 worker 4.847 s (3.15 M LIPS); 4 workers 1.261 s (3.8 times), 886 parts; 8 workers
  0.700 s (6.9 times), 2,200 parts; 12 workers 0.552 s (8.8 times), 4,370 parts;
  16 workers 0.538 s (9.0 times), 5,771 parts.
- Or-parallel on 8, 12 and 16 workers, in the order of the runs: before 0.813 s, 0.658 s,
  0.632 s; new 0.755 s, 0.591 s, 0.554 s; before 0.727 s, 0.570 s, 0.623 s.
- The top-down part in the same runs, the same code in both builds, as a measure of the
  drift: on twelve workers 1.541 s, 1.787 s, 1.801 s and 1.733 s; on sixteen 2.032 s,
  2.314 s, 2.211 s and 2.091 s. So the machine varied by up to 15 % during the slot.
- So on sixteen workers the new build was faster in both pairs, by 13 % on the mean; on
  eight and twelve workers the second `before` run beat the second `new` one, and the
  difference is within the drift.
- A profile of the new build, sixteen workers, one query of 2,048 leaves (macOS
  `sample`, 2 s, informal): 5.3 % of the samples wait for a lock (11.6 % at 15:56): 3.2 %
  for the run queue's in `requeue_job`, 1.6 % for a record's, when a part left on the
  list is counted as a change. The occurs check of unification has 40.6 %.

**On a silent machine a fourth time**, 2026-12-08 from 18:08:03 to 18:11:19, granted by
the ManyTalk sessions (total CPU 5.8 % before the start, none of it this project's):
parallel `once` and `if` with the clause guards (the working tree on commit b20ab83),
first alone, then against the build of that commit, alternating: before, new, before. Each
time the median of five runs.

- The new build: top-down 1 worker 3.43 M LIPS (1.303 s); 4 workers 13.10 M (1.366 s);
  8 workers 25.07 M (1.428 s); 12 workers 35.92 M (1.494 s); 16 workers 38.52 M
  (1.858 s); no part handed over at any number of workers. Or-parallel `all` (1,024
  leaves, 15,271,934 calls, counted in every run): 1 worker 4.541 s (3.36 M LIPS);
  4 workers 1.158 s (3.9 times), 23 parts; 8 workers 0.599 s (7.6 times), 50 parts;
  12 workers 0.444 s (10.2 times), 93 parts; 16 workers 0.404 s (11.2 times), 126 parts.
  Or-parallel `once`, its answer at the last leaf (15,273,982 calls): 1 worker 4.541 s;
  4 workers 1.159 s (3.9 times), 21 parts; 8 workers 0.617 s (7.4 times), 54 parts;
  12 workers 0.436 s (10.4 times), 98 parts; 16 workers 0.415 s (10.9 times), 120 parts.
- Alternating, 1 and 16 workers, a tree of 256 leaves (3,817,982 calls): top-down, before
  1.388 s and 1.919 s, new 1.332 s and 1.915 s, before 1.388 s and 1.994 s; or-parallel
  `all`, before 1.194 s and 0.182 s (5,695 parts), new 1.134 s and 0.103 s (91 parts),
  before 1.192 s and 0.184 s (5,389 parts); `once` (new only) 1.141 s and 0.104 s
  (82 parts).
- So the engine is 4 to 5 % faster on one worker (fewer clauses tried), the top-down part
  on sixteen workers is as fast as before (its `if` searches leave no choice point, so
  none is split), and one `all` on sixteen workers takes 44 % less time, with a sixtieth
  of the parts. `once` costs about what `all` costs.
- A profile of the new build, top-down on sixteen workers (macOS `sample`, 2 s, informal):
  no waits for a lock; idle workers waiting for work at the end of the runs, 17 % of the
  samples; the occurs check of unification (`Store::occurs`) 48 % of all samples, 58 % of
  those not idle; then reading the store (11 %), the search loop and unification.

**On a silent machine a fifth time**, 2026-12-08 from 19:33:41 to 19:35:44, granted by
the ManyTalk sessions (total CPU 6.7 % before the start, none of it this project's): the
ground marks of the occurs check (the working tree on commit 0896cfc), first alone, then
against the build of that commit, alternating: before, new, before. Each time the median
of five runs.

- The new build: top-down 1 worker 7.95 M LIPS (0.562 s); 4 workers 30.10 M (0.594 s),
  3.8 times one worker; 8 workers 56.64 M (0.632 s), 7.1 times; 12 workers 79.16 M
  (0.678 s), 10.0 times; 16 workers 83.34 M (0.859 s), 10.5 times; no part handed over.
  Or-parallel `all` (1,024 leaves, 15,271,934 calls, counted in every run): 1 worker
  1.921 s (7.95 M LIPS); 4 workers 0.491 s (3.9 times), 12 parts; 8 workers 0.288 s
  (6.7 times), 64 parts; 12 workers 0.219 s (8.8 times), 100 parts; 16 workers 0.221 s
  (8.7 times), 136 parts. Or-parallel `once`, its answer at the last leaf: 1 worker
  1.921 s; 4 workers 0.493 s (3.9 times); 8 workers 0.288 s (6.7 times); 12 workers
  0.235 s (8.2 times); 16 workers 0.225 s (8.5 times).
- Alternating, 1 and 16 workers, a tree of 256 leaves: top-down, before 1.337 s and
  1.812 s, new 0.569 s and 0.878 s, before 1.335 s and 1.863 s; or-parallel `all`, before
  1.140 s and 0.102 s, new 0.482 s and 0.055 s, before 1.137 s and 0.101 s; `once`, before
  1.139 s and 0.104 s, new 0.480 s and 0.056 s, before 1.137 s and 0.103 s.
- So one worker does 2.35 times the work in the same time, and sixteen workers about
  twice. A single query gains less from the workers than before (8.7 times one worker on
  sixteen, against 11.2 at 18:08), as every step is cheaper and the hand-over is not; in
  seconds it takes about half as long as at 18:08 (0.221 s against 0.404 s).
- A profile of the new build, top-down on sixteen workers (macOS `sample`, 2 s, informal):
  the occurs check (`Store::scan`) 4.4 % of all samples; idle workers waiting for work at
  the end of the runs, which are shorter now, 28 %; reading the store (`Store::view`) 21 %,
  the largest cost; then the search loop (9 %), unification (5 %), and the copying and
  dropping of terms with their allocations.

### Results of the proof track (Lean 4)

- `lake build` succeeds. No `sorry`, no `admit`, no declared axiom and no `native_decide`
  occur in any module the root imports.
- The static layer (§4.2): facts F1–F7 and U1–U3, Lemmas 1, 2, 2ₚ, 3, 4(i), 4(ii), 4(iv)
  and 9. The static regression cases of §4.5 were checked examples before any proof.
- The dynamic layer: the definitions of §3 and §4.1; the regression cases R7, R8, R12,
  R13, R15, R16, R19, R20 and R21 as checked examples; Lemma 4(iii); Lemma 5(a) to (e1)
  and the first part of (e2); the first invariant of Lemma 8; the uniqueness of answers of
  Lemma 6(b); and **Theorem 1**, preservation, for every rule of §3.3–§3.6 and R-HALT.
- What Theorem 1 rests on: `Program.Ok`, the standing assumptions of §4 with "every
  clause variant is well-typed" assumed and not derived. (A3), that a most general unifier
  of terms of equal types exists and preserves types, which the specification cites as
  the standard argument, is proved (`Unify.lean`, 2026-12-09): `theorem1'` and the primed
  corollaries of Lemma 4(iii), Lemma 5 and `lemma5_b_progress` need no hypothesis about
  unifiers. `Open.lean` states nothing any more. One reading: the theorem is about tasks as
  written. That each step of the specification, which identifies tasks up to renaming, has
  such a representative is not mechanized.
- Not formulated: the final instances of Lemma 5(e2), Lemma 5(e3), Lemma 6(a), the
  step-for-step part of 6(b), 6(c), the second and third invariant of Lemma 8. Lemma 7,
  Corollary 1.1 and Theorems 2–5 were not in scope.
- The mechanization made hypotheses explicit that the specification states or that follow
  from its conventions; `proofs/README.md` lists each. None is a gap in a statement of the
  specification, and nothing formulated turned out false.
