# Changelog

All notable changes to the StreamLog implementation are recorded here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and the implementation follows
[Semantic Versioning](https://semver.org/spec/v2.0.0.html).

Implementation versions are separate from the version of the specification. Each entry names
the specification version it implements. The specification keeps its own change history in
`spec/foundation_specification.md`.

## [Unreleased]

Version `0.2.48` (2026-12-16), the forty-eighth push after the release `0.2.0`; `0.2.47`
to `0.2.1` came before. Both machines run specification v0.12.1, which its author issued on
2026-12-16 (v0.12 of 2026-12-15 with three errata corrected) and which
`spec/foundation_specification.md` holds: every case of the
conformance suite passes on the reference machine and on the parallel runtime, on every
device. `streamlog explain` shows the derivations of v0.12. Under `@gpu all` the bulk engine
evaluates negated calls, aggregates and the integer built-ins on the device; the predicates
that make other values (rationals, strings, sets), and the instances of predicates with
relation arguments, are computed on the CPU (at load, and at the first request of an
instance) and read by the device as tables. Work on `0.3.0`
has begun: the proofs of the bulk layer came first, the tools of 0.3 followed, as the owner
decided them on 2026-12-15 (ROADMAP, *Decided*, item 33), and v0.12 is being implemented in
slices (ROADMAP, *0.3.0*, W5); the owner decided on 2026-12-16 how the devices will compute
values (item 34), and it is done: typed `int` columns, the primitives `reduce` and
`arith`, and the evaluation of aggregates and integer built-ins with them. The programs
W5 names all run, the reachability service last.

### Verified (0.2.48)

- `0.2.46` (`0ea7485`) on both machines with NVIDIA GPUs, on 2026-12-16. On the Linux
  machine x1 (RTX 4090, driver 620.73.04), `verify-linux.sh full devices` was green from
  20:11 to 20:16. On the Windows machine ds0 (two RTX 5090, driver 621.01, CUDA 13.0),
  `verify-windows.ps1 full devices` was green from 20:07 to 20:13. On each machine:
  - 348 tests passed;
  - all 336 conformance cases passed on the parallel runtime and on `cpu`, `rows`, `host`,
    `cores`, `opencl` and `xpu`, and on `cuda` (x1) or `cuda` and `cuda:1` (ds0);
  - `device check` passed on each device, and the generated programs on every device
    (14 tests).

  So the device kernels of `0.2.34` and `0.2.35`, `sl_reduce` and `sl_arith`, now compile
  under NVRTC and agree with `cpu` bit for bit on all three GPUs; since `0.2.36` they
  evaluate aggregates and integer built-ins there, and the relation arguments of `0.2.32`
  run there too. CUDA had last run on x1 with `0.2.31`, on ds0 with `0.2.22`. Only the
  documents change in `0.2.48`.

### Added (0.2.47)

- **The outcomes of the sub-searches exist, in Lean** (register D4, its last step). §3.4
  says that S-NOT and S-AGG are well-defined level by level. The new module `Outcomes` builds
  these outcomes for every program that satisfies the standing hypotheses and has stratified
  clauses: each level keeps the outcomes below it and takes the others from the traversals
  of the level below. The result (`Program.leveled`) has the outcomes of its own traversals
  in every world (`Program.leveled_subSearchOk`). Three facts carry the proof:
  - the traversal of a query of level `L` reads only outcomes below `L`;
  - every level satisfies the standing hypotheses, because its aggregates read typed tuples
    from typed queries;
  - an aggregate's outcome, read at its canonical atom, serves every atom of that form,
    because their traversals are renamings of one another with the same ground tuples.

  Theorem 5(a)(b) of v0.12 now hold without the hypothesis on the outcomes
  (`theorem5_a_leveled`, `theorem5_b_leveled`). With this, D4 is done in Lean; Lemma 7(a),
  finiteness, stays outside it as for v0.11.
- **Changed:** the standing hypothesis `Program.AggTyped` is asked only of aggregates typed
  as (p-agg) and S-AGG give them: tuple variables new, pairwise distinct, made ground by the
  atom, and its only variables. Every use had these premises, so each result that rests on
  it is now stronger. `HasTy.vw_inv` is stated for terms typed in any world. `lake build`
  120 jobs, no warning; 5578 constants (2647 theorems), only the three standard axioms;
  about 31,900 lines.

### Added (0.2.46)

- **Theorem 4(b) of v0.12 in Lean** (register D4). When the depth-first search of a bulk
  query terminates, its answers are exactly the rows that `tabled all` and `@gpu all` read
  from the perfect model of the empty world (`theorem4_b_answers_v12`). An answer is in the
  model of the query's world (Theorem 5(a) of v0.12) and so, its inputs having no names,
  in that of the empty world (Lemma 7(b)). A row that unifies with the query is the answer
  of a success leaf, because the alternative of Theorem 5(b), a divergent node, makes the
  tree infinite. With it the weak bisimulation of v0.11 carries over: the same traces and
  completed traces (`theorem4_b_traces_v12`, `theorem4_b_completed_v12`). To share the
  proof, `Theorem4Bisim` is now stated for any program whose exhausted search collects the
  bulk answers (`CollectsBulk`), which v0.11 (`collectsBulk_v11`) and v0.12
  (`collectsBulk_v12`) each prove. Theorem 4(c) needed no change: a divergent negated call
  or aggregate is one way for the tree to be infinite. One reading of the bulk engine: on
  rows of its column types made of values without names, `bulkExt q` is the perfect model
  of the empty world. `lake build` 118 jobs, no warning; 5511 constants (2597 theorems),
  only the three standard axioms.

### Added (0.2.45)

- **Theorem 5(f) and Lemma 7(b) of v0.12 in Lean** (register D4). The perfect model does not
  depend on the world: for `Δ ⊆ Δ'` and an atom whose inputs are values of `Δ`, it is in the
  model of `Δ'` iff it is in that of `Δ` (`theorem5_f_v12`). It is proved directly, as §4.3
  does ("names come from the inputs"), because for v0.12 neither monotonicity nor
  completeness of the search gives it (R34). Following the mode derivation of each clause,
  every variable is made ground by an equation with a ground side, by a call whose outputs
  come from its inputs, by a built-in (B4), or by an aggregate. So every value in a
  derivation is a value of the smaller world, and the set an aggregate ranges over is the
  same in both worlds. The extension of §3.6 takes its witnesses from the values without
  names, which are the values of the empty world: it is the perfect model of the empty
  world, built level by level. So for an atom whose inputs have no names, as the relation
  arguments of an eligible predicate do, it is in the extension iff it is in the model of
  every world (`lemma7_v12`). One new hypothesis: `agg(S)` is a value of the aggregate's
  result type (`Program.AggValues`). Lemma 7(a), finiteness, stays outside Lean as it did
  for v0.11, and R34 is not checked on its own program, since `theorem5_f_v12` states its
  claim for every program. Theorem 4 for v0.12 comes next. `lake build` 116 jobs, no
  warning; 5493 constants (2584 theorems), only the three standard axioms; about 30,800
  lines.

### Added (0.2.44)

- **Theorem 5(a)(b) of v0.12 in Lean, from the traversals** (register D4, step 3 of its plan,
  second part). The hypothesis of 0.2.43, that the outcomes of the sub-searches agree with
  the perfect model, is now proved by induction on the levels, as §4.3 argues ("it uses (a)
  and (b) for the levels below"), from a hypothesis about the search alone: the outcomes the
  program supplies are those of the reference traversals (`Program.SubSearchOk`, which is
  what S-NOT and S-AGG say). The tree of a sub-search of level `L` negates and aggregates only
  below `L`; the answers of its success leaves are in the model by (a); and when its traversal
  ends, every atom of the model is such an answer by (b) for a finite tree. A built-in's tree
  has no negated call, which starts the induction. So every answer of a query is in the
  perfect model, and every atom of the perfect model is the answer of a success leaf or the
  tree has a divergent node (`theorem5_a_v12`, `theorem5_b_v12`). Changed on the way:
  - S-NOT and S-AGG read the outcome at the negated call with its type instance, the query
    whose traversal §3.4 names, and the perfect model holds atoms at an instance, as
    `ModelAt` does. That the outcome is the same at every instance is now part of
    `VariantsUniform`, the hypothesis of Lemma 10(d). Before, the outcome was read with the
    instance erased, and a model read that way could not tell instances apart.
  - The aggregate's part of the hypothesis carries the premises of (p-agg) that the tuple
    variables are new and made ground by the query. Without them a tuple variable missing
    from its atom would make the set `S` infinite.
  - Lemma 5(e3) and the lifting step of 5(b) take the root of the tree, so the agreement is
    needed only at its nodes. The lemma behind Theorem 4(b) that the model of an eligible
    predicate is the same at every instance now uses the positive clauses that eligibility
    asks for.
  Not mechanized: that outcomes satisfying the hypothesis exist, which is §3.4's "the rules
  are well-defined, level by level". Theorem 5(f) for v0.12 with R34, Lemma 7 for v0.12's
  eligibility and Theorem 4 come next. `lake build` 114 jobs, no warning; 5438 constants
  (2549 theorems), only the three standard axioms; about 30,000 lines.

### Added (0.2.43)

- **The perfect model in Lean, and Theorem 5(a)(b) for it** (register D4, step 3 of its
  plan, first part). A program with negated calls and aggregates means its perfect model
  (§3.4): with levels as §1.6 gives them (`Stratified`), each level is the least model of
  its clauses, with negated calls and aggregates read in the levels below
  (`PerfectModel`). The model is a fixpoint read in itself, as §3.4 says, and for a program
  without the two goals it is the least model of v0.11. R32 is checked on it: `late(1)` is
  in the model and `nlate(1)` is not, and with the true outcomes the node `¬late(1)` is
  divergent and its own only child. Theorem 5 holds for the perfect model under one named
  hypothesis, that the outcomes of the sub-searches agree with the model where the rules
  read them (`Program.OutcomesAgree`; R32's fixture satisfies it), and with `agg(S)` a
  function of the set (`Program.AggSet`):
  - (a) every answer of a query is in the perfect model;
  - (b) every atom of the perfect model is the answer of a success leaf, or the search tree
    has a divergent node; a finite tree has none, so there completeness is unconditional.
  Lemma 5(e3) and the lifting step of 5(b) now take the ground proof over a second program
  that decides negated calls and aggregates otherwise (`lemma5_e3_with`, `liftWith`); the
  earlier statements are their special case. Two readings are stated in
  `proofs/README.md`: the set `S` of an aggregate ranges over tuples of terms, where §3.4
  takes values of their types (the model's atoms were untyped before too), and any
  stratification serves, not only the least levels. Proving the hypothesis by induction on
  the levels, Theorem 5(f) for v0.12 with R34, Lemma 7 for v0.12's eligibility and
  Theorem 4 come next. `lake build` 112 jobs, no warning; 5337 constants (2499 theorems),
  only the three standard axioms; about 29,300 lines.

### Added (0.2.42)

- **The typing rules of v0.12 in Lean, and Lemma 5 and Theorem 5(a)(b) for them** (register
  D4, step 2 of its plan, second part). (p-not) and (p-agg) are rules of the pure typing
  (`PTyped.neg`, `PTyped.agg`, with `AggRes` for the result type), and weakening, the
  substitution lemmas, composition, strengthening, renaming and Lemma 10(a) have their
  cases. Lemma 5 holds for programs with negated calls and aggregates: a well-moded branch
  always has a step (S-NOT's and S-AGG's atoms are values or have only the tuple as
  variables, by the typing), and the step keeps it well-moded. The ground proofs of Lemma
  5(e3) and the derivations of the model read negated calls and aggregates relative to the
  outcomes of the traversals of the levels below, which the search reads too; relative to
  them Theorem 5(a) (every answer is in the model) and 5(b) (every atom of the model is the
  answer of a path to a success leaf) hold as stated. What the round had to say explicitly:
  - (p-agg) asks that the tuple variables be pairwise distinct, as §1.4 does.
  - A typed goal's binders are no longer pairwise distinct: after an aggregate, the
    continuation may bind a tuple variable's name again, because (p-agg) puts it in scope
    only inside the atom. The lemma that said so (`PTyped.bv_nodup`) is replaced by what
    still holds and what its one user needed (`Goal.ExApart`).
  - That `agg(S)` is a value of `res(agg, τ̄)` is a standing hypothesis
    (`Program.AggTyped`, in `Program.Ok`), as (B1)–(B4) are for built-ins; a program
    without aggregates satisfies it.
  - Lemma 7 is stated for eligibility as v0.11 had it, with positive clauses; v0.12's
    eligibility comes with the strata.
  The perfect model of a stratified program, the bridge from the outcomes of the levels
  below to it (with the divergent nodes of v0.12's Theorem 5(b), R32, R34), Lemma 7 for
  v0.12's eligibility and Theorem 4 restated come next. `lake build` 106 jobs, no warning;
  5213 constants (2424 theorems), only the three standard axioms; about 28,400 lines.

### Added (0.2.41)

- **S-NOT and S-AGG in the Lean search** (register D4, step 2 of its plan, first part). The
  search relation `SStep`, the tree's `HChild` and with them the traversal have the two
  rules of §3.4 with their three cases each: a negated call is dropped when the traversal of
  its atom yields an answer, goes on when it is exhausted without one, and steps to itself
  when it is infinite; an aggregate becomes the equation `t = agg(S)` when the traversal is
  exhausted and `agg(S)` is defined, is dropped when it is not, and steps to itself when the
  traversal is infinite. The rules are defined level by level (§3.4), which Lean expresses as
  the specification does for built-ins: the outcome of a traversal of the level below is a
  parameter of the program (`Program.negates`, `Program.collects`, and `Program.aggregate`
  for `agg(S)`), and a hypothesis, which comes with the model by strata, will say that it is
  that traversal. The rules read it at the predicate with its instance erased (a traversal
  does not depend on the instance, Lemma 10(d)) and, for an aggregate, at the atom with its
  tuple variables numbered by position, so that renaming the variables of a stack renames
  its step (`canonAtom_ren`). That `agg(S)` is a value is a premise of S-AGG. Every earlier
  theorem holds with the new rules, with no hypothesis added: Lemma 5(b) and (e1), 5(e3),
  Lemma 6(a) (both rules read one outcome, so two steps of a branch take one case),
  Lemma 10(d), the renaming of the traversal, Theorem 5 on the tree. R31 and R33 (§4.5)
  are checked: where the traversal below is infinite, every stack the search reaches is
  the first one. `lake build` 106 jobs, no warning; 5125 constants (2396 theorems), only the
  three standard axioms. Next: the typing rules (p-not) and (p-agg), then derivations
  relative to the strata below.

### Added (0.2.40)

- **The Lean goals of specification v0.12** (register D4, step 1 of its plan; the owner put
  D4 into 0.3.0 on 2026-12-16). `Goal` has a negated call `neg p ū G` and an aggregate
  `agg k d zs p ū G` (§1.4), with `AggKind` (`count`, `sum`, `min`, `max`); the tuple
  variables `zs` are binders with their types, bound in the atom only (`Subst.eraseL`), as
  v0.12 has it against its proposal (item 9(b)). Every function on goals has its two cases
  (variables, free and bound variables, substitution, instances, renaming, threading,
  closedness, the calls and terms of a goal, erasure), and every lemma about them is proved
  for the new goals too (39 lemmas in 14 modules, with 7 new helper lemmas; 17 modules
  changed in all). The plan expected the earlier theorems to
  need a hypothesis that their goals are positive (`Goal.Positive`, defined); none does, since
  neither the typing of v0.11 nor the derivations of the least model have a rule for the new
  goals, so those theorems hold of them without one. `RegressionV12` checks that a
  substitution leaves an aggregate's tuple variables alone and replaces its destination and
  group variables. The development: 52 modules, about 27,000 lines; `lake build` 106 jobs,
  no warning; the axiom scan finds 5037 constants (2379 theorems), with only `propext`,
  `Classical.choice` and `Quot.sound`. Built on a second Mac (studio1, 32 cores) in 12 s from
  scratch, which the owner offered for D4. Next (step 2): the typing rules (p-not), (p-agg)
  and the search rules S-NOT, S-AGG with R31–R34, then derivations relative to the strata
  below.

### Added (0.2.39)

- **Relation instances are kept while their sets are alive** (register C21; decided for
  0.3.0 by the owner on 2026-12-16). What `relations.rs` computes for an instance `p[V̄]`,
  and the store the bulk engine uploads for it, are kept while some task holds a set that
  asked for it, and released, before the next instance is computed, once none does. Both
  use `streamlog_delta::Kept`: its key holds copies of the sets, and each instance weak
  references to the tasks' own sets, so keeping an instance does not keep its sets alive. A
  task's store starts afresh at a tail call, so a service that moves on to a new set lets go
  of the old one, and a set equal to a released one is computed again when it is asked:
  what is kept is a cache, and no answer depends on it. `tests/service.rs` runs the
  reachability service through 32 different sets of links, one question each, and finds at
  most two instances kept, by the engine and by `relations.rs`; `tests/device.rs` holds a
  set, asks twice (computed once), lets it go (released) and asks an equal set (computed
  again). Three faults injected into the release (nothing released, held sets released too,
  the key keeping its set alive) fail the device test, and the first and last the service
  test; releasing too eagerly only costs a computation. The ROADMAP's "kept while the sets
  are alive" holds now; the example and the bulk-queries skill no longer say that a
  long-running service grows.

### Added (0.2.38)

- **Specification v0.12.1**, which its author issued on 2026-12-16, is
  `spec/foundation_specification.md`, copied verbatim. It accepts the three errata the
  implementation reported against v0.12 (`spec/ERRATA.md`, E2 to E4, now *corrected in
  v0.12.1*): (p-agg) has the premise that the atom grounds every tuple variable, with the
  new case N56 (a tuple variable that does not occur in the atom: *reject*); N18 is a
  control (*accept*), the one verdict that changes; and the cases N46, N53, G28 and G30 use
  names that are no constants of `node`, with the binders of G22–G33 listed. The checker
  and the machines needed no change: they already followed all three. The conformance
  files follow the corrected text: `static/N56.sl` is new, and the comments of N18, N46 and
  N53, the fixture's `dbl` (now `dbl(x, n)`) and G30 no longer depart from the
  specification. `streamlog conform` runs 336 cases on the parallel runtime and 326 on the
  reference machine, 0 failed.

### Changed (0.2.38)

- `streamlog --version` names specification v0.12.1. It kept naming v0.11 while the
  machines ran only part of v0.12; since `0.2.32` every machine and device runs all of it.

### Added (0.2.37)

- **The reachability service** (`examples/knowledge/reachability.kl1`), the last of the
  programs W5 names: a service whose links arrive and go as inputs (`add`, `drop`) while it
  answers questions (`ask`). One task holds the links as a set value and replaces it as
  they change (ROADMAP, *Decided*, item 7: no store shared by all tasks); each question is
  an `@gpu all` over the set it was given, a relation argument of `link` (specification
  v0.12), so a later change cannot alter an answer already given. Its trace was worked out
  by hand; `streamlog test` holds both machines to it (16 runs), and so it runs with
  `--device` metal, opencl and cores. Every set the service was asked about stays computed
  for the rest of the run, which the example says: a long-running service grows until the
  runtime releases them.
- The bulk-queries skill teaches the idiom, *Knowledge that changes*, with a shorter service
  as a tested program, and no longer says that sets, `member` and arithmetic are outside the
  eligible fragment, or that counts can be taken only of a result.

### Added (0.2.36)

- **W5, slice 4e, last step: aggregates and integer built-ins evaluated on the device**
  (ROADMAP, *Decided*, item 34; register C23 closed). The rules of the bulk engine
  (`datalog::Rules`) take two new kinds of atom: an aggregate, `n = op{z̄ | q(ū)}`
  (`Atom::aggregate`, `count`, `sum`, `min`, `max`), and a computation, `int::add(a, b, c)`
  and its four kin (`computed_of`). On the device an aggregate is the rows of `q` that fit
  its atom, as distinct (group, tuple) rows, reduced per group (`reduce`); a count and a sum
  give 0 to the groups of the rows so far that no row has (`difference`), and the value
  joins the rows so far on the group or is compared with a bound variable or a constant. A
  computation is `arith` on the rows so far: a row that divides by zero goes, and the result
  is a new column or is compared. The definition (`naive`) evaluates both on terms, with
  the built-ins and the aggregate functions of `streamlog-core`; an aggregate reads its
  relation complete, so it counts in the strata as a negated atom does. The parallel
  runtime translates aggregates and the five integer built-ins into these rules
  (`tabled::rules`), so `@gpu all` over them runs on the device; only the predicates that
  make other values (rationals, strings, sets, a sum of rationals, a negated built-in with
  an output) are still computed on the CPU at load and read as tables. `streamlog plan`
  shows an aggregate as `reduce per x1 over distinct tuples, 0 where no row matches, then
  join` and a computation as `x3 computed per row (arith; …)`. A count, a sum or a result
  outside 32 bits sends the evaluation to the CPU, with the diagnostic `--device` gives.
  On the Apple M4 Max, `conform` (335 cases) and `device check` pass on cpu, host, cores,
  Metal, OpenCL and xpu, G25–G30 now with their aggregates on the device; the authorization
  and triangles examples give their traces on Metal and OpenCL, their counts reduced
  there. The device checks' random rule sets compute values and aggregate in a predicate
  that no rule reads (half of the all-`int` ones), and `tests/datalog.rs` works every kind
  by hand (empty groups, a constant that no row has, the empty tuple, constant and bound
  results, a division by zero, a sum that does not fit, an aggregate over its own
  component refused). Six faults injected into the new evaluation (empty groups not given
  0 or given 1, a division by zero keeping its row, a constant result not compared,
  aggregates not strict in the strata, `min` translated as `max`) each fail at least one
  test. CUDA did not run this version (x1 and ds0 down until the evening).

### Added (0.2.35)

- **W5, slice 4e, third step: the primitive `arith`** (ROADMAP, *Decided*, item 34;
  `docs/device-abi.md`). For every row of a table, one of `int::add`, `int::sub`,
  `int::mul`, `int::div` and `int::mod` on two numbers, each operand a column of type `int`
  or a number. The quotient and the remainder round towards negative infinity, as the
  built-ins do (B12, B13). It returns the results and a flag per row: 0 on a row that
  divides by zero, which has no result, as the built-in has no completion (B11), so the
  engine drops it; 1 on every other row. A result outside −2³¹ … 2³¹ − 2 is an error: such
  a result exists (integers have any size, *Decided*, item 2), so the row is neither
  wrapped nor dropped, and the CPU computes it. The design note had flagged overflow and
  division by zero alike; only the division by zero drops a row. `cpu` and `cores` compute
  in 64 bits; the GPUs run a new kernel, `sl_arith`, one index per row, and find the rows
  that overflow with `filter` and `scan`. The device checks draw an `arith` in every round,
  over small numbers with zeros and negative ones, and large ones, so that some results do
  not fit; `tests/device.rs` works the five operations by hand, the edges included
  (−2³¹ / −1, −2³¹ − 1, (2³¹ − 2) + 1, 65,536²). Four faults of the faulty device (a
  quotient rounded towards zero, the operands swapped, an overflowing row dropped, a
  division by zero kept) are caught only by the new checks, and three faults in the C text
  of the kernel (the rounding inverted, no overflow check, the kinds of the operands
  swapped) fail `streamlog device check` on Metal and OpenCL in their first rounds. CUDA
  has not compiled `sl_arith` yet (x1 and ds0 down). Nothing evaluates computed built-ins
  with it yet: that is the next step, with the aggregates.

### Added (0.2.34)

- **W5, slice 4e, second step: the primitive `reduce`** (ROADMAP, *Decided*, item 34;
  `docs/device-abi.md`). It groups the rows of a table by its first `keys` columns (a group
  is a run of rows with equal keys) and gives one row per group: the keys, then the count of
  its rows, the sum of the numbers in a column of type `int`, or the least or the greatest
  element of a column. A count or a sum is written as a number (*typed columns*); one that
  does not fit in −2³¹ … 2³¹ − 2 is an error, never a wrapped value, and the engine then
  evaluates on the CPU. On the `cpu` device it is the plain loop; on `cores` the groups are
  found in one pass and aggregated on every core; on the GPUs it is `unique` on the key
  columns, `scan`, `compact` and a new kernel, `sl_reduce`, one index per group, which adds
  a sum in 64 bits (the preludes name `i64`), with its Rust twin for `host`. The device
  checks draw a `reduce` in every round, with sums near zero and large ones of one sign or
  both, so that many do not fit; `tests/device.rs` works the four aggregates by hand.
  Five faults of the faulty device (a count one too many, a sum without the offset, the
  least for the greatest, counts one too few, an overflow not reported) are caught only by
  the new checks, and three faults in the C text of the kernel (the last group one row
  short, the sum without the offset, the greatest inverted) fail `streamlog device check`
  on Metal and OpenCL in their first rounds. `streamlog device check` passes on cpu, host,
  cores, Metal, OpenCL and xpu (Apple M4 Max); CUDA has not compiled `sl_reduce` yet (x1
  and ds0 down until the evening). Nothing evaluates aggregates with it yet: that is the
  next step, with `arith`.

### Added (0.2.33)

- **W5, slice 4e, first step: typed `int` columns** (ROADMAP, *Decided*, item 34). In the
  evaluation of `ext(p)` on a device (`datalog.rs`), a column whose type is `int` in its
  predicate's signature holds the number itself, `n + 2³¹`, instead of its rank in the
  dictionary: the order of the elements is the order of the numbers, so every primitive
  works on them unchanged, and a number made during the evaluation will need no rank
  (the ground for `reduce` and `arith`, which follow). `Rules::types` carries the column
  types; the parallel runtime fills it from the signatures. Columns of every other type,
  `rat` and type parameters among them, keep their ranks; a rule in which a variable stands
  in an `int` column and in one of another type is evaluated on the CPU. The numbers from
  −2³¹ to 2³¹ − 2 fit; a table or a rule head with a number outside them sends the
  evaluation to the CPU, with the diagnostic `--device` already gives for a failed
  evaluation, and the result is the same; such a number in a body atom matches no row,
  and a test against it is decided at once. No primitive changed, and every device check
  passes as before; 30% of the device checks' random rule sets now have every column of
  type `int`, with the least and the greatest number that fit among their constants.
  `tests/datalog.rs` works a case by hand (negative numbers, the extremes, an anti-join,
  tests against a number outside the codes, the refusals), and `tests/cli.rs` runs a table
  with 2³¹ − 1 on `cpu` and `cores`. Seven faults injected into the coding (no offset,
  numbers decoded as ranks, constants of `int` columns coded as ranks, a test against a
  number outside the codes inverted, `NONE` taken as a number, the column types not passed,
  a variable of two kinds not refused) each fail at least one of these tests.

### Added (0.2.32)

- **W5, fourth slice, last part: relation arguments under `@gpu all`.** A predicate with
  relation positions, or one that reaches such a predicate, has no extension at load: a
  request on it names an instance `p[V̄]`, the predicate at the sets the query passes
  (§3.6). When a batch first asks for an instance, its rows are computed on the CPU by
  `relations.rs` (which keeps them, as for `tabled all`) and uploaded as a store of its own,
  coded by a dictionary of its own: a request reads one relation, so codes need to be ranks
  only within it, and the device contract is unchanged. The request is renumbered to the
  instance's columns (`Request::at_instance`), and the requests of a batch on one store form
  its plans, so two instances in one shared batch are one evaluation on one device (G32).
  The instances are kept by the engine as well (register C21). The interface is the trait
  `streamlog_delta::Instances`, which `streamlog_pim::relations::Relations` implements; the
  engines take it (`ColumnEngine::with_instances`, `RowEngine::with_instances`). The
  parallel runtime no longer refuses such a program: `streamlog conform` runs all 335 cases
  on the parallel runtime, on cpu, rows, host, cores, Metal, OpenCL and xpu (Apple M4 Max),
  0 failed, and no case is listed as not yet run. The generated v0.12 programs run their
  queries at set values under `@gpu all` too: 300 of the 1,200 `@gpu all` runs of the
  differential test, and 149 of 521 programs on every device. `tests/device.rs` holds
  instances made by hand (constants that no extension at load has, an instance without
  rows, one without a column of its own, a second batch that computes none). Six faults
  injected into the new path (constants coded or decoded with the dictionary of the load,
  instances kept by predicate alone, variables or the projection not renumbered, the
  relation argument dropped) fail these tests. Verified on the Mac only: the Linux and
  Windows machines were down, so CUDA did not run this version (CI ran the CPU devices
  on Linux, macOS and Windows).

### Changed (0.2.32)

- `streamlog_devices::engine` and `xpu_engine` take the instances as an argument:
  `engine(name, &code.extensions(), code.instances())` (`docs/syntax.md`, the embedding
  skill and its example `host.rs`).
- `streamlog plan` still shows the evaluation at load only; for a query over relation
  positions it says that their extensions are computed on the CPU when a query asks.

### Removed (0.2.32)

- `streamlog_check::gpu_query_with_relation_positions` and `needs_v012_beyond_negation`,
  which served the refusal and are used no longer.

### Added (0.2.31)

- The generated v0.12 programs have a predicate with a relation position, `r0 : +set(n) ×
  −n`, whose clauses read the set with `member`, join it with a table, pass it on through
  recursion and negate `member` of it, and two queries of it at set values, the empty set
  among them (§5.1, item 16). The differential test runs them under `tabled all`, `all`,
  `once` and `if` on both machines and in the controlled harness: 300 of its 1,200 runs of
  `tabled all` are at set values (register C22 closed). Faults injected into
  `relations.rs` (the relation parameters of a clause left unbound; the negated `member`
  inverted) fail this test and `tests/relations.rs`.

### Added (0.2.30)

- The generator of v0.12 programs (`streamlog_gen::eligible_v012`) writes `sum` too, over a
  table of weights (`w : −n × −int`): for one node, or over all rows with the node in the
  tuple, so equal weights of different nodes are summed apart (§5.1, item 14). The
  differential test draws 25 sums in its 150 programs; both machines and every device agree
  on all of them (register C22: `sum` done; relation positions remain).

### Fixed (0.2.30)

- A command whose reader closes standard output early (`streamlog run p.sl | head -1`) no
  longer panics with `failed printing to stdout: Broken pipe`: it ends quietly with status
  141, as a shell reports a process that a broken pipe ended (register C24; `tests/cli.rs`,
  which fails with status 101 without the fix).

### Added (0.2.29)

- **W5, fourth slice, second part: aggregates and computed values under `@gpu all`, the
  values computed on the CPU.** A GPU-eligible predicate whose own clauses create values
  (an aggregate, or a built-in with an output; outside recursion, by §3.6) is computed at
  load by `relations.rs`, exactly, and given to the bulk engine as a table
  (`Rules::computed`); the predicates that read it, and the queries of `@gpu all`, still run
  on the device. `streamlog plan` shows such an atom as `a table computed at load on the CPU
  (aggregates or computed values)`. The parallel runtime now refuses an `@gpu all` only
  over a predicate that reaches relation positions (`streamlog_check::
  gpu_query_with_relation_positions`), whose extension depends on the sets each query
  passes. Grouped reductions and arithmetic on the devices themselves remain (register
  C23). `conform` on the parallel runtime: 325 cases (G25–G30 under `@gpu all` now run), 10
  runs not yet made (G31, G33, G32), on every device.
- **Programs of 0.3 that this makes possible** (ROADMAP, *0.3*, *Programs that must run*):
  `examples/knowledge/authorization.kl1`, an authorization check over groups and folders
  with rules that deny (a negated call of a recursive predicate), requests as tasks whose
  `@gpu all` queries meet in batches, and a `count` per user; and
  `examples/knowledge/triangles.kl1`, the triangles of a graph counted once however they are
  derived, and per person (0 for one in none). `streamlog test examples` holds both to their
  traces on both machines.
- **Precise dispatch in the points-to analysis on public data** (register C15):
  `public-data/points-to-doop.kl1` finds the method a type declares, or else the one its
  superclass dispatches to, with a negated call, so a subclass's method hides its
  superclass's: on the Doop facts of antlr 23,779 points-to pairs and 9,659 call edges
  (before, 24,340 and 10,233, an over-approximation), the same on `cores`, `cpu` and `metal`.
- Tests: the CLI test runs `@gpu all` over `count` on both machines and checks the refusal
  of a relation position; `tests/plan.rs` shows the computed table; the v0.12 differential
  test runs all 900 generated queries under `@gpu all` (4,346 runs); the generated v0.12
  programs run on every device (369 per device). Run on 2026-12-16: `cpu`, `cores`,
  `opencl`, `cuda` on an RTX 4090 under Linux, `metal` and `opencl` on the M4 Max.

### Added (0.2.28)

- **W5, fourth slice, first part: negated calls on the bulk engine.** A rule of
  `streamlog_delta::datalog` may have negated atoms (`Atom::negated`): their variables are
  bound by the atoms before them, their relations lie in components below, and they keep
  the rows so far whose values match no row. On a device a negated atom is an anti-join
  made of the existing primitives (its rows sorted and made distinct, then `difference` on
  the key columns), so no device needed a new kernel and `docs/device-abi.md` changed only
  in its description of `ext(p)`. A negated test becomes the inverse test. The definition,
  `naive`, evaluates the strata one after the other (`datalog::strata`); a rule that
  negates a predicate of its own component is refused. The parallel runtime now evaluates
  `@gpu all` over a predicate whose only addition of v0.12 is negated calls
  (`streamlog_check::needs_v012_beyond_negation`; `gpu_query_beyond_negation` finds the
  queries still refused), computes such predicates at load like the others, and `plan`
  shows a negated call as an anti-join. `conform` on the parallel runtime: 319 cases (G22,
  G23 and G24 under `@gpu all` now run), 16 runs not yet made, on every device.
- Tests: `device check` draws negated atoms into its random rules (292 in the 600 rule sets
  of `tests/datalog.rs`), so every device's check compares its anti-joins with the
  definition; `tests/datalog.rs` has worked cases (a recursive predicate negated, repeated
  variables, ground negated atoms, a constant no table has) and the refusals;
  `tests/differential.rs` runs the generated v0.12 queries under `@gpu all` too (787 of
  4,233 runs); `streamlog-devices/tests/programs.rs` runs generated v0.12 programs with
  negated calls on every device; `tests/plan.rs` shows the anti-join and the inverse test.
  Faults injected on 2026-12-16 (the anti-join keeping every row; the negation of `naive`
  inverted) fail `device check` on every device, and the first also G22–G24. Run on
  2026-12-16: `cpu`, `cores`, `opencl` and `cuda` on an RTX 4090 under Linux, `metal` and
  `opencl` on the M4 Max (`device check`, `conform` with 319 cases, the generated programs);
  not on the two RTX 5090 under Windows.

### Added (0.2.27)

- **`streamlog explain` of specification v0.12** (register C20, first part). A derivation
  may pass negated calls, shown as leaves (`¬dst(a)`, `no row of dst`), and aggregates,
  shown with their value and, below, the rows their tuples come from, each derived in turn
  (`count{y | path(a, y)} = 3`, `aggregate over 3 rows of path`); the same in `--json` and
  in the workspace server's tool `explain`. The reference machine computes the stages by
  components (`streamlog_psi::ext::stages_within`), counting each component's stages on
  from where those below it ended, so a positive premise always has a lower stage and the
  derivation shown is still the one of least stage, first clause, least premises.
  `streamlog plan` still refuses such predicates: it shows the bulk engine's evaluation,
  which comes with W5 slice 4.
- Tests: `tests/explain.rs` (`root`, `fan`, `last` of a graph: exact trees, JSON, no
  answer); `tests/mcp.rs` (a KL1 program with `not` and `count` through the server's
  `check`, `query`, `explain`, and `run` on both machines, whose `tabled all` reads both);
  `streamlog-psi/tests/properties.rs` (on generated v0.12 programs, the atoms with stages are
  exactly the extensions by components, and every atom has a derivation whose positive
  premises have lower stages, whose negated calls have no row and whose aggregates range
  over rows with lower stages: 1,347 steps at the default 150 programs). Faults injected
  (stages not counted on across components; the absent check inverted) fail the property
  and the explain tests.

### Added (0.2.26)

- **W5, third slice, second part: the parallel runtime runs `tabled all` over the
  predicates that only v0.12 makes eligible.** Their extensions are computed when a query
  first asks for them, at the values of the query's relation positions (R-TAB-ALL at
  `in(ū)`, §3.6), by an evaluator of its own (`crates/streamlog-pim/src/relations.rs`): the
  relation instances the query reaches, their strongly connected components in an order of
  use, each by semi-naive iteration, with negated calls and aggregates reading the
  components below. Every instance computed is kept for the rest of the run, so a later
  query of it, or of an instance that uses it, reads it. `@gpu all` over such a predicate
  is still refused (W5, slice 4).
- `conform` on the parallel runtime runs the eleven cases of G22–G33 with `tabled all` and
  G32's four scripts with it: 316 cases, and 19 runs with `@gpu all` not yet made.
- `crates/streamlog-pim/tests/relations.rs`: the evaluator gives the extensions of the
  reference machine's naive iteration (`streamlog_psi::ext::ext_at`) for eighteen relation
  instances of the v0.12 fixture and of the test's own predicates (a component of two
  instances, aggregates and negated calls over a recursive instance with a relation
  argument), and kept instances serve later queries.
- **Generated programs with negated calls and aggregates** (register C19):
  `streamlog_gen::eligible_v012` writes stratified programs of the fragment v0.12 makes
  eligible (derived predicates in strata; `¬p(…)` over the tables and the strata below,
  and in predicates outside recursion `count`, `min` and `max` too, since only those create
  values, §3.6). `tests/differential.rs` runs each of their queries under `tabled all`,
  `all`, `once` and `if` on both machines and in the controlled harness, and compares
  `ext(p)` of every predicate as `relations.rs` computes it with the reference's: at the
  default 150 programs, 3,446 runs, 900 of them with `tabled all`, 452 ending in
  `err(fail)`, over 191 negated calls and 118 aggregates. `eligible` draws exactly the
  programs it drew before. Faults injected into `relations.rs` on 2026-12-16 (one round of
  the semi-naive iteration only, the negated call inverted, the components in reverse
  order) fail both this test and `tests/relations.rs`; counting a tuple twice (a list for
  the set) fails neither and is equivalent: rule (p-agg) makes the group ground, so
  distinct rows give distinct tuples.
- The reference machine takes the number of sub-steps one step of S-NOT or S-AGG may take
  (`Machine::with_sub_steps`, default 100,000): it changes no label and no outcome, only
  how many self-loops a sub-search takes and how much work one step may do. The
  differential tests give it 8, so their step budget bounds a left-recursive sub-search
  that never ends; with 100,000 one step of one grew the goal deep enough to overflow a
  test thread's stack (`streamlog ref run` ends such a program at the memory limit, status
  5, as specified).

### Added (0.2.25)

- **W5, third slice, first part: the parallel runtime runs negated calls and
  aggregates.** The pure engine searches the call of a negated call, or the atom of an
  aggregate, in the task's own store, above a choice point that marks where that search
  began: an answer of a negated call cuts the search away and fails the branch, an answer
  of an aggregate's atom adds its tuple, and when backtracking reaches the mark the negated
  call holds, or the aggregate takes its value over the set of tuples and the branch goes
  on (S-NOT, S-AGG). The search pauses inside like anywhere else, so one that never ends
  keeps its task searching while the others go on, as on the reference machine.
  Or-parallel search hands over only alternatives outside these searches. `streamlog run`
  and `query` and the embedding API (`Machine`) run such programs; a `tabled all`
  or `@gpu all` over a predicate that only v0.12 makes eligible was still refused (the
  first is run since 0.2.26), and so are `explain` and `plan` of one.
- `conform` on the parallel runtime runs B28–B34 and the ten cases of G22–G33 with `all`:
  301 cases, and 34 runs with `tabled all` and `@gpu all` not yet made.
- `crates/streamlog-pim/tests/negation.rs`: the answers of eleven queries with negated
  calls and aggregates are those of the reference traversal, in order, with one step, three
  and many per turn; long searches of both span thousands of turns; a negated call whose
  search never ends leaves its task searching while another task sends; and on 4 and 16
  workers, with turns of one step, no part of a search inside a negated call or an
  aggregate is handed over, while parts of the search around them are.

### Changed (0.2.25)

- The value of an aggregate is computed by one function, `AggKind::apply` in
  `streamlog-core`, which both machines call.

### Added (0.2.24)

- **W5, second slice: the reference machine runs v0.12.** S-NOT and S-AGG (§3.4): a
  negated call is decided by the reference traversal of its call, at its first answer or
  when it is exhausted, and an aggregate by the whole traversal of its atom, over the set of
  tuples its answers give (`count`, `sum` exact over `int` and `rat`, `min` and `max` in the
  canonical order). One step of the machine runs at most 100,000 steps of that traversal;
  until it decides, the step is the rule's self-loop, the traversal is carried to the next
  step, and other tasks go on, so a negated call whose search never ends leaves its task
  searching for ever, as the rule says. `tabled all` and `@gpu all` read `ext(p)(V̄)` (§3.6):
  the relation instances reached from the query, their components in order, each to its
  fixpoint, negated calls and aggregates read in the components below; a relation argument
  is the set value the query passes. `streamlog ref run` and `ref explore` run such
  programs; `run`, `query` (which asks the pure engine of the parallel runtime), `explain`
  and `plan` refuse them, with a message.
- **The cases of v0.12 in `conformance/`**: B28–B34 (`controls/cases-v012.txt`,
  `fixtures/controls-v012.sl`) and G22–G33 (`bulk/cases-v012.txt`, `bulk/G32.sl`,
  `fixtures/bulk-v012.sl`). `conform --machine psi` runs them, 325 cases in all;
  `conform` on the parallel runtime lists the 51 runs it does not make yet and passes its 284.
- The evaluation by components agrees with the extension of v0.11 on every generated
  eligible program (`lemma_7_ext_is_the_least_fixpoint`).

### Changed (0.2.24)

- Erratum E4 also covers G30, whose variable `c` is a constant of `node`; the case renames
  it `k`, and G28 collects `w` in place of `m`, which G27 uses at another type.

### Added (0.2.23)

- **Specification v0.12** in `spec/foundation_specification.md`, copied from its author's
  text: negated calls `¬p(ū)` and aggregates `(t = agg{z̄:τ̄ | p(ū)})` with `count`, `sum`,
  `min` and `max` in pure clauses, stratification by groups, the perfect model, a wider
  GPU-eligible fragment (*flat* predicates: relation parameters `+set(ρ)`, computing
  built-ins outside recursion, negation and aggregates), and the cases N43–N55.
- **W5, first slice: syntax and checker.** Both syntaxes read and print negated calls
  (`¬item(x)`, in ASCII and KL1 `not item(X)`) and aggregates (`(n = count{y:node |
  move(x, y)})`, KL1 `N = count{Y | move(X, Y)}`, where the KL1 front end infers the types
  of the tuple variables from the atom). `not` and the four aggregate words are not
  reserved. The checker applies (p-not), (p-agg) with `res`, stratification over the groups
  of the dependency graph, in which a negated call and the atom of an aggregate are negative
  uses, and the flat fragment of §3.6 for `tabled all` and `@gpu all`. The cases N43–N55
  are in `conformance/static/` (19 files). The machines and the bulk engine do not run
  any of it yet: a program with a negated call or an aggregate, or a `tabled all` / `@gpu
  all` whose predicate is eligible only by v0.12, is refused when it is loaded, with a
  message that says so. The next slices give them the reference machine, the parallel
  runtime, the bulk engine and the proofs.
- **Errata E2–E4** (`spec/ERRATA.md`), reported to the author. E2: (p-agg) as written
  admits a tuple variable that does not occur in the atom, and then the set an aggregate
  ranges over is not that of the answers; the checker asks, as the text after the rule
  says, that the atom bind every tuple variable. E3: N18 keeps the verdict of v0.11,
  *reject*, although by §3.6 of v0.12 its predicate is flat, like `cost` of N53; the
  checker follows §3.6 and accepts it, and `N18.sl` says so. E4: N46 and N53 use `d` and
  `c`, constants of `node`, as variables; the files call them `k`.

### Changed (0.2.23)

- GPU eligibility is the flat fragment of v0.12 (§3.6), which contains the fragment of
  v0.11, so nothing accepted before is rejected; the messages are new. A predicate that is
  eligible only by v0.12 still runs under `all`, `once` and `if` as before; a `tabled all`
  or `@gpu all` on it is refused when the program is loaded, and `explain` and `plan`
  refuse it too.
- The notation case `O11-ineligible` divided by the constant 2 in the query of an `@gpu
  all`; v0.12 allows that outside recursion, so it now divides by a variable that only an
  input could supply, which v0.12 still rejects.

### Added (0.2.22)

- `streamlog ref run --steps` writes the number of steps the run took to standard error at its
  end; that number is the step limit the run needs under the same schedule.
- `% validate: off` in a test file turns off the check of configuration typing in its
  reference runs, as `--no-validate` does for every file. Both were asked for in the skills
  evaluation of 0.2 (`docs/evaluations/0.2.md`).

### Added (0.2.21)

- **Theorem 4(b) with its outcome labels.** If the depth-first search terminates, the `all`
  side and the bulk side halt alike: never `✓`, since the designated task is there, and `δ`
  on one side exactly when on the other once the search has finished, because a set value of
  what one side collected lets the other move (`theorem4_b_halt_forth`,
  `theorem4_b_halt_back`). So they have the same completed traces, outcome labels included
  (`theorem4_b_completed`): `S_all ≈ₜᵣ S_tab` as the theorem states. Register D14 closed.
  4,934 constants scanned, only the three standard axioms.

### Added (0.2.20)

- **Theorem 4 complete in Lean.** (a) over states (`Theorem4`): two states that differ only
  in the keyword of one task, `tabled all` or `@gpu all`, have the same transitions into the
  same or again such states, and halt alike, a strong bisimulation. (b) as the weak
  bisimulation of the sketch (`Theorem4Bisim`): a step of the `all` side is a silent step of
  its search or is matched by the same step of the bulk side; a step of the bulk side is
  matched by the rest of a finite search and the same step; so the two have the same traces
  (`theorem4_b_traces`). (c): if the search diverges, the `all` task stays at its query
  forever, the state never halts, and every trace of it is a trace of `tabled all`
  (`theorem4_c`), proved without adding the auxiliary task `Ω` to the syntax. Not yet: the
  outcome labels `✓` and `δ` in the trace equivalence of (b). `lake build` 104 jobs; 4,925
  constants scanned, only the three standard axioms.

### Added (0.2.19)

- **Theorem 5 complete in Lean.** (c) for an infinite tree (`Leftmost`): the tree has a
  leftmost infinite branch (König's step: a node with an infinite subtree has a child with
  one, the least is taken), the traversal never ends, it reaches every node of the branch
  with exactly the success leaves to its left yielded, and it never yields a leaf to the
  right. (d) at the level of tasks (`Consumers`): the search configurations of `all(t :
  p(ū))` are exactly those of the traversal with the answers projected, so it ends iff the
  tree is finite and then holds `{ tη | η ∈ Ans(p(ū)) }`; `once` and `if` follow the
  traversal up to its first answer and answer `no` iff the tree is finite without a success
  leaf. (e): a search step reads neither the store, the mailboxes nor other tasks, another
  task never changes a searching one, and its steps are the same in every state. (f): for a
  larger world, the model holds the same atoms of the smaller one (`theorem5_f`).
  `lake build` 102 jobs; a scan of 4,879 constants finds only the three standard axioms.

### Added (0.2.18)

- **Points-to analysis on facts Doop generates** (`public-data/points-to-doop.kl1`): a
  context-insensitive analysis with its call graph built on the fly, on the facts of the
  classes of antlr 2.7.2 (DaCapo 2006): 18 relations, 111,000 rows, 24,340 points-to pairs
  and 10,233 call edges in one second on `cores`. Doop publishes no facts, so they were
  generated with Doop (UPL 1.0) for this, with a JDK and Gradle installed for the purpose and
  removed afterwards, as the owner asked (2026-12-15); `public-data/README.md` documents
  every step, with the versions and checksums, and `public-data/doop-to-tsv.sh` turns Doop's
  facts into the program's tables. The facts are not committed.
- **Vulnerable Rust packages** (`public-data/vulnerable-rust.kl1`): RustSec's advisories
  (CC0 1.0, a few CC-BY-4.0) against the `Cargo.lock` of ripgrep 13.0.0, versions compared
  as (major, minor, patch) with the order tests: three advisories reach it (`regex` 1.5.4,
  `thread_local` 1.1.3, `serde_json` 1.0.64). `sh public-data/fetch.sh rust` fetches both at
  pinned versions; `public-data/rust-to-tsv.py` converts them.
- `tests/public_data.rs` holds both to their results where the data is present.

### Added (0.2.17)

- **Public data**, decided by the owner on 2026-12-15 (each licence read from its source
  first):
  - `examples/knowledge/rdfs-foaf.kl1`: the RDFS closure of the FOAF vocabulary 0.99 (CC BY
    1.0, committed as `examples/knowledge/data/foaf.tsv` with `NOTICE.md`), with three
    statements about people, and what it entails about them.
  - `public-data/`: `fetch.sh` fetches the schema.org vocabulary, release 30.1 (CC BY-SA
    3.0, so not committed), checks its SHA-256 and converts it into `public-data/cache/`,
    ignored by git; `rdfs-schemaorg.kl1` computes its RDFS closure (3,151 sub-class pairs;
    the closure of its 11,469 triples takes 5 ms on `cores`). `tests/public_data.rs` runs it
    where the data has been fetched and says so where it has not.
  - `examples/knowledge/tools/triples.py`: RDF (N-Triples, plain RDF/XML) to tab-separated
    triples, Python standard library only.
- `examples/knowledge/rdfs-rules.kl1`: the RDFS rules in a file of their own, included by
  both RDFS programs.

### Added (0.2.16)

- **The first programs of 0.3** (`examples/knowledge/`, with their data in
  `examples/knowledge/data/`): a points-to analysis after Andersen (two mutually recursive
  relations), the RDFS closure of a graph of triples, which products a package with an
  advisory reaches (its dependency graph in JSON Lines), and a chart parser for a
  left-recursive grammar in Chomsky normal form, whose sentence has two parses. Positive
  rules over tables read from files, evaluated bottom-up; the data sets are small and
  written by hand, so that the results can be checked by eye. Each holds to its
  `% events:` line on both machines (`streamlog test examples`), and `streamlog explain`
  prints the chart parser's parse tree with every word at its line of the sentence's file.
- `tests/examples.rs` counts the programs of subdirectories too, and checks the parse tree.

### Added (0.2.15)

- **The workspace server's tool `explain`**: the answers of a query explained as
  `streamlog explain` does, the trees as text and data with the number of answers in all,
  bounded by a `budget` of derived atoms so that its result is reproducible, and
  cancellable between the iterations of `T_p`.
- **Why there is no answer**: `streamlog explain` (on standard error) and the tool say, in
  one line, which atom of the query matches no row, or that each atom matches rows on its
  own and no values satisfy them all together.
- `streamlog_psi::ext::stages_within` (a budget of work and a stop), and the core of
  `explain` shared by the command and the tool.

### Added (0.2.14)

- **`streamlog plan <file> <query> [--device <name>]`** (docs/syntax.md, *Plans*): how the
  bulk engine evaluates `ext(p)` for a query of GPU-eligible predicates, and what it did:
  the components in the order of evaluation, each rule as the engine sees it with its steps
  (scan, join on which variables, selections by constants and repeated variables, tests,
  which atoms read the new rows from round 2), and every round with the rows each
  predicate gained, the inferences and the time. The same on every device but for the
  times. The owner's decision Q6 (2026-12-15).
- **`run --bulk-report`**: the same report for the evaluation of `ext(p)` at load, on
  standard error.
- `streamlog_delta::datalog::Evaluation::components` (`ComponentReport`, `RoundReport`):
  what each component did, round by round, on every device; evaluations compare equal
  without their reports. `streamlog_pim::tabled::rules_with_origins`.
- `tests/plan.rs`: the plan and rounds of a query, the same on three devices, the report
  of a run, the statuses.

### Added (0.2.13)

- **`streamlog explain <file> <query>`** (docs/syntax.md, *Explanations*): why each answer
  of a query over GPU-eligible predicates holds, as one derivation in `ext(p)`, drawn as a
  tree with each clause and table row located by file and line (a row read from a file at
  its line there, a test marked `built-in`). The derivation is the same on every run and
  device: of least stage (a shortest proof), then the first clause, then the least premises
  in `≺` (the owner's decision Q5, 2026-12-15). An atom shown before is shown as
  `(as above)`. `--answers <n>`, `--json` (one line per answer); `no` with status 1; a query
  over other predicates is refused with the reason, status 64 (Q7).
- `streamlog_psi::ext::stages` and `derivations`: the stage of every atom of the fixpoint
  and one step per atom, from a work list, so deep derivations need no deep stack.
- `tests/explain.rs`: the trees, the places, tests, repeated atoms, JSON, the statuses.

### Added (0.2.12)

- **Sets written to files** (docs/syntax.md, *Sets written to files*): `streamlog run` and
  `ref run` take `--write <channel>=<file>`, and the values sent on the channel go to the
  file instead of the line `c!v`; `<channel>=-` writes the rows to standard output.
  - Formats by the extension or `--format`: a set of rows as tab-separated text, JSON
    Lines or a JSON array of rows, in the order `≺`, each cell as a table file reads it,
    so a written file reads back as the same table; a `.json` file holds any value
    (constructors as `{"f": [args]}`, sets and lists as arrays). The channel's type is
    checked against the format before the run (status 64).
  - Each value replaces the file (written beside it and renamed over it); `--append`
    keeps every value. `--encoding` writes UTF-16 or UTF-32 with a byte order mark,
    UTF-8 without; `--crlf` ends lines with CR LF.
  - Rationals exactly: as the decimal when it is finite (`12.5`), else `n/d` (`"n/d"` in
    JSON). `--decimals <channel>=<n>` writes exactly `n` places, rounded half to even,
    only when asked (Q13 and Q14 of the tools proposal, 2026-12-15).
  - A file that cannot be written ends the command with status 73, the tool's.
- `streamlog_syntax::write` (`shape`, `rows_text`, `value_json`, `number_text`) and
  `data::encode` for hosts that write values the same way.
- `tests/write.rs`: every format and encoding on both machines, read back as a table;
  replacing and appending; decimals; the statuses.

### Changed (0.2.12)

- One JSON reader: `streamlog mcp` reads its messages with the reader of table files
  (`streamlog_syntax::data`), at its own depth limit of 256, and quotes strings with the
  same function; its own reader is gone.

### Added (0.2.11)

- **Decimals in table files, read exactly** (docs/syntax.md, *Tables read from files*):
  a `rat` cell may be a decimal, `12.50`, `-0.001`, `1.5e3`, in tab-separated and JSON
  files alike, and its value is the rational it denotes (`0.1` is 1/10, so `0.1 + 0.2 =
  0.3` holds); an `int` cell may be a decimal whose value is whole (`12.0`). A JSON `rat`
  cell may also be a string holding a fraction, `"1/3"`. Exponents beyond ±10,000 are
  refused. This replaces the whole numbers that `0.2.9` read at `rat` columns of JSON
  files. The owner's answer to Q13 of the tools proposal, revised after the question of
  fixed-point decimals (2026-12-15); writing decimals comes with `--write`.

### Added (0.2.10)

- **Program sources in UTF-16 and UTF-32** (docs/syntax.md, *Lexical rules*): a source
  that starts with a byte order mark is read in its encoding (UTF-8, UTF-16LE/BE,
  UTF-32LE/BE), each file of a program by its own mark; without one it is UTF-8, as before.
  A UTF-8 file with a mark, which an editor on Windows may write, used to fail at its
  first character and now reads. Bytes that are no character stop the command with the
  line, column and byte. The owner's answer to Q11 of the tools proposal (2026-12-15);
  `--io-encoding` for standard input and output was not taken up.
- `streamlog mcp`: `define` writes a file back in the encoding it was read in, with its
  mark.
- `crates/streamlog/tests/encodings.rs`: run, ref run, query, test and fmt on a program in
  each encoding with an include in another; the messages.

### Added (0.2.9)

- **Tables read from files** (docs/syntax.md, *Tables read from files*): `table edge :
  −node × −node from "edges.tsv"`, in KL1 `:- table edge(-node, -node) from "edges.tsv".`,
  after the rows written if there are any. The path is relative to the declaring file;
  the file is read when the program is loaded, by every command, and its rows and the
  written ones are one set. Columns are `int`, `rat`, `string` or a data type without
  arguments.
  - **Formats** by the extension, or `format "…"`: tab-separated (`.tsv`, `.tab`; `#`
    lines and empty lines skipped, CR LF accepted, `\t` `\n` `\r` `\\` in strings), JSON
    (`.json`, one array of rows) and JSON Lines (`.jsonl`, `.ndjson`). The JSON reader is
    our own, with no dependency; integers of any size, surrogate pairs checked, nesting at
    most 1,000 deep. A `rat` cell of a JSON file is a whole number until the form of
    rationals in JSON is decided.
  - **Encodings** by the byte order mark (UTF-8, UTF-16LE/BE, UTF-32LE/BE), else the
    declaration's `encoding "…"`, else UTF-8; never guessed. Bytes that are no character
    are an error at the file, line, column and byte, never replaced by U+FFFD.
  - Messages about the content name the data file and the cell; `fmt` prints the
    declaration with its `from`, `format` and `encoding` in both syntaxes, and the printed
    program reads the file again.
- `crates/streamlog/tests/tables.rs`: every format and encoding gives the same table on PIM
  and on the reference machine; cells at their column types; the messages.

### Results of the proof track (0.2.8; 2026-12-15)

- **Theorem 4(b) at the level of results** (`proofs/StreamLog/Theorem4b.lean`): when the
  depth-first search for a query of a GPU-eligible predicate is exhausted, the set that
  `all` has collected is exactly the set that `tabled all` and `@gpu all` compute from
  `ext(p)`. It combines Theorem 5 on the search tree, Lemma 6(c) and Lemma 7, with two
  steps the sketch passes over made explicit: the model of an eligible predicate is the
  same at every type instance (its clauses' binders have closed types, as §1.9 gives
  them), and an answer and a row of `ext(p)` give the same element of the set. The weak
  bisimulation over executions is not mechanized yet.
- `lake build` 98 jobs, no warning; the scan of 4814 constants (2238 theorems) finds
  only `propext`, `Classical.choice` and `Quot.sound`.

### Results of the proof track (0.2.7; 2026-12-15)

- **Theorem 5 holds on the search tree of §3.4 itself**
  (`proofs/StreamLog/Theorem5Tree.lean`). Soundness and completeness were proved on paths
  with history, the form Lemma 5 works in; the tree on which Lemma 8 and Lemma 6(c) speak
  has the same paths. In a well-moded branch every variable of the history still occurs in
  the goal, so a variable fresh for the branch is fresh for its history. So every success
  leaf of the tree answers with an instance in the model, and every instance in the model
  is the answer of a success leaf.
- **Theorem 5(c) for a finite tree**: the traversal ends with the answers of all success
  leaves in order (Lemma 8), and those are exactly the query's instances in the model.
- **Theorem 4(a)** (`proofs/StreamLog/Theorem4.lean`): a task at `@gpu all` and the same
  task at `tabled all` have the same transitions and raise the same errors. It holds by
  construction, as the specification says, and validates no backend.
- `lake build` 96 jobs, no warning; the scan of 4779 constants (2220 theorems) finds
  only `propext`, `Classical.choice` and `Quot.sound`.

### Results of the proof track (0.2.6; 2026-12-15)

- **Theorem 5(b) (completeness) is proved** (`proofs/StreamLog/Completeness.lean`): for
  every atom of the least model that is an instance of a well-moded query, the search
  tree has a path to a success leaf with that atom as its answer. The proof lifts a
  ground proof to a path, as the sketch of §4.3 does, by strong induction on the size of
  the proof: an equation by its most general unifier, a local by a fresh variable, a
  call by the variant of the clause the proof used, a built-in by the completion the
  proof gives. Whether depth-first search reaches that leaf is Theorem 5(c), which is
  next.
- With 5(a), the answers of the search tree are exactly the instances of the query in
  the model, under the standing hypotheses and S-CALL taking the variants of §1.7.
- `lake build` 92 jobs, no warning; the scan of 4753 constants (2200 theorems) finds
  only `propext`, `Classical.choice` and `Quot.sound`.

### Results of the proof track (0.2.5; 2026-12-15)

- **Theorem 5(a) (soundness) is proved** (`proofs/StreamLog/Theorem5.lean`): at the
  success leaf of every path of the search tree, whether depth-first search reaches it
  or not, the answer is ground and the queried atom is in the least model, at the
  instance of the query. The ground proof trees of Lemma 5(e3), which use the clause
  variants that the search took, are shown to be derivations by the clauses as written:
  a renaming of variables is undone, names do not occur in a well-typed clause, and
  every call has the arity of its signature.
- The least model now reads a called predicate's clauses at the instance recorded at the
  call, as S-CALL does, so it is the model of §3.4 for predicates with type parameters
  too; Lemma 7 is proved again on it, with Lemma 10(a) typing a clause at an instance.
- `lake build` 90 jobs, no warning; the scan of 4669 constants (2156 theorems) finds
  only `propext`, `Classical.choice` and `Quot.sound`.

### Results of the proof track (0.2.4; 2026-12-15)

- **Lemma 7 (active-domain adequacy) is proved**, the first result of the bulk layer
  (`proofs/StreamLog/Bulk.lean`). For a predicate reachable from a GPU-eligible one, an
  atom is in the least model `M_{Cls,Δ}` exactly when it is in `lfp(T_p)`; its arguments
  are constants of the active domain, each of the type of its column; and membership does
  not depend on the world `Δ`. The proof follows the mode derivation of each clause, as
  the sketch of §4.2 does, with the types carried along.
- The least model of §3.4 and `ext(p)` of §3.6 are defined from the clauses as written
  (`LeastModel.lean`); until now the development took `ext(p)` as a parameter and had no
  model. `lfp(T_p)` is shown to be the least set closed under the instances of `T_p`, so
  its least fixpoint. The standing hypothesis `bulkTyped` (the rows of `ext(p)` are typed
  tuples of constants) follows where `ext(p)` is the one defined.
- R25 is now checked in both columns: no `p25(v)` is in the model, besides the search
  dropping the branch (`RegressionBulk.lean`). The fixture's `p21` shows that the
  eligibility hypothesis is not vacuous.
- `lake build` 88 jobs, no warning; the scan of 4598 constants (2120 theorems) finds
  only `propext`, `Classical.choice` and `Quot.sound`.

### Changed (0.2.4)

- The GitHub release `v0.2.0` has the five packages of its release run and their
  checksums attached (checked against the checksums, the macOS program naming commit
  `d80c397`).

### Measured on the M4 Max and on Linux (0.2.3; 2026-12-13)

`streamlog bench` of `0.2.2` at 826,330, 5.1 M and 20.4 M rows, each machine given to
StreamLog alone: the M4 Max from 23:11 to 23:28, the classics included; x1 from 23:12 to
23:20. README, *Speed*, now holds numbers of the current code for all three machines.

- M4 Max: top-down 9.23 M LIPS on one worker and 102.24 M on sixteen; one `all` 1.681 and
  0.191 s; `ext(path)` at 20.4 M rows in 1.388 s on `cores`, the fastest device of all
  three machines (RTX 5090 3.418 s, RTX 4090 4.076 s), Metal 8.391 s; the classics for the
  first time: the queens of twelve 37.98 s on one worker and 5.46 s on sixteen, the ring
  0.655 s, the tree of a million tasks 0.889 s on four workers, the naive reverse 3.5 M and
  4.8 M LIPS.
- Linux (RTX 4090): top-down 4.39 M LIPS on one worker and 347.24 M on 128; `ext(path)` at
  5.1 M rows 0.765 s on CUDA, 1.501 s on `cores`; batches at 5.1 M and 20.4 M rows 0.67 to
  0.87 s and 1.24 to 1.33 s. So the batches under Windows, 1.24 to 1.56 s and 7.35 to 8.32
  s with the same code, take two and six times as long on the same processor because of
  the system; why is not known yet.
- Arithmetic under Linux 1.19 M numbers a second in a machine word, under Windows 0.88 M,
  on the M4 Max 1.63 M.


### Verified (0.2.2)

- `0.2.1` on the Linux machine x1 (AMD Threadripper PRO 9985WX, NVIDIA GeForce RTX 4090,
  Ubuntu 26.04): `verify-linux.sh all` green on 2026-12-13 from 18:42 to 18:47: 285 tests;
  265 conformance cases on the parallel runtime and on `cpu`, `rows`, `host`, `cores`,
  `opencl`, `cuda` and `xpu`; `device check` on each; the generated programs on every device;
  loom. So CUDA and OpenCL pass on Linux after the change of the loader as before it. Only
  the documents change in `0.2.2`.

### Added (0.2.1)

- **The GPU devices on Windows.** `opencl` and `cuda` are built on Windows too: the
  libraries are loaded at run time by `LoadLibraryExW`, as `dlopen` loads them on Unix, still
  without a dependency or an SDK. CUDA there needs `nvcuda.dll` from the driver and the
  `nvrtc64_*.dll` of the CUDA toolkit, looked for under `CUDA_PATH` (`bin\x64`, then `bin`)
  and along the `PATH`; OpenCL needs `OpenCL.dll` from the driver. The function pointers of
  both APIs now use the calling convention of the system, as their headers declare.
- **One CUDA device per GPU.** A machine with several NVIDIA GPUs has a device for each:
  `cuda` is the first, `cuda:1`, `cuda:2`, … the others (docs/syntax.md, docs/device-abi.md,
  *Several GPUs*). Each opens once with its own context and kernels, conforms on its own, and
  is named in the batch record; `streamlog devices` lists them after `cuda`, every command
  that takes a device takes them, `streamlog bench` measures each, and `xpu` takes every one
  as a member, now also where it spreads the components of `ext(p)` over its members (that
  spread had left out CUDA).
- Tests: every CUDA GPU of the machine conforms and is a member of `xpu`; the generated
  programs run on each.

### Changed (0.2.1)

- The changelog: the entries of `0.1.1` to `0.1.35` are compressed into the section of
  `0.2.0`, as the user decided for every release; the full entries stay in the commits and
  in the changelog at the tag `v0.2.0`.
- README: *Status* is a brief of the current state, with the detail left to ROADMAP and
  CHANGELOG; *Speed* holds only the latest numbers of each machine, the M4 Max, the Linux
  machine and now the Windows machine, side by side.
- `docs/device-abi.md`: CUDA and OpenCL on the RTX 4090 passed the conformance items again on
  2026-12-13, the kernel `sl_filter` included; the table had still called that unverified.

### Verified (0.2.1)

- On Windows 11 (the machine ds0: AMD Threadripper PRO 9985WX, two NVIDIA GeForce RTX 5090,
  driver 621.01, CUDA 13.0), given to StreamLog alone: `verify-windows.ps1 all` green on
  2026-12-13 from 17:30: 285 tests; 265 conformance cases on the parallel runtime and on
  `cpu`, `rows`, `host`, `cores`, `opencl`, `cuda`, `cuda:1` and `xpu`; `device check` on
  each (`xpu` 1,200 rounds over its four members); the generated programs on every device;
  loom. On the Mac (M4 Max): `verify.sh full devices` green, 285 tests and 265 cases on every
  device there; clippy also for `x86_64-pc-windows-msvc`. CUDA and OpenCL on the RTX 4090
  under Linux ran after the push (see `0.2.2`).

### Measured on Windows (0.2.1; 2026-12-13)

On ds0 (AMD Threadripper PRO 9985WX, the processor of the Linux machine, of which a program
sees 64 threads; two NVIDIA GeForce RTX 5090; Windows 11), given to StreamLog alone, from
17:35 to 18:11; the median of five runs, three at 20.4 M rows (README, *Speed*).

- Top-down 5.34 M LIPS on one worker (Linux, 0.1.30: 4.45 M) and 119.64 M on 64; one `all`
  2.660 s on one worker and 0.234 s on 64; arithmetic 0.88 M numbers a second in a machine
  word, 0.67 M at 52 words.
- `ext(path)` at 826,330, 5.1 M and 20.4 M rows: `cpu` 0.966, 6.700 and 32.013 s; `cores`
  0.226, 1.172 and 3.968 s; `opencl` 0.334 and 0.920 s; `cuda` 0.234, 0.691 and 3.418 s;
  `cuda:1` 0.233, 0.693 and 3.554 s; `xpu` 0.226, 1.202 and 4.533 s. CUDA on the RTX 5090
  is 10 to 19 % faster than on the RTX 4090 from five million rows on, and slower at
  826,330 rows (0.234 against 0.135 s). A second GPU does not help a single closure, and
  `xpu` rates CUDA at 0.06 of `cores` and sends its work to `cores`.
- Batches (64 of 256 requests, four at a time) at 5.1 M and 20.4 M rows: 1.24 to 1.56 s
  and 7.35 to 8.32 s on every device, two and six times as long as under Linux with 0.1.3;
  not known why yet.
- The classics: the queens of twelve 67.1 s on one worker (Linux 40.7 s) and 2.6 s on 64;
  the ring 1.195 s on one worker; the tree of a million tasks 0.921 s on eight workers, its
  best; the naive reverse as under Linux (4.735 s and 2.047 s). Under Windows one worker
  takes 1.6 times as long for the queens as under Linux, though `bench`'s naive reverse
  runs faster there; the memory allocator is the first suspect.

## [0.2.0] - 2026-12-13

The second alpha release, *First programs*: the classics of the line run, written in the
language as it now is, and every fact, lemma and theorem of §4 in the scope of the proof
track is proved.

Implements StreamLog Formal Specification v0.11; `0.1.0` implemented v0.8. In between:
built-in predicates as one schema, with exact integers of any size, set values and order
tests in GPU-eligible predicates (v0.9); type parameters with the prelude `list`, `option`
and `pair`, the ascription, and the base type `rat` (v0.10, with the correction E1 of
v0.10.1 that the proofs found, `spec/ERRATA.md`); qualified names that a program declares
(v0.11). Ours, in `docs/syntax.md`: operator and list notation, patterns and clause sets,
included files and a standard library written in StreamLog. Tools: `streamlog test`,
`streamlog query`, `streamlog ref explore`, and `streamlog mcp`, a live workspace for an
assistant; guides for people who come from KL1, Prolog, actors and Datalog; grammars for
editors; a workflow that builds binaries per release; the checker and the reference machine
in the browser. The fourteen programs that 0.2 names are in `examples/`, held to their
traces on both machines; the queens, the ring, the tree of tasks and naive reverse are
timed on Linux. The proofs: typing invariant under renaming,
so Theorem 1 speaks about the identified tasks of the specification; Lemmas 5, 6, 8 and 10
complete. Every push since `0.1.3` ran continuous integration on Linux, macOS and Windows,
and since `0.1.5` a push reached `main` only when it passed.

Between the releases, each push to `main` raised the last number: `0.1.1` (committed
2026-12-09), `0.1.2` to `0.1.10` (2026-12-10), `0.1.11` to `0.1.29` (2026-12-11) and
`0.1.30` to `0.1.35` (2026-12-13). Their entries are compressed below, each item with the
versions it came in; in full they are in the changelog at the tag
[`v0.2.0`](https://github.com/bojingler/StreamLog/blob/v0.2.0/CHANGELOG.md) and in the
commits.

### Added

- **Specification v0.9** (`0.1.6`): built-in predicates as one schema (§1.8), with S-BUILTIN
  in place of S-MEMBER; exact integers of any size; set values in programs; order tests in
  GPU-eligible predicates, with the device primitive `filter`.
- **Specification v0.10 and v0.10.1** (`0.1.7` to `0.1.9`): type parameters with the prelude
  `list`, `option`, `pair` and `set::to_list`; determined instances and the ascription
  `(t : τ)`; the base type `rat` with nine built-ins; closed types in well-typed states, the
  correction of erratum E1, which the proofs found (`spec/ERRATA.md`).
- **Specification v0.11** (`0.1.12`): qualified names `ns::name` that a program declares, in
  every namespace but the twelve reserved ones.
- **Notation** (`docs/syntax.md`): operator and list notation, elaborated into the program
  of §1 (`0.1.10`); patterns in clause heads, clause sets with guards for procedures, `_`,
  and a warning for a variable used once (`0.1.13`); included files and the standard
  library `listkit`, `mapkit` and `numkit`, written in StreamLog and built into the binary
  (`0.1.14`).
- **Tools**: `streamlog test` and `streamlog ref explore` (`0.1.11`; explore fair and up to
  renaming since `0.1.16`); `streamlog query` (`0.1.15`); `streamlog mcp`, the workspace
  server for an assistant, with live runs and the reference machine step by step (`0.1.17`,
  `0.1.18`); messages of the checker at the line and column of the action (`0.1.15`,
  `0.1.23`); guides for people who come from KL1, Prolog, actors and Datalog, and grammars
  for editors (`0.1.20`); release binaries for Linux, macOS and Windows (`0.1.26`); the
  checker and the reference machine in the browser (`0.1.27`); integer arithmetic in
  `streamlog bench` (`0.1.31`).
- **Programs**: the fourteen classics that 0.2 names, in `examples/`, held to their traces on
  both machines (`0.1.11`). Generated programs with notation and rationals, and their twins
  in the KL1-flavoured syntax, held to their meaning written out (`0.1.19`, `0.1.24`).
- **Proofs** (Lean 4): typing invariant under renaming (`0.1.21`); fresh variants exist
  (`0.1.22`); Lemma 6, search determinism (`0.1.25`, `0.1.28`, `0.1.32`); the ordered search
  tree and Lemma 8 (`0.1.28`, `0.1.32`); Lemma 10 (a) and (b) for type parameters
  (`0.1.7`), (d) (`0.1.33`), (c) with R28 (`0.1.34`); Lemma 5 complete (`0.1.35`). Every
  fact, lemma and theorem of §4 in the scope of the proof track is proved, on the three
  standard axioms only (`proofs/README.md` lists the hypotheses and readings).
- **Continuous integration** on Linux, macOS and Windows (`0.1.3`), required for `main`
  (`0.1.5`), run on the branch `next` (`0.1.16`).
- **The first evaluation of the skills** (`0.2.0`, `docs/evaluations/0.2.md`): assistants
  with only the four skills and the binary wrote all fourteen classics, each with the right
  answer; what they had to guess went into the skills (the library's modes, calls in the
  middle of a body, what `--max-tasks` counts, and idioms 12 and 13).

### Changed

- The parallel runtime allocates almost nothing per inference, and terms compare without
  allocating (`0.1.2`); `cores` runs on a pool of threads started once, and `ext(p)` on a
  device turns a large result back into terms in parts, on every thread (`0.1.3`).
- For hosts: `Term::Int` holds an `Integer` (`0.1.6`); loading for the command line and the
  server goes through one module that returns its messages as data (`0.1.17`); where a
  program was written is no part of its meaning (`0.1.15`).
- `rat` is a reserved word, and the names of the prelude cannot be declared (`0.1.7`).
- The device `cuda` opens in every Unix build (`0.1.1`).
- The ROADMAP's section on 0.2 is what it delivered and what it leaves; items 13 and 14 of
  §6 are not yet placed in a release (`0.2.0`).

### Fixed

- On the parallel runtime, a list built by a clause with an output pattern cost a square of
  its length, and the naive reverse a cube (`0.1.30`).
- A long pure search with idle workers took time that grew with the square of its length
  (`0.1.11`).
- `streamlog ref explore` reported every cycle of states as a run that never ends, fair or
  not (`0.1.16`).
- A condition without variables that needs a generated predicate was refused (`0.1.19`).
- On the small runners of continuous integration, tests that expected parallel work in a
  single pass failed, and on Windows the line endings of Git hid the frontmatter of the
  skills (`0.1.4`, `0.1.5`).
- The example menu of the browser page after a reload (`0.1.29`).

### Measured

In timed runs, each with nothing else on the machine (README, *Speed*):

- On the M4 Max (`0.1.31`): top-down 9.13 M LIPS on one worker and 97.97 M on sixteen;
  `ext(path)` of 5.1 M rows in 0.346 s on `cores`; integers of 52 machine words added at
  0.72 of the rate of machine words, squared at 0.31.
- On Linux, a Threadripper PRO 9985WX with an RTX 4090 (`0.1.2`, `0.1.3`, `0.1.30`):
  top-down 4.45 M LIPS on one worker and 368 M on 128; CUDA the fastest device at every size,
  0.76 s for 5.1 M rows; the queens of twelve in 40.7 s on one worker, 3.5 s on sixteen and
  1.6 s on 128.

### Verified

- The release on a fresh clone on the M4 Max: 284 tests, also with the heavy property
  settings; 265 conformance cases on the parallel runtime and on `cpu`, `rows`, `host`,
  `cores`, `metal`, `opencl` and `xpu`, 259 on the reference machine; the device checks, the
  generated programs per device, the Lean build and the loom model check. `0.1.30` passed the
  same on Linux (CUDA and OpenCL on the RTX 4090 included) and on Windows the same day.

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
