---
name: streamlog-bulk-queries
description: Choose between once, if, all, tabled all and @gpu all in StreamLog, make predicates GPU-eligible (all-output, function-free Datalog over tables), model relations as tables and recursive rules, and run bulk queries on devices (cpu, cores, metal, opencl, cuda, xpu) with batching options. Use this skill whenever a StreamLog program queries relations, computes closures or joins, uses or should use tabled all / @gpu all, is rejected as "not GPU-eligible", diverges in an all query, or when someone asks about GPU acceleration, devices, batching or query performance in StreamLog.
---

# Bulk queries in StreamLog

**Read [references/choosing-a-form.md](references/choosing-a-form.md) before you write a recursion or a join over more than a few thousand rows**, and whenever a bulk query is slow or takes
much memory: the answers are the same in every form, but the time and the memory can differ a hundredfold.

## Pick the query form

| Form | Evaluates | Terminates | Needs |
| --- | --- | --- | --- |
| `once p(…)` | the first answer of the depth-first search | if the search reaches an answer | any pure predicate; no answer is an error |
| `if p(…) then … else …` | the first answer, or the else branch | if the search does | any pure predicate |
| `D = all(T : p(…))` | every answer, depth first | only if the whole search tree is finite | any pure predicate |
| `D = tabled all(T : p(…))` | the least fixpoint `ext(p)`, bottom up | always | `p` GPU-eligible |
| `D = @gpu all(T : p(…))` | the same as `tabled all`, in batches on a device | always | `p` GPU-eligible |

`tabled all` and `@gpu all` have the *same* meaning: `@gpu` is a placement annotation and
never changes a result. Where `all` terminates, all three `all` forms give the same set.
Which one runs is chosen in the source and never by the implementation, so choose
deliberately:

- Recursive relations (paths, ancestors, reachability, closures) → `tabled all`. Under
  `all`, left recursion or a cycle in the data makes the search infinite and the task
  never returns. Nothing is ever delivered in part.
- Many tasks issuing the same kind of query, or large relations → `@gpu all`.
- Predicates that build or match constructors, compute values inside a recursion, or have
  inputs other than relations (`+set(ρ)`) → `all`, `once` or `if`. Negated calls, aggregates
  and arithmetic outside recursion are fine under `tabled all` and `@gpu all` (*GPU
  eligibility*, below). Keep the search trees of `all` finite. `streamlog run` lets workers that have no task
  of their own search parts of a large `all`, `once` or `if` at the same time. A program needs no change
  for it: `all` gives the same set, and `once` and `if` still take the first answer of the depth-first order.
- **A set as an argument (`+set(ρ)`) → either.** The engine computes such a relation when it is asked for, on the device of the run, just what a constant in the query asks for, and corrects the last result when the set has changed a little. `tabled all` goes that way
  since `1.0.0-beta.21`, if the sets of the query have 16 elements or more; before, it computed the whole relation on one thread for each new set, and `@gpu all` was hundreds of times faster over a set of a thousand.

## GPU eligibility

A predicate `p` is GPU-eligible when

1. `p` is a table, or is declared all-output: `pred p : −τ₁ × … × −τₙ`; and
2. every clause of `p`, and of every predicate reachable from it, is function-free (only
   variables and constants: no constructors, no set values), calls no built-in except the
   tests `ord::lt`, `ord::le`, `ord::eq` and `ord::ne`, and
   every reachable predicate is a table or all-output too; and
3. `p` and every reachable predicate have closed signatures: no type parameter `α`
   (tables never have one). Constants of every base type work, `rat` included: a column
   `−rat` with rows `(1/2), (1/3)` is ordered numerically.

That is the core, plain Datalog. What follows is eligible too, and both machines and every
device run all of it. *Flat* predicates may also have

- **relation parameters**: inputs of type `+set(ρ)` for a row type `ρ`, which is a base type or
  a data type whose constructors take nothing but base types and plain constants, such as
  `pair(string, string)` or `data rule = allow(int, int)`. A clause may read one only with
  `member`, or pass it on to another call. If `ρ` is a data type with arguments, the first argument of `member` must be a
  pattern of the row, `member(pair(X, _), E)`, and not a variable for the whole row, `member(P, E)`; it may stand in recursive clauses;
- negated calls, of predicates outside the recursion, also in recursive clauses;
- arithmetic, the other computing built-ins and aggregates, in predicates that are not recursive.

`streamlog check` judges programs by the wider rule, and both machines evaluate `tabled
all` over such a predicate: `streamlog run` computes its extension when the query first
asks, at the sets passed to its relation parameters, and keeps it while some task holds
those sets, so asking again with the same sets costs nothing. `@gpu all` over such a predicate runs on every
device too: the bulk engine evaluates `¬q(…)` as an anti-join against the complete
relation of `q`; counts, least and greatest values, sums of integers and the integer
built-ins (`int::add`, `int::sub`, `int::mul`, `int::div`, `int::mod`) are computed on
the device too, while a predicate that makes rationals, strings or sets is computed on the
CPU when the program is loaded and read by the device as a table (`plan` shows each); and
a predicate with relation parameters is computed when a batch first passes its sets, on the
device that the run names (`cores` without `--device`), and kept, so many requests at the
same sets share one computation. On a device, integers hold 32 bits: a count, a sum or a result
outside −2³¹ … 2³¹ − 2 sends the computation to the CPU, with the same result. `explain` takes them all, showing a negated call as `¬p(a)`, `no
row of p`, and an aggregate with its value and the rows it ranges over; a relation argument is written in
the query as a set, `'reach({pair(1,2), pair(2,3)}, 1, Y)'`, there as in `streamlog query`. `plan` shows only what
is evaluated at load: it refuses a query over relation parameters. Under `all`,
`once` and `if` the same predicates, negated calls and aggregates included, run on both
machines.

A test keeps or drops a row by the canonical order and binds nothing, so its variables
must be bound by the calls before it. Written as an operator or as the built-in, it is
the same test:

```text
pred up : −node × −node
up(x, y) :- edge(x, y) . x < y . 0          % or ord::lt(x, y)
```

The query of a `tabled all` or `@gpu all` may filter too:
`tabled all(y : path(x, y) . y > 3)`. Such a query becomes a generated predicate
(`main_all1`; `streamlog fmt <file> --expand` shows it), whose parameters are all
outputs where that works, so it is eligible when `path` is: the bound `x` selects the
rows. `+`, `-` and `*` on values bound before the form are computed before it and are
fine (`path(n + 1, y)`). `/`, `div` and `mod` are fine on the rows themselves: `all(Y : path(X, Y), Y mod 2 == 0)` computes
`Y mod 2` for each row, on the device. On a value of the task they are refused, since the value would become an input of the generated predicate:
compute it before, `once int::div(X, 2, H), D = @gpu all(Y : path(H, Y))`. A test of a row against a value of the task, `Y > N`, is refused for the same
reason; hand the value over as a relation with one row.

Only the fragment reachable from `p` matters; constructors elsewhere in the program are
fine. The checker says which condition failed:

```text
prog.sl: main: `succ` is not GPU-eligible, as `tabled all` and `@gpu all` require: it has an input parameter that is not a relation, `+set(ρ)` for a row type `ρ`; … (gpu, §3.6)
prog.sl: main: `wp` is not GPU-eligible, as `tabled all` and `@gpu all` require: in a clause of `wp`, in the equation `x = w(z)` the term `w(z)` is not a variable or a constant (gpu, §3.6)
prog.sl: main: `n` is not GPU-eligible, as `tabled all` and `@gpu all` require: in a clause of `n`, it computes a value with `int::add`, and its group is recursive: … (gpu, §3.6)
```

How to restructure:

- **Input parameter** → make it `−` and put the constant in the query:
  `tabled all(Y : reach(zurich, Y))`. Constants in the query select rows by unification,
  and a repeated variable (`p(X, X)`) selects rows with equal components. Rows are kept in
  order, so constants in the *first* arguments find theirs by binary search, while a constant
  after a variable is compared in every row of the range: put the argument that most questions
  know first.
- **Constructor in a clause** → build the term in the *template* instead:
  `tabled all(link(X, Y) : ancestor(X, Y))`. The template is applied to each answer and may
  use any constructor.
- **Data that lives in terms** → flatten it into tables of constants, one column per field.
- **Relations defined in terms of each other** (points-to: a variable's objects need the
  objects in fields, which need the variables' objects) → write each as its own
  predicate, each calling the other; nothing more is needed. Mutually recursive predicates
  form one component, evaluated together to their least fixpoint (`plan` lists them as one
  recursive component, `fpts, pts`).
- **A row you did not expect** → `streamlog explain prog.sl 'path(a, Y)'` prints, for each
  answer, the shortest derivation: which clause, which rows (with file and line).
- **Slow or large evaluations** → first [choosing-a-form.md](references/choosing-a-form.md): which form to write for which question, with an example for
  each way in which the engine evaluates. `streamlog plan prog.sl 'path(a, Y)' [--device d]` shows
  the components, each rule's steps (scan, join on which variables, selections, tests) and
  the rows and time of every round; `run --bulk-report` prints the same for the evaluation
  at load on standard error. Atoms are evaluated in the order written: put the most
  selective atom first, and the atom on the recursive predicate after the table that
  binds its join variable. The engine has several ways to go through a recursion, takes
  one by itself, and the plan names it: `dense` (bit matrices), `for each value`, `row by row`, `by indices`, or nothing, which means joins. Joins hold every *way* to a row in memory for a round, also if the row is there already, so
  a relation of two million rows can need ten gigabytes; the others need memory for the rows only. What you write decides which of them are open to it:
  - a closure that passes one argument on, `p(x, z) :- p(x, y), e(y, z)` or its mirror, and not `p(x, y), p(y, z)`, over a large relation;
  - for relations that need each other, as in a points-to analysis, predicates with two arguments whose recursive clauses are chains;
  - otherwise at most four arguments, and no aggregate in the clause.

  Every relation without relation parameters is computed when the program is loaded, asked or not, but only what a bulk query can read stays in memory afterwards (since `1.0.0-beta.23`). So if a task needs a number or a few rows of a large relation, say so in a predicate,
  `size(N) :- N = count{X, Y | p(X, Y)}`, and ask that one, instead of asking `p` and counting the set.

  With fewer than 64 constants everything is done by joins, and it is fast enough. Where the joins find what is new quickly, the engine stays with them, and the plan shows only their steps. The page has the conditions, the versions and
  an example for each. On a Mac with Apple silicon, `--device ane` puts the products of bit matrices on the Neural Engine (Core ML), everything else on `cores`. Where a GPU pays depends on the machine and the relation; `xpu` finds out by
  itself, product by product (`streamlog bench --dense 1024,4096` measures your machine).
- **Data that lives in files** → read the table from the file: `table edge : −node × −node
  from "edges.tsv"` (`.tsv`, `.json`, `.jsonl`; UTF-8 unless a byte order mark or
  `encoding "…"` says otherwise). The rows are read at load time and the table stays
  GPU-eligible.
- **Sets, `member` or arithmetic** → a set may be a relation argument, `+set(ρ)`, read with
  `member` or passed on; arithmetic and aggregates may make values outside recursion
  (specification v0.12, above). Arithmetic inside recursion could make new values without
  end, so it is refused there; use `all`. Comparisons are fine anywhere: `x < y`, `x == y`
  or the `ord::` tests.

## Knowledge that changes

There is no store of facts that tasks share. Knowledge that changes is a set value: a task
holds it, makes a new set when a fact arrives or goes (`set::insert`, `set::diff`), and
passes the current set to the bulk query as a relation argument. Each answer is computed
for the set it was given, so a later change cannot alter an answer already given.

```kl1
% input: req?add(a,b)
% input: req?add(b,c)
% input: req?ask(a)
% input: req?drop(a,b)
% input: req?ask(a)
% input: req?stop
% events: req?add(a,b) req?add(b,c) req?ask(a) reach!{b,c} req?drop(a,b) req?ask(a) reach!{} req?stop ✓
:- data node = a | b | c.
:- data request = add(node, node) | drop(node, node) | ask(node) | stop.
:- ext req : ch(request).
:- ext reach : ch(set(node)).

:- pred link(+set(pair(node, node)), -node, -node).
link(E, X, Y) :- member(pair(X, Y), E).
link(E, X, Y) :- member(pair(X, Z), E), link(E, Z, Y).

:- proc service(+set(pair(node, node))).
service(E) :- req ? R, serve(R, E).

:- proc serve(+request, +set(pair(node, node))).
serve(add(X, Y), E) :- once set::insert(pair(X, Y), E, F), service(F).
serve(drop(X, Y), E) :- once set::insert(pair(X, Y), {}, D), once set::diff(E, D, F), service(F).
serve(ask(X), E) :- S = @gpu all(Y : link(E, X, Y)), reach ! S, service(E).
serve(stop, _).

main :- service({}).
```

The extension of `link` is computed for each set when a query first passes it, on the
device of the run (`cores` without `--device`), joins and the dense plan included. A query that names a constant, as `link(E, X, Y)`
does with `X` known, needs few of its rows, and `@gpu all` computes only these if the set has 128 elements or more for each constant asked for (below that, the whole is as fast): write the constant into the query, and do not
filter the set afterwards. That holds if every recursive clause passes the argument on as it is, or passes all *other* arguments on
and reads them nowhere else, as `link` does. It holds for a predicate that calls the recursive one too, constant or not, if another
atom of the same clause says which values it reads: `exposed(P, X) :- reach(P, X, Y), sensitive(P, Y)` computes what leads to a sensitive node, not
all of `reach`. Such an atom must not depend on the recursion itself. If the recursion is only counted, `N = count{X, Y | reach(P, X, Y)}`, all of it is needed.
With many constants at once, or many queries on the same set, the whole is computed after all. But not if the clause does not say which value it was: `Y` above stands
in `reach` and in `sensitive` and nowhere else, so all sensitive nodes are one search, whether there are five or five thousand. So put a variable into the head, or into a further atom,
only if the answer needs it: `exposed(P, X, Y) :- reach(P, X, Y), sensitive(P, Y)` is a search for each `Y`.

If the set changes a little from question to question, as in a service that learns a link at a time, the engine corrects the relations of the last set instead of computing them again, from the
fifth such set on and with 256 facts or more. Nothing has to be written for that: keep the knowledge in one set, change it with `set::insert` and `set::diff`, and pass the
new set. It pays most if a change touches little, as a link in a sparse graph does. Large answers are corrected too: ask for all rows in each round if you need them all, `@gpu all(pair(X, Y) : link(E, X, Y))`, and
pass the answer on to the next query as it is; what does not change in it costs nothing. `run --counters`
ends with how many instances were computed on the device, how many of them by the dense
plan, how many only for the constants asked for and how many from a part of a recursion below, how many were followed from the set before, and how many on the CPU. What is computed is kept while some task holds the set, so
asking again about the same links costs nothing, and released once none does (the last sets of a predicate stay a little longer), so a
service that runs long with ever new links does not grow with them. The program above is
complete; the StreamLog repository has the same service with four nodes, as
`examples/knowledge/reachability.kl1`, and a network exposure service with thousands of
hosts and rules, as `examples/knowledge/exposure.kl1`, if you have a
clone.

## Results

The result is a set value in canonical order without duplicates: distinct answers with
the same template instance count once. The destination is *unified* with the set. A
fresh variable is bound; an equal set succeeds without effect (so `all` can serve as an
equality test); any other value makes the task fail with `err(fail)`.

The query forms themselves have no aggregates: count a result with `set::card(S, N)`, or
write the aggregate in a rule (`N = count{Y | path(X, Y)}`, specification v0.12), which
the devices compute themselves. For a sum over a set you hold, turn it into a list with
`set::to_list` and add it up with `listkit::sum` (the **streamlog-programming** skill has
the idiom).

## Devices and batching

`streamlog run` collects the `@gpu all` queries of all tasks into batches and evaluates
each batch on a device. When the program is loaded, `ext(p)` of every eligible predicate
is computed on every core of the CPU (the device `cores`), or with `--device` on that
device. `tabled all` is answered at once, on the CPU, from the same `ext(p)`; over sets that the query passes it goes into the batches as well (since `1.0.0-beta.21`).
`ref run` (the reference machine) evaluates every query at its own step and has no
batches.

| Option of `run` | Meaning | Default |
| --- | --- | --- |
| `--device <name>` | where batches and `ext(p)` are evaluated | `cores` |
| `--batch <n>` | flush a batch when it has n requests | 256 |
| `--flush <ms>` or `--flush none` | flush when the oldest request has waited that long, or never by time | 1 |

A batch is also flushed whenever no task can run, so a lone query is never held back.
None of these options can change what a program does. Batching must not be observable,
and the test suites check that. So there is nothing to check in a program's output:
requests answered in one batch print exactly what they print one at a time. To see the
batches, `run --batches` lists them at the end: each batch's device, its requests by
predicate, and why it was formed (`when full`, `after the timeout`, `when the workers were
idle`); use it to tune `--batch` and `--flush`. `run --bulk-report` reports the evaluation of `ext(p)` at load, not
the batches.

`streamlog devices` lists the devices and whether this machine has them:

| Device | What it is |
| --- | --- |
| `cpu` | the reference device; every other device is tested against it |
| `cores` | the same primitives on every core of the CPU |
| `rows` | the definition itself, over rows of terms (slow; for checking) |
| `host` | the GPU kernels compiled as Rust, on the CPU |
| `metal` | Apple GPUs |
| `opencl` | OpenCL GPUs |
| `cuda`, `cuda:1`, … | NVIDIA GPUs, through the driver and its run-time compiler NVRTC, one device per GPU (`cuda` is the first); conforming on an RTX 4090 under Linux and on two RTX 5090 under Windows 11. On Windows it needs the CUDA toolkit for NVRTC (found through `CUDA_PATH`), and `opencl` needs only the driver |
| `ane` | on a Mac with Apple silicon (macOS 14.4 or later): `cores`, with the products of a dense closure on the Neural Engine through Core ML |
| `xpu` | every conforming device at once: each batch goes, whole, to the device that would finish it first, and a large `ext(p)` moves to a GPU, and back, between its rounds when that pays; the batch record names the device. It measures its devices once, in under a second, and only when there is enough work for a GPU; a small program runs on `cores` and starts as fast as there. On a machine whose best device you do not know, `xpu` is a good choice; the best single device can still be somewhat faster |

A device that this machine does not have ends the command with status 69 before the run
starts. A device that fails during the run is made up for on the CPU, with a diagnostic
on standard error, and the result is the same. So is a program whose `int` columns hold a
number outside 32 bits (−2³¹ to 2³¹ − 2 fit): the device holds `int` values as 32-bit
numbers, so `ext(p)` of such a program is computed on the CPU, with the diagnostic `the
device … did not compute the extensions`. A device counts as conforming on a
machine when `streamlog device check <name>` and `streamlog conform --device <name>` both
pass there (the `conform` command needs the StreamLog repository's conformance directory).

## Performance

- `ext(p)` is computed once, at load time, by semi-naive bottom-up evaluation. Queries
  are then matches against stored rows. A long load followed by fast queries is normal.
- Predicates whose rules do not depend on each other (different strongly connected
  components of the dependency graph) are computed at the same time at load. Relations
  that need not depend on each other load faster when their rules keep them apart.
- The default is `cores`, every core of the CPU. In the timed runs
  no other device was faster at closures by more than a few milliseconds, on any machine, from a million rows to a hundred
  million; an RTX 4090 took about as long and answered batches about 14 % sooner, an RTX 5090 up to a third. A second GPU
  does not speed up joins:
  `cuda:1` helps only where there are independent batches or components.
  `xpu` finds out where a GPU pays, by itself, for closures and batches; queries on sets that
  tasks hold (relation instances) it leaves to `cores`, so if those are large and there is an
  NVIDIA GPU, name `--device cuda` yourself. Measure your own program:
  `time streamlog run prog.kl1 --device metal` against `--device cores` and
  `--device cpu`. `streamlog bench` measures the engines on synthetic programs only.
- Many small `@gpu all` queries gain from larger batches; a single query gains nothing
  from batching.
- A single `all`, `once` or `if` search over a large tree spreads over the workers that
  have no task to run (`streamlog run --workers <n>`, default one per core). The result
  is the same as on one worker: `all` gives the same set, and `once` and `if` still take
  the depth-first first answer. This pays when a program has fewer runnable tasks than
  cores; with a task per core there is no idle worker to help. On the development machine
  one query over a tree of 1,024 leaves ran 12 times as fast on sixteen workers as on
  one, as `all` and as `once` with its answer at the last leaf.
- Begin each clause of a predicate with the equation that tells the clauses apart, on an
  input argument (`xs = nil` in one clause, `xs = cons(x, t)` in the other). The engine
  then skips clauses that cannot match and leaves no choice point behind, so a
  deterministic predicate stays cheap, and a parallel search hands over only real
  alternatives. A comparison of the inputs with each other or with a constant does the same, if no call
  comes before it: `fac(0, 1)` and `fac(N, F) :- N > 0, …` exclude each other.
- Let the recursive call be the last one, or be followed only by the equation that builds the output
  (`app(t, ys, r) . (zs = cons(x, r))`): then a recursion of any depth keeps no continuation.

## Example

```kl1
% events: out!{bob,cy,dee} links!{link(ann,bob),link(ann,cy),link(ann,dee),link(bob,cy),link(bob,dee),link(cy,dee)} ✓
:- data person = ann | bob | cy | dee.
:- data link = link(person, person).
:- ext out : ch(set(person)).
:- ext links : ch(set(link)).

:- table parent(-person, -person) = {(ann, bob), (bob, cy), (cy, dee)}.
:- pred ancestor(-person, -person).
ancestor(X, Y) :- parent(X, Y).
ancestor(X, Y) :- parent(X, Z), ancestor(Z, Y).

main :- S = @gpu all(Y : ancestor(ann, Y)), out ! S,
        L = tabled all(link(X, Y2) : ancestor(X, Y2)), links ! L.
```

Run it with `streamlog run family.kl1 --device metal` (or `opencl`) where the machine
has that device; the output is the same on every device.
