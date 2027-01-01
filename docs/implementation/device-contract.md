# Device contract

**Status: implemented.** This document states what the bulk engine (Delta) asks of a device
and what a device must guarantee. The contract is the trait `Device` in
`crates/streamlog-delta/src/device.rs`; the `cpu` device there is the reference
implementation and the oracle for the others. The GPU devices are in
`crates/streamlog-devices`. The changelog records every change to the contract.

The specification defines what `tabled all` and `@gpu all` mean (§3.6) and how a backend is
tested (§5.1). It does not say how a backend is built. This document is this
implementation's answer for the part that runs on a device. It adds nothing to the language.

## What runs where

The backend obligation of §3.6 has four parts. The device takes part in the first three,
and never in the fourth.

| Part of the obligation | On the device | On the CPU |
| --- | --- | --- |
| 1. The table equals `ext(p)` | Joins, selections and the semi-naive iteration | Lowering clauses to rules; encoding constants |
| 2. Rows are matched by unification | Constants select; a repeated variable selects equal columns | Classifying the query arguments |
| 3. The result is a set | Projection and removal of duplicate rows | Applying the template, building the canonical set value |
| 4. The destination is unified with the set | Nothing | All of it, at the commit of the query |

```mermaid
sequenceDiagram
    box Processor
    participant T as tasks
    participant E as engine and batcher
    end
    box Device: the cores, or a GPU
    participant D as primitives
    end
    Note over E: when the program is loaded:<br/>clauses become rules,<br/>constants become codes in canonical order
    E->>D: columns of codes
    Note over D: relations, round by round:<br/>joins, products of bit matrices
    T->>E: @gpu all, from many tasks
    E->>D: one batch of queries
    Note over D: select rows, project,<br/>remove duplicates
    D->>E: columns of codes
    Note over E: codes become values again,<br/>each set is built
    E->>T: commit: each task gets its set
```

Only columns of numbers cross the line in the middle. `tabled all` doesn't cross it at the moment of the question: it is answered on the processor, from the same relations. Over sets that the query passes, 16 elements or more, it goes with the batches (since `1.0.0-beta.21`). If a device fails, the processor does its work again, and the result
is the same.

**A GPU gets joins, sorting and products of bit matrices.** The other ways through a relation, `for each value`, `row by row` and `by indices`, run on the cores of the processor whatever `--device` says; the plan calls it *on the host*. So a program whose relations go one of these ways
gains nothing from a GPU there.

A device sees numbers only. It never sees a term, a task, a future or a channel, and nothing
it does is a transition: a result has an effect only when the task's query commits (§5.1,
*Staging and commitment*). Holding results back until then is the batcher's duty, not the
device's.

## Data model

**Codes.** The constants of the relations are sorted by the canonical order `≺` (§1.2) and
numbered from zero. The number of a constant is its **code**. There is one numbering for
all types. That is enough, because only values of one column, or of two columns of one
type, are ever compared: for two constants of one type, `c ≺ c'` exactly when
`code(c) < code(c')`, so numeric order on codes *is* canonical order. Codes are unsigned
32-bit integers. The value `0xFFFFFFFF` is no code and is written `NONE`.

**Typed columns** (since 0.2.33; ROADMAP, *Decided*, item 34). In the evaluation of
`ext(p)` (`datalog.rs`), a column whose type is `int` in the signature of its predicate
holds the number `n` itself, as the element `n + 2³¹`, instead of a code: numeric order on
the elements is the order of the numbers, which is the canonical order of `int`, so every
primitive works on them as on codes, and a number needs no rank. The numbers from −2³¹ to
2³¹ − 2 have elements (`NONE` is not one); a table or a rule head with a number outside
them, and a rule in which a computation or a sum is to give one (`5000000000 = X * 1000`), is evaluated on the CPU instead, with a diagnostic. Columns of every other type,
`rat` and type parameters among them, hold codes. A variable of a rule takes the kind of
the columns it occurs in; rules in which it would take both are evaluated on the CPU. The
batches of `@gpu all` read the extensions of the load, and a relation instance that the device
computed (below), by the codes that they were computed with, their columns of numbers included:
a request's constant is coded by the kind of its column. Extensions that the CPU computed, as
rows of terms, get a dictionary of their own, and all their columns hold its codes. This is no
change to any primitive.

**Buffers.** A buffer is an array of unsigned 32-bit integers that lives on the device.
Every input and output of a primitive is a buffer or a small scalar. Lengths are below
2³². A buffer is released when the engine drops it; there is no operation for it.

**Tables.** A table of `cols` columns and `rows` rows is one buffer of `cols · rows`
elements, column after column: the element of column `j` in row `i` is at `j · rows + i`.
A range of a buffer is therefore a run of whole columns, which is how `assemble` takes
columns from tables and puts them side by side.

**The store.** For batches, the engine uploads every `ext(p)` once, as distinct rows that
ascend lexicographically by code (the order `≺` on tuples), all in one buffer, the
*store*. It keeps the first column of every relation on the host.

**Instances.** A predicate with relation positions (specification v0.12, §3.6), or one
that reaches such a predicate, has no extension at load: its extension depends on the sets
a query passes. A request on it names an instance `p[V̄]`, the predicate at the values of
its relation positions. When a batch first names an instance, its rows (the tuples at the
other positions) are computed, and are a store of their own,
with a numbering of their own: a request reads one relation, so codes need to be ranks only
within the relation it reads, and nothing on the device compares codes of two stores. The
request is renumbered to the instance's columns (the relation arguments are values, and
leave the pattern), its constants are coded by the instance's numbering, and the answer is
decoded by it. The instance's store is kept for later batches (since 0.2.32) while some
task holds a set that asked for it, and released, before the next instance is computed,
once none does (since 0.2.39): the key holds copies of the sets, and the store only weak
references to the tasks' own, so keeping it does not keep them alive. An instance is
computed once and outside the lock of what is kept: a thread that needs it meanwhile waits
for it, and one that needs another instance goes on.

**Where an instance is computed** (since 0.3.37). The engine of a device that a run names
(`--device`, `streamlog_devices::engine`) computes an instance on that device: the machine
gives it as rules (`Instances::rules`), in which every instance it uses is a predicate of
its own, the relation parameters are bound to the instance's sets and left out with their
positions, and every `member` of a set reads a table of the elements that match its
pattern (calls that ask one set by the same pattern read one table); the device evaluates
them as it evaluates `ext(p)` at load, joins, anti-joins, `reduce`, `arith` and the dense plan
included.

What it computes stays on the device: a relation of an evaluation is a table of columns with
the zeros before them, which is what a store of one relation is, so nothing is read back but
the first column, once a request has a constant there. Kept in the same way, and released
with their sets, are the instances computed on the way that another one may use: those of
predicates that a query names or that rules use at several places (a closure that three
reports read, not the arcs that the closure alone reads), and tables and predicates without
relation positions, which stay. The next instance is given those as they are
(`InstanceRules::given`, `datalog::evaluate_from`) and its rules end there. Two evaluations
number their constants differently: where they do, a relation that is given is translated by
one `gather` for each column of ranks, from the code of a constant in the one to its code in
the other. Both numberings follow the canonical order, so the rows stay ascending. A
relation that is kept has a numbering of its own, of the constants of the sets and rules it
was computed from and of no others, so it keeps no constant of a set that is gone. What no
request has asked for by name may take 2²⁷ elements (512 MiB) in all; beyond that, the
instances that were read longest ago are released, and computed again when needed. None of
this shows in an answer: what is read from a kept instance is what computing it gives.

**Only what is asked for** (since `1.0.0-beta.13`, `restrict.rs` and `demand.rs`). A question about a relation mostly names a
constant: where one node leads to. If all requests of a batch on one instance name a constant at the same argument `g`, the rules
are rewritten so that they give the rows with these constants only, where the recursion allows it. The instance's predicate `p` has
to be a component of its own, and each recursive rule does one of two things:

- It *keeps* `g`: `p(x, z) :- p(x, y), e(y, z)`. Then only the rules without recursion are restricted, by a table of the constants
  asked for.
- It *changes* `g` and passes the other arguments on, reading them nowhere else: `p(x, y) :- e(x, z), p(z, y)`. Then a new predicate
  `d(a, z)` holds what the steps lead to from a constant `a` that is asked for, `a` itself included, and `p` is read off the rules without
  recursion at each `z`. If these are the step itself, as in the closure of a graph, `d` is not needed.

Rules of both kinds go together if those that keep `g` have one atom of `p` and read the variable at `g` nowhere else. Every other
instance is computed whole, and so is everything that is computed at load.

**Through the rules above a recursion** (since `1.0.0-beta.14`). Mostly a question goes to a predicate that calls the recursive one:
`exposed(x) :- reach(x, y), sensitive(y)`. The rules of an instance are gone through from the predicate asked for downwards, and of every
recursion below it (another instance, on sets of its own) only the rows are computed that the rules above can read. Every atom of `p` outside its own rules has to say
which values it reads at one argument `g`: by a constant, or by a variable that other atoms of its rule bind, none of which depends on `p`. The rules for these
values, `p=g(y) :- sensitive(y)`, are evaluated first, and take the place of the table of constants. A constant that was asked for goes down
in the same way, as an atom more in the rules of the predicates between. Taken are

- the atoms before that of `p` which have to do with the variable, as the rule is evaluated from left to right, and the tests on them; if a computation or an aggregate
  gives the value, all atoms before;
- if none of these binds the variable, the ones after it that do, and what these alone lead to.

**One search for all values** (since `1.0.0-beta.16`). Mostly the rule does not say which of the values it was: `exposed(x)` holds of what reaches some sensitive `y`. To find the rows of
each `y` would be a search for each, and mostly they come by the same nodes. One constant stands for all values instead, `p?g(x, 0) :- p=g(y), base(x, y)`, and the rule above asks for that constant, if

- every reader of `p` has a variable at `g` that its rule needs only for atoms which have no other variable in common with the rest, neither with the head nor with the other arguments of `p`;
- these atoms are the same in all readers, or there are none: then any value will do;
- the recursive rules pass the value on from one atom of `p` and read it nowhere else.

That is one search, however many values are asked for, and it is chosen as such. An argument that is only asked to be there can be left out of a recursion: that is from Ramakrishnan, Beeri and
Krishnamurthy (1988, [*Whose work this rests on*](../credits.md#bulk-queries)).

Whatever part of a body is taken, it has every value for which the whole body holds, so no row is missing. A negated atom, and the group of an aggregate, are
asked only for values that the atoms before them bind; the variables of an aggregate's tuple range over all rows, and restrict nothing. If several arguments are
possible, the one is taken for which the tables say the fewest values. Such a part is not kept: `p?g`, as it is called, is no instance, and
another question computes a part of its own.

**When.** What is computed for constants is a store of its own, which is never taken for the instance: a request reads it if its constant is one of
those it was computed for. It goes when the sets do. The part is computed if the sets of the instance have at least 128 elements for each constant that is
asked for and not there yet; and with further questions about the same sets, as long as the parts have taken less time together than the whole
would take. The first of these numbers is an estimate from the rows and inferences that the parts had, the second one from a sample of all
constants, which the second part draws; both look at counts, so a program takes the same way on every run on a machine. If the
whole has more rows than a table may have, there are only parts. A program that asks for a few nodes of a large graph so gets answers where the
whole closure would not fit. From the second part on the tables of the sets stay on the device too, for the parts after it, unless the rules read tables of
the program that are far larger than the sets, or other instances that are there. The same account is kept for a recursion of which other rules read parts, by how many values these ask for
at most: after enough of them it is computed whole, and kept for all.

What a program asked about the last sets it mostly asks about the next (since `1.0.0-beta.14`). If two instances of a predicate in a row have needed the whole, the next one with
about as many facts, half as many to twice as many, begins with it. It is then counted what is asked of it, and if parts would have done, the one after it begins with parts again.

**From one set to the next** (since `1.0.0-beta.14`, `follow.rs`, `live.rs`). The algorithms are those of Gupta, Mumick and
Subrahmanian (1993), chosen after Motik, Nenov, Piro and Horrocks (2019); [*Whose work this rests on*](../credits.md#relations-that-follow-their-facts) has the references. Knowledge that a program adds to or takes from is one set value after the other, and each is mostly the
last one but for a few elements. From the fifth such set in a row on, the engine does not compute the instance: it holds the relations of the last set and corrects them.
This is done on the host, whatever the device is, and a batch whose requests are all answered so does not reach the device.

- *Rows of sets.* A new instance belongs to a row if each of its sets differs from that of the last instance in few elements, 8 and one more for every 64 facts, all sets together, and if the
  same ones of its sets are equal. Sets are in canonical order, so two are compared in one pass; and a large set that was made by a change of another shares with it all pieces but one or two
  (`streamlog-core`, `sets.rs`), which are passed by unseen. For each predicate four rows are held, and of each row the last sets, also if
  the program has let go of them.
- *The relations.* They are those of the rules rewritten as above, from the predicate asked for downwards; the constants asked for are one more table, which changes
  with the questions. A constant that was not asked for about the last set goes. A predicate that does not recur has with each row the number of its derivations; a row goes when
  it has none left. In a recursion, what loses a derivation is taken out with all that was derived from it, and what still has another one comes back (*delete and
  rederive*). A closure `p(k, z) :- p(k, y), step(y, z)`, in either direction, is held as what each value of `k` reaches, and only the values that a change
  concerns are searched again. Of the groups of an aggregate those are computed again that have a row more or less, and a negated atom is told the opposite.
- *The answers* (since `1.0.0-beta.16`). An answer with 256 rows or more is held as a set, up to eight of them, and the next one is made from it: its pieces are shared, but for those that a change touches. If every
  row of the relation with the constants asked for is a row of the answer, what comes into the relation and goes says what changes. Of a question for one column that names another constant each time,
  as where a node leads to, the constants of the two answers are compared as bits. An answer that differs in more than one row of sixteen is made anew. One that is the same as the last time is that very set,
  so what is asked about it next is not about a new one either.
- *When it pays.* What an evaluation took is estimated by what it read and derived, and a step of a correction counts 40 ns. To make the relations for a new row may take 8 times as long as the
  evaluation, or more for a row of more than 128 sets; the inferences of the last evaluation say how many steps it takes at least, and if these are too many it is not tried. A change may take half as long as the
  evaluation, and what the sets before have saved, up to what the making took; the questions about one set may take as long as the evaluation. What goes beyond is dropped, and the instance is computed as described above. The next
  attempt waits for eight times as many sets, unless this one has saved more than the making took, or the evaluation begins to take twice as long, as when a relation that it read is
  followed itself. The rows of a predicate share this: until the relations of one have paid, a new row waits as long, so that a program with many short rows does not pay for each of them.
  If the questions about two sets in a row were too many for parts, the whole is held. What the device does not take and the CPU computes from terms counts as a second.
- *When it does not.* What was computed before and is kept is read. A set that a program comes back to is computed, and kept as long as the program holds it. Sets with fewer than 256 facts are not
  followed, nor those too large for the memory that is left, nor instances whose rules read a table of the program with more than 16 rows for each fact (and 4,096), nor answers with more than 2¹⁶ rows, or 2²⁰ if they are held from set to set. A
  thread that finds the rows of a predicate in use does not wait, and computes its instance.
- *What is given back.* A row goes if its predicate was not asked about in 64 batches and the program does not hold the last sets any more. All rows go before a run is stopped at its memory limit
  (`Engine::spare`), and when a set comes that is large for the memory that is left.

These limits count steps and rows and measure no time, but which instance is followed can depend on which of several tasks asks first. The answers do not: they are the least model either way.
`Follow` in the engine's interface switches this off, or on for every set, which the tests use.

The engine that stands in for a device on a batch it fails takes the rows from the machine, which
computes them on the CPU (`streamlog-pim`, `relations.rs`); so does every engine for an
instance whose rules cannot be given (a value the device does not compute, a `member` of
what is no set value, a column whose type is not closed). An evaluation that fails on the
device fails the batch, as any device failure does. `run --counters` reports how many
instances were computed where, of how many only the rows with the constants asked for, how many read only a part of a
recursion below, and how many were followed from the one before.

**What memory is held** (since `1.0.0-beta.23`). A relation may have hundreds of millions of rows, so nothing is held twice or longer than somebody reads it.

- *Tables.* The rows of a file are kept by columns (`streamlog_core::Table`): a number takes eight bytes, everything else a code of four beside a list that has each constant of the column once. The lists ascend in the canonical order, so
  the engine numbers the constants of the lists and not those of the cells. Rows written in a program stay rows of terms.
- *Relations of the load.* Every relation is computed when the program is loaded. When all are there, those stay that a `tabled all` or an `@gpu all` of the program can read: the predicates that they ask, and of one with relation
  parameters all that it reaches. The others go, and no engine copies them.
- *When the host takes a component over* from the joins, the rows on the device go, and so does what the device keeps of dropped buffers for the next round.
- *The lists of a component* ([row by row](#primitives), `lists.rs`) have room for half as many numbers again as they hold, at most, and what lists have left is given back when it is a third of their store. At the end the lists that only the rounds read go before the first
  table is made, and those of each predicate before the next table; from about thirty million rows on the allocator of the GNU C library is asked to give back what was freed, since it would keep it.
- *An aggregate over a whole relation* reads the relation where it is; it has no row twice, so nothing is sorted or looked for.

## Requests

A task at `d = @gpu all(t : p(ū))` yields a **request**. The engine classifies each argument
`uⱼ` under the task's bindings:

| Argument | Pattern entry | Meaning for a row `ā` |
| --- | --- | --- |
| A constant | `Const(c)` | `aⱼ = c` |
| An unbound variable, first at column `k ≤ j` | `Var(k)` | `aⱼ = aₖ`; nothing if `k = j` |
| Anything else | `Void` | No row can match |

"Anything else" is a ground value that is not a constant, or a constructed term such as
`wrap(s)`. Rows are tuples of constants, so no row unifies with such an argument (§5.1,
cases G15 and G18).

A request also names its **projection**: the columns of the query variables that occur in
the template. Its **answer** is the set of distinct projected rows of the matching rows,
ascending. If no query variable occurs in the template, the answer is the empty row if some
row matched and nothing otherwise.

The CPU then applies the template to each row and builds the set value. Distinct projected
rows give distinct elements, but not in canonical order in general (the template
`pair(y, x)` of G14 swaps two columns), so the set is sorted again on the CPU.

A request may also say what the template makes of a row (`Request::template`, since `1.0.0-beta.16`): constructors over its columns and over values. An engine does not have to look at it. One that
still has the set of the last answer may give the next one as such (`Tuples::as_set`), and nothing is left for the task to build.

A **batch** is a list of requests, on one relation or on several. A device evaluates a batch
as a whole: the work is laid out over all (request, row) pairs at once, not request by
request. The requests on one store form the plans of that store: the requests on the
extensions computed at load, and those on each instance. A batch with requests on several
stores is still one evaluation on one device, which the batch record names (G32).

Some requests are answered without the device: a void request, a request with a constant
that has no code, and a request on a relation without rows have the empty answer. A
constant in the first argument selects a range of rows by binary search on the host, since
the first column ascends; the request then looks only at that range, and has the empty
answer if the range is empty.

## Plans

`matches` and `project` read a **plan**, the encoding of a batch:

```text
plan[0]                 R, the number of requests
plan[1 + 7r ..][..7]    the head of request r:
                          pair_start   the number of (request, row) pairs before r
                          row_start    the first row of the relation that r looks at
                          rows         how many rows it looks at
                          pattern      index in the plan of its pattern
                          arity        the number of columns of its relation
                          projection   index in the plan of its projection
                          width        the number of projected columns
pattern                 per column three elements: the offset of the column in the
                        store; a kind; a value. Kind 0: no condition. Kind 1: the row
                        has `value` in this column. Kind 2: the row has the same element
                        in this column as in the column at offset `value` of the store.
projection              per projected column its offset in the store
```

The pairs of a plan are numbered request after request, and within a request row after
row. Every request of a plan looks at one row at least. A batch with more pairs than the
engine's limit (2²⁵ by default) is evaluated as several plans. A request that looks at more rows than
that has a plan of its own, which is evaluated for one piece of the rows after another. What the pieces
found is put together: as it is if it ascends from one piece to the next, as for the first columns
of a relation, and otherwise by `sort` and `unique` once more. So the memory of a device has to hold
the relation and the steps of one piece, not those of all its rows.

The rows of a relation ascend, so what a request finds may ascend already: if its projection begins with the first
columns that hold a variable of their own, as in `p(k, Y)` and in the answer `X` of `p(X, Y)`. A plan of such requests is
evaluated without `sort`, and if all of these columns are projected, without `unique` as well.

## Primitives

A device implements the following operations. Each result is a function of the inputs: a
device has no latitude in what it returns, only in how it computes it. Every primitive
accepts the length zero.

| Primitive | Inputs | Result |
| --- | --- | --- |
| `upload`, `download` | A host array; a buffer and a length | Moves data between host and device. A device whose buffers are memory of the process may take an array that the host gives away as it is (`upload_vec`, `upload_columns`), and give a buffer away (`download_vec`); by default these are copies |
| `assemble` | Parts `(buffer, start, len)` | A new buffer: the ranges, one after the other |
| `matches` | The store, a plan | One flag per pair of the plan: 1 if the row satisfies the pattern of the request |
| `scan` | A buffer `x` of length `n` | The exclusive prefix sums `yᵢ = x₀ + … + xᵢ₋₁`, and the total, which must be below 2³² |
| `compact` | Flags, their scan and its total | The indices of the flags that are 1, ascending |
| `project` | The store, a plan, a list of pairs, a width | A table of `1 + width` columns: the request number of each pair, then the projected columns of its row, and zero beyond the width of the request |
| `gather` | A table; indices | The rows of the table at the indices |
| `sort` | A table | The permutation that sorts the rows lexicographically; equal rows keep their order |
| `unique` | A sorted table | Flags: 1 on the first row of every run of equal rows |
| `join` | Two tables of key columns | The pairs `(i, j)` of row indices whose rows are equal, ascending in `(i, j)` |
| `join_ascending` | The same; the rows of the second table ascend | The same. A device that would sort the second table need not |
| `join_most` | The same; whether the rows of the second table ascend; a number | The same, or nothing if there are more pairs than that number: a device that counts them first takes no memory for them then |
| `difference` | A table `A`; a table `B` of distinct ascending rows | Flags on `A`: 1 if the row is not a row of `B` |
| `fresh` | An ascending table; tables as `B` of `difference`, with their numbers of rows | The rows of the table, each once, that none of the others has, and their number; or that these are all its rows |
| `merge` | Two ascending tables of the same columns | The rows of both in one table, ascending; a row that is in both is there twice |
| `filter` | A table; a list of tests on the host | Flags on the table: 1 if the row passes every test |
| `reduce` | A table; the number of key columns; an aggregate; a value column | One row per run of rows with equal keys: the keys, then the count, the sum, the least or the greatest element; and the number of runs |
| `arith` | A table; an operation; two operands on the host | Per row the result of the operation on two numbers, and flags: 0 where it divides by zero |
| `product` | Two bit matrices of `n` rows and columns | Their Boolean product: row `i` holds column `j` if some `k` has `(i, k)` in the first and `(k, j)` in the second |

**`filter`** reads a list of five elements per test: the operation (0 `<`, 1 `≤`, 2 `=`,
3 `≠`) and two operands, each a kind and a value: kind 0 is the column of that number,
kind 1 is the code itself. A test holds if the left operand stands in the relation to the
right one, as numbers. Since the codes are numbered in the order `≺`, this is the order
of the constants, which is what the tests `ord::lt`, `ord::le`, `ord::eq` and `ord::ne` of
§1.8 ask (§3.6). The list stays on the host, so that every device checks it before a kernel
reads a column: a list that is not of whole tests, an unknown operation or kind, or a
column the table does not have is an error, never a flag. No tests flag every row.

**`reduce`** (since 0.2.34; ROADMAP, *Decided*, item 34) groups the rows of a table of
`cols` columns by its first `keys` columns: a group is a run of rows whose key columns
are equal, so in a table sorted by its keys a group holds every row with its keys. Its
result is a table of `keys + 1` columns, one row per group in the order of the groups:
the key columns of the group, then its aggregate, chosen by one of four numbers: 0, the
count of its rows; 1, the sum of the numbers in the value column, which is a column of
type `int` (*typed columns*: element − 2³¹); 2 and 3, the least and the greatest element
of the value column, which needs no type, since elements ascend with the values. A count
and a sum are numbers, written as elements; one outside −2³¹ … 2³¹ − 2 is an error, never a
wrapped value, and so are an unknown aggregate, more keys than columns, and a value column
the table does not have (a count reads none). No rows give no groups; no keys give one
group. The engine makes the rows of a group distinct before it counts or sums them:
`reduce` counts rows, not values.

**`arith`** (since 0.2.35; ROADMAP, *Decided*, item 34) computes, for every row of a table,
one operation on two numbers: 0 `int::add`, 1 `int::sub`, 2 `int::mul`, 3 `int::div`, 4
`int::mod`, the quotient and the remainder rounded towards negative infinity, as §1.8 has
them. Each operand is a kind and a value, as in `filter`: kind 0 a column of the table, of
type `int`, kind 1 the element of a number. The result is a column of elements, one per
row, and flags: 0 on a row that divides by zero, which has no result (the built-in has no
completion), 1 on every other row; the element of a row with flag 0 is unspecified. A result
outside −2³¹ … 2³¹ − 2 is an error, never a wrapped value and never a dropped row: the
integer exists, and the engine has the CPU compute it. An unknown operation, operands that
are not two, an unknown kind and a column the table does not have are errors too.

**`product`** (since 0.3.25; A8, `plans/0.4-w5-dense.md`) is the step of the dense plan of
`ext(p)`, where a round of a recursion over a binary relation is a product of bit matrices.
A bit matrix of `n` columns is `n` rows of `w = ⌈n/32⌉` elements; column `k` of a row is
bit `k mod 32` of its element `⌊k/32⌋`, the least significant bit first, so that its bits
read in order are the columns in the canonical order of their codes. Row `i` of the result
is the OR of the rows `k < n` of the second matrix whose bit is set in row `i` of the first.
The bits at `n` or beyond (the padding of the last element of a row) are ignored in the
first matrix and zero in the result, whatever the second matrix holds there. `n = 0` gives
an empty result; a matrix shorter than `n · w` elements is an error.
`Device::product_of_rows` is the same with some rows of the first matrix, `rows ≤ n` of them, and
gives the same rows of the product. A device that has no way of its own adds rows without bits.

**Products elsewhere** (since 0.3.26). A *multiplier* (`streamlog_delta::Multiplier`) is a
device for `product` alone, its matrices on the host; every device is one
(`Products`), and `WithProduct<D, M>` is a whole device with the primitives of `D` and the
products of `M`. The device `ane` is `cores` with the products on the Apple Neural Engine
(`crates/streamlog-devices/src/ane.rs`): a Core ML program of three operations,
`cast(greater(matmul(a, b), 0), fp16)`, written by the program as the bytes of Core ML's
model format, one per size class (`n` rounded up to 512, the matrices in the corner, zero
around them), compiled from a file in a directory of the process that is removed once the
model is loaded, and run with the compute units CPU and Neural Engine. It is exact on every
unit: the inputs are 0 and 1, a sum of terms that are not negative is positive exactly when
one term is, however it is rounded, and fp16 holds every sum of up to 16,384 ones. Core ML
does not say where a prediction ran; `MLComputePlan` says beforehand where it will, and
`Multiplier::takes` is true only for the sizes it plans on the Neural Engine (on the
development machine from 1024 on; 512 on the CPU). The device is offered on macOS 14.4 or
later (Core ML is loaded with `dlopen`, so an older system simply has no `ane`), where a
Neural Engine is among Core ML's compute devices. The private interfaces below Core ML are
not used.

**When the dense plan begins** (since `1.0.0-beta.3`). A component that has the form begins with joins.
After each round it compares: what is held times 8, plus 32 times the rows that the next joins would
derive if the pairs were spread evenly, with the elements of a matrix of its constants, `n · w`. Once
it is as much, or the relations that are multiplied have as many rows, the pairs become matrices and the
rounds go on as products, so that a closure of a graph with few arcs is not joined to its end. The
rule looks at counts only, so a program always takes the same way. With fewer than 64 constants or
more than 65,536 it stays with the joins, and also if the matrices would take more than half
of the memory left.

**A recursion that keeps an argument** (since `1.0.0-beta.5`). In `p(x, z) :- p(x, y), e(y, z)` every
recursive clause passes `x` on as it is, so no row with one `x` depends on a row with another. After the
first round such a component may be evaluated on the host for one value of `x` after the other, on all threads: the
pairs of `e` are lists, one for each `y`, the thread marks each `z` it has found, and goes from the rows
that one round added to those of the next. Nothing is sorted to find what is new, and nothing merged. The mirror keeps
`z`. Every head row is derived by itself, once for each time the joins derive it, in the same round: the rows, the rounds and the
inferences are those of the joins, and here the inferences are made, not only counted. No primitive of a device is used.
With 64 to 65,536 constants a sample decides: 64 values that have rows, spread evenly, are gone through to their end, which tells about how many
rows, inferences and rounds there will be. The time that the threads of the machine take for them is compared with that of matrices
of so many constants, which take about as long whatever is in them, and hardly less on more threads, but longer with each round
(`Choice` in `datalog.rs`; the rounds since `1.0.0-beta.13`). So the closure of a graph from which each node reaches a fifth of all others goes value by
value on 128 threads and by matrices on 16, and that of a long chain, which has as many rounds as links, value by value on both. No sample is
needed for few values: the most that they can take is less. The rule looks at counts and at the number of threads, so a program always takes the same way on
a machine. With more constants, or without memory for the matrices, the component is always evaluated value by value.

**Predicates that call each other** (since `1.0.0-beta.17`, `chains.rs`). A points-to analysis has rules like `va(x, y) :- vf(z, x), ma(z, w), vf(w, y)` over three predicates, each of which needs the others. If
all predicates of a component have two columns of one kind, and in every recursive rule the atoms are a *chain* that leads from the first argument of the head to the second, each to the next by one
variable, its rounds need no joins and no sorting. They run on the host, whatever the device is. To begin with them has a price: the constants of all that the rules read and of all rows held are numbered and put into lists.
The engine reckons with 50 ns a row, as measured when one thread did most of it; since `1.0.0-beta.24` all threads do, and it takes less. After that a round takes about as much for each new row, and next to nothing for a row that is found again. Joins take next to nothing to begin with, but time for each inference, and in each round often for all that the rules read.
So the component begins with joins, and from the second round on the engine looks at how long they take. What a round took beyond 50 ns for each new row is lost. The joins are left when half of the price is lost, or an eighth of it in one round
(`Lost` in `datalog.rs`). A recursion that finds few rows twice ends with joins therefore, above all on a graphics card, whose joins are fast, and so does a small one over a large table. The joins are also left, and the round begins again, when one of them would have
more than eight pairs for each row read or held (`join_most`), or when the device has no memory for the round. Which round that is may differ from run to run; the rows, the rounds and the inferences do not.

Time tells only afterwards that a round was not worth it, and one large round can take more memory than all that follows. So a join that would have 131,072 pairs or more, and half as many as there are rows read or held, first asks a *sample* (since `1.0.0-beta.24`,
`derived_often`). The same round is evaluated on the same device for some rows of the head only: those whose value, in the column that the atoms bind first, leaves a certain remainder when it is divided by a prime number between 7 and 2,039. All ways to these rows are in it, so it tells how many pairs lead to a
row that is not there yet. If these are more than one and a half, the joins are left. Else the join is made. The next sample is taken when four times as many rows are held. A sample that itself has too many pairs tells nothing, and the joins stay.
In the points-to analyses that we have seven to eight pairs lead to a new row in the second round. The sample computes with the codes and makes no answer, so the rows, the rounds and the inferences are the same with it. The rows of each predicate lie in lists by the first constant, and by the second one where a
chain is gone through that way; what the last round added stands at the end of each list. A round takes each rule once for each of its atoms on the component:

- *Backwards.* From the last round's rows of this atom the chain is gone back to the first argument of the head. What is found, this constant and the place where the chain goes on, is put into buckets by the constant.
- *Forwards.* Each first constant belongs to one thread. (The threads get pieces with about as much to do, not as many constants: those that have most of the rows may lie side by side.) That one marks which rows are there, unless the constant has an eighth of all pairs or
  more and keeps its marks from round to round, and goes on from every place to the end of the chain: what is not marked is new. In the middle of a chain it
  marks where it has been, since from there it would find the same again.

At the end each list is sorted once. The rows, the rounds and the rows that each adds are those of the joins, and so are the inferences: they are counted by the lengths of the lists. An atom of another component may
have constants, more columns and tests on its own variables, and a rule may ask that its two ends differ. A component with fewer than 64 constants stays with the joins, and one whose rules keep an argument goes value by value.
One that the dense plan takes goes over to the matrices before the first round with more inferences than half the words of a matrix.

**Recursions of any form** (since `1.0.0-beta.18`, `lookups.rs`). A join gives every row that a rule derives, and then the rows are sorted, made unique and compared with those that are held. In a points-to analysis with fields,

```text
pt(v, o) :- load(v, b, f), pt(b, o1), hpt(o1, f, o)       hpt(o1, f, o) :- store(b, f, w), pt(b, o1), pt(w, o)
```

a row may be derived some hundred times, and all of them stood in memory at once. What none of the ways above takes is evaluated on the host by *indices*, whatever the device is, from the round on from which it would go row by row:

- *One atom reads the new rows.* As in the joins, each rule is taken once for each of its atoms on the component; that atom goes through the rows of the last round, and the others are looked up by the columns whose values are known by then.
- *The order of the others* follows the number of rows that a look will find, estimated from how often each constant stands in each column: a constant that many rows have is also asked for often, so it counts as often as it is there. When
  one predicate has four times as many rows as at the last time, the order is chosen again. (Until `1.0.0-beta.23` all of them together had to, and the growth of a small one beside a large one went unseen.)
- *What a rule only passes on comes last.* In the first of these rules a new row of `hpt` gives `o` to the head and to nothing else. Such rows often differ in that column alone, and each would begin the same search. So the new rows that are alike in all
  other columns are taken together, the other atoms are looked up once for them, and their last values are gone through at the end.
- *The set.* A row is one number, the bits of its columns side by side, 64 of them or 128. The rows of a predicate are held by all columns but the last one, and behind each such beginning lie the values of the last: some of them in place, more in a table,
  and many as bits. The innermost loop gives head rows with the same beginning, so it looks that up once and asks for each value whether it is there. If not, the row goes into the set of the round's new rows, which
  is cut into parts with a lock each; a thread collects some hundred rows for a part before it takes the lock. So the memory follows the rows that there are, not the ways to them.

The rows, the rounds, the rows that each adds and the inferences are those of the joins. The predicates have one to four arguments, and so have those they read; atoms may be negated, have constants and repeat variables, and there may be tests. A rule with an aggregate keeps the joins, and so does a component with fewer than 64 constants.

**Rules without recursion** (since `1.0.0-beta.19`), and the first round of a recursion, are one round of the same: one atom of each rule, the one with the most variables that the head has before its last column, takes the part of the new rows, and the others are looked up.
Joins are the better way if each row is derived once or twice, and nobody knows that before. So the joins begin with a limit, a million pairs or eight for each row read, whatever is more. Only if one of them has more, a sample is evaluated by indices, which tells how often a row is derived: all rows of that atom that have one of up to 256 values, spread evenly over those that it gives to the first
place of the head that it can fill, and at most an eighth of them. (Rows that come several times agree in that place. Until `1.0.0-beta.20` the sample were 256 beginnings of rows, and with three columns it did not see that they lead to the same.) If that is four times or more, the round goes by indices, and else by joins without a limit. If the device has no memory for these, the indices do it after all. Who shares a label with whom, 3,000 nodes with 200 labels and 280 million pairs for 9 million rows, took 18 GB by joins on an M4 Max, and takes 0.8 GB.

A computation in such a rule, `c = a + b`, is an atom, too (since `1.0.0-beta.21`): of a relation with a row `(a, b, a + b)` for each value that `a` can have and each that `b` can have, as the atoms before it give them; a division by zero has no row. No recursive
clause computes a value (§3.6), so these are known when the round begins. If there are more than 1,048,576 such rows, or a result is beyond 32 bits, the joins stay: only they know which of them the rule comes to.

**Two products in a row.** A recursive clause `p(x, z) :- e(x, u), p(u, v), f(v, z)`, with `p` between two atoms as in
the same generation of a tree, adds `E · Δ · F` in a round: the first product goes to a matrix of its own, whose bits are
counted, and the second takes them. A pair of the first product that several `u` give is met once there, where
the joins meet it for each; the inferences are counted as theirs, `rows of E in column u · rows of F in row v` for each
new pair `(u, v)`.

**Ends that are to differ.** The same generation is mostly written with a test of the two ends, `x ≠ z`. The products of
such rules are added up first, and the diagonal of the sum is cleared before those of the others follow. The joins do
not count what the test refuses, so the pairs of a constant with itself that they would have met are counted from the bits
and taken off the inferences. Any other test that compares variables of two atoms keeps the joins.

**The atoms that become a matrix.** The atom beside `p`, or each of the two, may have constants, a variable twice, its columns in any order, further columns that nothing else reads, and tests
on its own variables. Its pairs `(y, z)` are selected once, when the first round is done, by the same steps as in the
joins, and sorted. A pair is held as often as the atom has rows for it: the joins derive that many rows with it, and so
many are counted as inferences, while the matrix has one bit. If there is no memory for the pairs, the component stays
with the joins.

**Products from bits.** Where the first matrix has fewer bits than elements, a product is computed
on the host: for each bit, a row of the second matrix is added to the result, or, in the second of two products in a row,
the few bits of that row. Rows without bits are
never looked at, so a round costs what it joins and what it writes, not the size of the matrix.
If the relation of the component stands first in every recursive clause, all matrices are kept with rows and
columns exchanged, so that the relation that stays the same, and mostly has few bits, stands first.
The devices get the other products (all products in the checks of a device, `Dense::Always`).

**A round row by row.** If every relation that is multiplied has few pairs, and `p` stands once in each recursive
clause, a round is not computed as products of whole matrices. For each constant, its row of all products is added
up, the diagonal cleared where the ends are to differ, the bits already known are taken out and the others added to these,
and the pairs that the next joins would meet are counted, all while the row is at hand. A row that has every bit is left out.
If the first of two products in a row has so many bits that setting those of the second one by one would take longer,
the matrix is exchanged and whole rows of it are added up.

**Where the result goes.** The rows of `p` are written on the host. They go to a device when a component that is evaluated
there reads them.

**Placement of the products.** On a single device a component's products run on that
device. `xpu` gives each product to one of its members or to `ane`, if `takes` is true at that
size (`datalog::evaluate_placed` with `Multipliers`): to the one that was the fastest so far.
Nothing is measured beforehand, for the matrices are on the host between two products, and every
round needs one, so a device can be tried with a product that is needed anyway (`pace::Trials`).
`cores` begins. Another device is tried when the others have worked 32 times as long at that size as
its first product may cost (`Multiplier::opening`: 0.06 ms for a GPU, 0.08 s for `ane`, whose
model has to be compiled), and tried again when they have worked 32 times as long as a product is
expected to take there. So a program with a few small products never asks a GPU, and the trials
on a slower device cost about 3 parts in 100. What a product takes is expected from the last three on
that device at about that size (four classes for each doubling of `n`), the least of them by its work;
each device says how its work grows with `n` and with the bits of the first matrix
(`Device::product_work`). The report of the component names the devices that computed products
(`DenseReport`, shown by `streamlog plan`).
Where there are several GPUs with CUDA, one more entry of the list is all of them at once (`Together`): each
computes its share of the rows from the whole second matrix. It is tried like the others, for the second
matrix has to go to every GPU, and small products don't pay for that.
Until `1.0.0-beta.2` the order was fixed, the GPUs first. Where a GPU begins to pay depends on the
machine and on the relation, and it moves with every improvement of either side.

The engine builds everything else from these.

**A batch** is the fixed sequence `matches`, `scan`, `compact` (the matching pairs),
`project` (their request number and projected columns), `sort`, `gather`, `unique`, `scan`,
`compact`, `gather` (the distinct rows of every request, ascending, because the request
number is the leading key). One download brings the rows of all requests back; the CPU
splits them by request. It refuses rows for a request it did not send, numbers that are no
codes, and rows that do not ascend: such a result is a device failure. The answers stay codes;
each task reads the constants of its own when it commits.

**`ext(p)` on the device** (`crates/streamlog-delta/src/datalog.rs`). The equations of a
clause are solved on the CPU, so a rule has atoms of variables and constants only. Every
table has a first column of zeros before its own columns: it makes a join on no variable a
join on the zeros (the product), gives a predicate without arguments a table, and is what
`project` puts there anyway. A rule is evaluated atom after atom. An atom selects its rows
(`matches`, `scan`, `compact`, `project`: constants and repeated variables) and is joined to
the rows so far on the variables they share (`join`, `gather`, `assemble`); columns that
nothing further needs are dropped. The rows of every relation that is held ascend, and so do its first columns, and
what is left when rows are taken out: the evaluator keeps account of that, joins such tables with `join_ascending`, and sorts none of
them again (since `1.0.0-beta.14`). A test of the rule (§3.6) is applied as soon as the
atoms that bind its variables are joined (`filter`, then `scan`, `compact`, `gather`); a
test of two constants is decided on the CPU, and a rule whose test fails is left out. The
head rows of all rules of a predicate are put
together and sorted (`sort`, `gather`), and those that come again and those that the relation
already has are left out (`fresh`): what is left is the delta of the round. The relation is
held in ascending tables that share no row, each at least 8 times as long as the next one; the delta
becomes the last of them and is merged (`merge`) with those that are not that much longer. So what is held is
not copied in every round, and the rows known are looked for in every table. At the end, or where a rule
reads the whole relation beside a delta, it is one table. From the
second round on, a rule is evaluated once for each of its atoms on a derived predicate,
with that atom reading the delta and the others the full relations. The iteration ends
when a round adds nothing. A table whose rows times columns, the zeros among them, would be
2³² − 1 or more is an error, never a wrong relation: a relation of two columns has at most
1,431,655,764 rows. A device without the memory for a table reports that its allocation
failed. Not every device can wait for that. Reaching the memory limit ends the process, so one whose
buffers are memory of the process (`cpu`, `host`, `cores`) says beforehand how many bytes new
buffers may take: what the limit leaves (`Device::room`, since `1.0.0-beta.3`). A GPU that shares the
machine's memory (`metal`, and `opencl` where the device says `CL_DEVICE_HOST_UNIFIED_MEMORY`)
hands out more than the machine has. Its buffers count against the limit while they live (since `1.0.0-beta.13`), and its `room` is
what the limit leaves, or if that is less, what it can use well (`recommendedMaxWorkingSetSize`,
`CL_DEVICE_GLOBAL_MEM_SIZE`) less the buffers it holds. A step that would make a table of more
than 2²⁶ rows and has no room for it is an error too; tables up to that size are made without asking.
After such an error the relations are evaluated without the device. Whoever writes a device
implements `room` if an allocation that does not fit would not come back as an error, and leaves
it out otherwise (`None`): then the device's own refusal is what bounds a table.

A negated atom (specification v0.12, since 0.2.28) is an anti-join, made of the primitives
above, so no device needs a kernel of its own for it: the rows of its relation that fit it
(`matches`, `scan`, `compact`, `project`), as columns of its variables, sorted and made
distinct (`sort`, `gather`, `unique`), and the rows so far whose values at those variables
are none of them (`difference` on their key columns, then `scan`, `compact`, `gather`). Its
variables are bound by the atoms before it, and its relation belongs to a component below,
complete; the rules are stratified, and a rule that negates a predicate of its own
component is refused. A negated test is the inverse test, decided like any other.

**Aggregates and computations** (v0.12, on the device since 0.2.36; ROADMAP, *Decided*,
item 34). An aggregate `n = op{z̄ | q(ū)}` reads its relation complete, from a component
below, as a negated atom does. Its rows that fit the atom, as columns of the group and the
tuple, are sorted and made distinct (`sort`, `gather`, `unique`) and reduced per group
(`reduce`); for a count and a sum, the groups of the rows so far that no row has get 0
(`difference` against the groups reduced, and a column of the element of 0); the value
then joins the rows so far on the group, or is compared with a bound variable or a constant
(`filter`). An integer built-in `int::add(a, b, c)` and its four kin are applied to the
rows so far once `a` and `b` are bound (`arith`): a row that divides by zero goes, and `c`
is a new column or is compared. Counts and sums are of type `int`, so their columns hold
numbers (*typed columns*); a count, a sum or a result outside 32 bits sends the evaluation
to the CPU. A predicate that makes values the devices do not compute (rationals, strings,
sets, a negated built-in with an output) is computed by the CPU at load, exactly, and read
by the device as a table (`Rules::computed`, since 0.2.29).

The derived predicates are evaluated by the strongly connected components of their
dependency graph, each component after the components it reads, whose relations are then
complete and read like tables. "An atom on a derived predicate" above means an atom on a
predicate of the component. Components that do not depend on each other are evaluated at
the same time, on threads of their own, through the one device; every device is `Sync`,
and a GPU device serializes its launches behind its own lock. The rounds and inferences
that an evaluation reports are summed over the components. If two components fail, the
error is the one of the component that comes first in the order of evaluation. Since the
order of a component's own rounds does not depend on the threads, neither do the counts.

## Kernels

The devices that run on a GPU share one source for their kernels
(`crates/streamlog-delta/src/kernels.rs`), written in a restricted C dialect: functions
over arrays of 32-bit unsigned integers, with loops and conditionals and no pointers other
than the buffers passed in, short arrays of a fixed length, no recursion, no floating point and no library calls. A short
prelude per API supplies the qualifiers, the index of the current element and the place of the lowest bit of an
element that is not zero. Metal,
OpenCL and CUDA all accept this subset, and each compiles the same text at run time. An API
that does not accept C ports the kernels by hand and passes the same tests.

A kernel is run once for every index of a grid. It reads a short array of parameters and
some buffers and writes one or two buffers; every element is written by one index only, so
the result does not depend on the order of the indices. An index stands for one element of the
result, or for a block of consecutive ones. An API may run whole blocks of indices, and so some above the
grid: the parameters tell every kernel where its grid ends, and it does nothing from there on. The device
`host` runs such indices as well, so that a kernel which forgets this is found without a GPU. There are nineteen: `sl_match`,
`sl_sums`, `sl_prefix`, `sl_compact`, `sl_project`, `sl_gather`, `sl_iota`,
`sl_digits`, `sl_deal`, `sl_unique`, `sl_bounds`, `sl_expand`, `sl_difference`, `sl_merge`, `sl_copy`,
`sl_filter`, `sl_reduce`, `sl_arith`, `sl_product`. The preludes also name a signed 64-bit integer,
`i64`, in which `sl_reduce` adds up a sum and `sl_arith` computes.

The algorithms built from them are data-parallel and deterministic
(`crates/streamlog-delta/src/parallel.rs`). No index waits for another and none needs atomic
operations, which the APIs do not promise alike:

- `scan` adds up blocks of 256 elements, then blocks of these sums, until one is left, and
  goes back, every block starting from what comes before it. A total of 2³² − 1 or more is an error.
- `sort` goes digit by digit (5 bits at most) from the last column to the first, each from its lowest
  bits to the highest that an element has: every block of 512 rows counts its digits, a `scan` of the
  counts says where the rows of each digit go, and every block deals its rows out in their order.
- `merge` cuts the result into blocks of 256 rows; each finds by halving how many of the rows before it
  come from the first table, and merges from there.
- `join` and `difference` search a sorted table by halving, the join followed by `scan` and an
  expansion step.

`reduce` is `unique` on the key columns, `scan` and `compact` (the first row of every group) and one
index per group that reads its rows; `arith` is one index per row, and `filter` and `scan` on its flags
(the rows that overflow, then the rows with a result); `product` is one index per element of the
result, which reads a row of the first matrix and a column of words of the second.

`fresh` takes the flags of `unique` and passes them through `sl_difference` once for each table held: a row that
is out already is not looked for again. What is left is counted once, however many tables there are.

All are written once, over a small interface that a GPU API implements (`Launcher`: allocate,
upload, download, read one element, run a list of kernels, each over its grid, and wait for all that were run). The launches of a
primitive are handed over together and run in their order, each reading what the ones before it wrote. A device may replace any
of them, as long as each primitive returns exactly what the table above says. The parameters of a kernel, six numbers at most, go with
the launch: Metal copies them into its command buffer, OpenCL and CUDA take them by value. In a buffer of their own, as
until `1.0.0-beta.13`, each needed a copy to the GPU, before which CUDA waits for the kernels under way.

**What is waited for** (since `1.0.0-beta.14`; `crates/streamlog-delta/src/queued.rs`). A round is a chain of some twenty
primitives, and to wait for each took longer than many of them do. So `metal`, `opencl` and `cuda` only start
the launches of a primitive, after those of the one before, and wait where the host reads something:
the digits that a sort has to look at, the size of a join, the number of new rows, a result. That is three times in a round of a recursion with
one join, where it was some twenty times. The evaluation itself stays on the host. To give the GPU several rounds at once, with the
sizes found there, would gain nothing on an NVIDIA GPU and less than a tenth on an Apple GPU, but for rounds
so small that `cores` is far ahead: measured by running the kernels of an evaluation again with fewer waits.

*A failure that shows late.* A kernel may then fail when its primitive has long returned, and whoever waits next may have
nothing to do with it, since several evaluations and batches share a device. So every run has a number, and a
buffer that of the last run that wrote to it. When a run fails, all that were under way at that time count
as failed; whoever reads one of their buffers, or gives one to another kernel, gets the error of the device. A relation that stays on the device
without being read is asked for first (`finished`), before it counts as computed. Some may get an error
who would have had their result: they compute it on the CPU.

*Buffers used again.* The buffers of a GPU go on a shelf when they are dropped, as those of `cores` do (below), and by the same rules.
A new one costs time in the driver, and a kernel that is the first to touch its pages takes longer. A GPU with memory of
its own may keep as much on the shelf as was needed at one time, rather than an eighth of that. If it refuses a buffer, everything on the shelf is given
back and the buffer asked for again. A buffer on the shelf may be given to a kernel although others that still read it
are under way, for the new one starts after them. The host never writes into such a buffer.

The `cores` device (`crates/streamlog-delta/src/cores.rs`) replaces all of them with
algorithms suited to a CPU, and uses no kernel. Each primitive is cut into consecutive
parts, at most one per thread and none smaller than a grain: 32,768 elements by default
that are only copied, or as many fewer as an element of the step costs more (a comparison
of two rows counts as 16 copies). A step of less than four grains is not cut.
The parts of a step run at the same time on the device's workers (the trait `Workers`):
scoped threads started for the step, unless others are given. The same pool does the host's work on several threads
(`streamlog_core::threads`), such as reading tables and the rounds of the dense plan. The device that
`streamlog-devices` opens by the name `cores` gives the pool of the process, threads
started once at its first use (`crates/streamlog-devices/src/pool.rs`): started anew for
every step, threads cost more than many steps on a machine of 128 threads. The caller of a
step wakes two of them, and each that comes wakes two more while parts are left that nobody
took, so a short step wakes few. Every element of a result is written by the part that owns
it.

The memory of buffers that were dropped is used again (since `1.0.0-beta.3`): taken from
the system each time, the pages of every large result are cleared and handed out one by
one, some 200,000 of them in a closure of five million rows. A buffer then starts with
whatever was written there before, so every step writes every element of its result, zeros
included. In a build with debug assertions, as the tests are, a new buffer is filled with a
number that is no code (`0xDEADBEEF`), so a step that leaves an element out differs from
`cpu`. What lies ready is bounded: before new memory is taken, as much is given back as
brings it, together with the buffers in use, to an eighth more than the buffers needed at
one time.

`sort` packs the columns of a row and its index into one integer, each column in as many
bits as its greatest element needs, 64 bits or 128 in all, and sorts those by a merge sort:
parts sorted side by side, then, unless they already ascend one after another, merged in
pairs, each round cut among all threads by binary search in both runs, so that every thread
writes its own piece of the merged result. Rows that do not fit into 128 bits are sorted by
comparing them. `join` sorts `b` once and finds the equal rows of `b` for each row of `a` by
binary search. `difference` and `merge` use that their tables ascend: `difference` looks for
each row of `a` in `b` from where the row before it belongs, in steps of growing width, and
`merge` cuts the result among the threads as a round of `sort` does and copies the rows of
the longer table between two rows of the shorter one as they lie.

Some primitives have a definition of their own in the trait, for a device that has
nothing better: `merge` puts the two tables together and sorts them (`assemble`, `sort`, `gather`), `join_ascending`
is `join`, `join_most` is one of the two and a look at the number, and `fresh` is `unique` and one `difference` after the other, the rows that are left gathered after each. `cpu` and `cores`
take the last two as they are.

The same kernels exist in Rust, one for one. The `host` device runs them on the calling
thread; it lets the algorithms be tested on any machine. A GPU device runs the C text, and
the conformance tests compare both with `cpu`.

`rest` is no primitive: the engine calls it when an evaluation of `ext(p)` or a batch is
done, with a result or an error. A device that keeps memory for later buffers gives it back then, but for a little
(`cores` and the GPUs: 4 MiB); the default does nothing. A multiplier is told as well (*Products elsewhere*).

## Obligations of a device

1. **Exactness.** For the same inputs, every primitive returns the same buffer contents as
   the `cpu` device, bit for bit.
2. **No hidden state.** A primitive depends on its inputs only. In particular the result of
   a request does not depend on which other requests share its batch (§5.1, cases G12 and
   G17).
3. **Failure is reported, never absorbed.** If a device cannot complete an operation (out
   of memory, device lost, a kernel that fails to build), it returns an error: from the primitive, or, if it
   finds out later, to whoever reads a buffer that is not what it should be, and from `finished`. The engine
   then evaluates the same batch on the `cpu` device and reports the device failure as a
   diagnostic. A device failure never changes a result and never fails a task: only R-GPU-FAIL
   does that (§3.6). In a conformance run the diagnostic fails the case: the answer was
   right, and the device was not the one tested.
4. **Identity.** A device has a name, which the batch record of the test mode carries
   (§5.1, *Batch record*).

## Conformance

A device is called conforming only after it has passed all of the following **on real
hardware**:

1. every primitive against the `cpu` device on generated inputs, including empty buffers,
   single elements, lengths that are not powers of two, inputs of tens of thousands of rows
   and tables with many equal rows;
2. `ext(p)` computed on the device against the definition of the least model, on generated
   rules, on the fixture of §5.1 and on generated eligible programs;
3. the cases G1 to G18, G20 and G21 of §5.1 under the controlled harness, in shared and
   in separate batches, with the batch record and its event sequence checked;
4. G19 and S7 under the machine's own scheduler;
5. generated programs of the eligible fragment against the reference machine, one query at
   a time and many at once.

How each is run:

| Items | Command | What it does |
| --- | --- | --- |
| 1, and 2 on generated rules | `streamlog device check <name>` | 300 rounds by default: every primitive against `cpu` bit for bit, whole batches against the definition of an answer, `ext(p)` of generated rules against the definition; one product at 1100 constants (where Core ML plans the Neural Engine), and a dense round every tenth round |
| 1 and 2 at the limit of the dense plan | `streamlog device check <name> --dense-max` | Also a product at 16,384 constants whose result is known in closed form (rows of the first matrix empty, one bit or all ones; the longest sums of the Neural Engine), and the dense closure of 256 cycles of 64 constants (1,048,576 rows, 8 rounds) |
| 2 on the fixture, 3, 4 | `streamlog conform --device <name>` | Every case of the specification; the device computes `ext(p)` of each program and evaluates its batches; the record must name the device, and a device failure fails the case |
| 2 and 5 on generated programs | `cargo test -p streamlog-devices` | Each generated program on every device this machine has |

The tests themselves were tested: a device with one of thirty-five injected faults fails
item 1 for every fault (`crates/streamlog-delta/tests/device.rs`). `cores` is also tested with
grains as small as one element and with 1, 2, 3, 5, 7 and 16 threads, so that every
boundary between parts is crossed, on scoped threads and on the pool; six faults put by
hand at those boundaries (a wrong base in `scan`, a wrong range in `compact`, a wrong first row in `unique` and in the
column-wise outputs, a misplaced odd run in the merge, a run of equal rows one short in
`join`) were each caught by that test.

| Device | What it is | State |
| --- | --- | --- |
| `cpu` | The reference device: every primitive in the plainest way, sequentially | The oracle |
| `host` | The GPU kernels in Rust, on the calling thread | Passes 1 to 5; a test vehicle, not a fast device |
| `cores` | The primitives on every core of the machine, with CPU algorithms and no kernels | **Conforming** on the development machine (Apple M4 Max, 16 threads, Darwin 27.2): items 1 to 5 passed on 2026-12-08, and again on 2026-12-10 with `filter`. Also on an AMD Threadripper PRO 9985WX under Linux (Ubuntu 26.04, 128 threads) and under Windows 11: items 1 to 5 passed on 2026-12-09. On all three again on 2026-12-25 with 1.0.0-beta.5, on 128 threads under Windows too, where it had 64 before 1.0.0-beta.4. The default since 1.0.0-beta.4 |
| `metal` | The kernels on an Apple GPU, through the Objective-C runtime | **Conforming** on the development machine (Apple M4 Max, Darwin 27.2): items 1 to 5 passed on 2026-12-08, and again on 2026-12-10 with the kernel `sl_filter` With `sl_product` (0.3.25), items 1 to 5 passed on 2026-12-18 on an Apple M3 Ultra (macOS 27.0), and on the M4 Max (macOS 27.3) the same day with 0.3.26, the case at 16,384 constants included; items 1 to 5 again there on 2026-12-25 with 1.0.0-beta.5 |
| `opencl` | The kernels through the OpenCL library of the system, loaded at run time (`OpenCL.dll` on Windows) | **Conforming** on the development machine (Apple M4 Max, Darwin 27.2): items 1 to 5 passed on 2026-12-08, and again on 2026-12-10 with the kernel `sl_filter`. On an NVIDIA GeForce RTX 4090 under Linux (Ubuntu 26.04, driver 620.73.04): items 1 to 5 passed on 2026-12-09, again on 2026-12-13 with `sl_filter`, and on 2026-12-16 with `sl_reduce` and `sl_arith`. On an NVIDIA GeForce RTX 5090 under Windows 11 (driver 621.01): items 1 to 5 passed on 2026-12-13, and again on 2026-12-16 with `sl_reduce` and `sl_arith`. macOS has deprecated OpenCL. With `sl_product` (0.3.25): items 1 to 5 passed on 2026-12-18 on the RTX 4090 and on the RTX 5090, and again on both and on the M4 Max on 2026-12-25 with 1.0.0-beta.5 |
| `cuda`, `cuda:1`, … | The kernels through the CUDA driver API and NVRTC, loaded at run time (`nvcuda.dll` and the toolkit's `nvrtc64_*.dll` on Windows); one device per GPU, `cuda` the first | **Conforming** on an NVIDIA GeForce RTX 4090 under Linux (Ubuntu 26.04, driver 620.73.04, NVRTC 13.5): items 1 to 5 passed on 2026-12-09, the first time it ran (it was written without the hardware, and nothing in it had to change), again on 2026-12-13 with `sl_filter`, and on 2026-12-16 with `sl_reduce` and `sl_arith`. On two NVIDIA GeForce RTX 5090 under Windows 11 (driver 621.01, NVRTC 13.0), as `cuda` and `cuda:1`: items 1 to 5 passed on 2026-12-13 on each, and again on 2026-12-16 with `sl_reduce` and `sl_arith`. With `sl_product` (0.3.25): items 1 to 5 passed on 2026-12-18 on the RTX 4090 and on both RTX 5090, as `cuda` and `cuda:1`. With relation instances computed on the device (0.3.37): items 1 to 5 passed on 2026-12-18 on the RTX 4090, and on 2026-12-25 with 1.0.0-beta.5 on it and on both RTX 5090 |
| `ane` | `cores`, with the products of the dense plan on the Apple Neural Engine through Core ML (*Products elsewhere*); macOS 14.4 or later | **Conforming** on the development machine (Apple M4 Max, 16-core Neural Engine, macOS 27.3): items 1 to 5 passed on 2026-12-18 (0.3.26), with the product at 1100 constants that Core ML plans on the Neural Engine, the case at 16,384 constants (`--dense-max`) and C14. Core ML's plan there: 512 on the CPU, 1024 to 16,384 on the Neural Engine. Items 1 to 5 again there on 2026-12-25 with 1.0.0-beta.5. At 16,384 a product took about 88 s on the Neural Engine (untimed; 22 ms at 4096), so `device check ane --dense-max` takes some 20 minutes. On an Apple M3 Ultra (32-core Neural Engine, macOS 27.0), items 1 to 5 passed on 2026-12-18 with 0.3.37; Core ML's plan there: 512 on the CPU, 1536 and 4096 on the Neural Engine. **Where the products run** is not only Core ML's plan: the Neural Engine driver's debug log (`ANEProgramProcessRequestDirect` of the process) shows the requests, about 20 a second with one in flight 40 to 48 % of the time for `exposure.kl1` at 4096 constants on the M3 Ultra, and on the M4 Max `powermetrics` shows the Neural Engine drawing 0.45 to 1.04 W during the same program. On that M3 Ultra under macOS 27.0, `powermetrics` reads 0 mW for the Neural Engine even while Apple's own models run there |
| `xpu` | A composite: `cores` and every conforming GPU of the machine, each batch, whole, on one of them; each product of the dense plan on the member, or on `ane`, that was the fastest at its size | **Conforming** on the development machine (members `cores`, `metal`, `opencl`): items 1 to 5 passed on 2026-12-08, and again on 2026-12-10 with `filter`, item 5 also with the members in turn and with a failing member. On the Linux machine (members `cores`, `opencl`, `cuda`) on 2026-12-09; on Windows with the member `cores` the same day, and with the members `cores`, `opencl`, `cuda` and `cuda:1` on 2026-12-13. On all three machines again on 2026-12-25 with 1.0.0-beta.5; since 1.0.0-beta.3 `opencl` is a member only for a GPU that no other member has. Timed on 2026-12-25 beside `cores`, the default (README, *Speed*) |

`rows` is no device: it is the definition of an answer over rows of terms, and can be
named wherever a device can, as a reference.

**`xpu`** (`crates/streamlog-devices/src/xpu.rs`) has no primitives of its own. Its members are
`cores`, `metal`, each CUDA GPU, and `opencl` if its GPU is none of those (two members on one
GPU would only wait for each other). It gives every batch, whole, to one of them, and the
components of `ext(p)`, round by round, to several.

*What work costs* (`streamlog_delta::pace`). A GPU asks a fixed price for every launch and then
takes little for each row; the cores ask nothing and take more for each row. So every member
has two curves of seconds by rows, one for the rounds of `ext(p)` and one for batches, each
measured at three sizes with straight lines between them (`xpu_rounds`, `xpu_batches`; a row
that a batch only looks at has a price of its own). They are measured once per process, and
only when there is work that could pay on a GPU: on the machines measured a curve of all
members took 0.2 to 0.5 s, and `streamlog bench --device xpu` prints it. From then on the times of
the program's own work correct the curves: per class of sizes, by the median of the last five
ratios of the time taken to the time expected. One time that is far off changes nothing, and a
member that is passed over 64 times in a row is judged as at the beginning.

*Batches.* `cores` says how much work a batch is (`Engine::work`), and up to 4,096 rows it is
its own; so is every batch that names a relation instance, which is kept where it was
computed. A larger batch goes to the member where it would be finished first. A member gets the
extensions, copied as `cores` has coded them, once the batches that it did not get would have
saved as much time there as the copy takes. A batch is never split, since the batch record names
one device per physical evaluation (§5.1), and the record names the member, never `xpu`
(`Engine::evaluate_on`). A member that fails is made up for like any device: the batch is
evaluated again on `cpu`, with a diagnostic; `xpu` gives that member no more batches.

*`ext(p)`* (`datalog::evaluate_spread`). An evaluation whose tables and rounds stay within
16,384 rows is done by `cores` alone. Otherwise each of the components that can run at the
same time begins on the member where the rows it reads would be worked through first. How large
its rounds become is not known before they are computed, so after each round it stays or goes on
at another member (`Journey`): it moves once what the other member would have saved is more than
the move costs. Between two rounds a component is its relations and their last deltas, the same
rows on every device, so rounds and inferences do not depend on the moves. The report of a
component names them (`ComponentReport::moves`). A base table is uploaded from the host, and a
relation computed on another member is downloaded from there and uploaded.

Every member is a conforming device, so no answer depends on the route; what depends on times is
where work is done. How it is tested: `device check xpu` runs item 1 on every member; `conform
--device xpu` accepts any member in the record; the generated programs run with the members in
turn and with a member that fails on every batch. `ext(p)` is compared with `cpu` on generated
rules, with fixed curves under which components move there and back between `cpu` and `cores`
and between the members of `xpu`. With a second site that reverses every download the result is
wrong in more than a quarter of 1,200 generated rule sets, so the second site does compute; given
a speed of 0.0001, the same faulty site gets no component and every result is right.

`xpu` is a device chosen when a program is run (`--device xpu`), and not a keyword such as
`@xpu all`. `@gpu` changes no result (Theorem 4(a)): it marks a query as a bulk query, and
where that query runs is decided when the program is run. A keyword `@xpu` would mean what
`@gpu` means, naming hardware in the source makes no program more portable, and a keyword
is a change to the language, which comes from the specification (§6). It becomes the
default device only if timed runs show it beating the best single device on real
programs.

The GPU APIs are foreign code, and the pool of `cores` lends the data of a step to threads
that outlive it. `crates/streamlog-devices` is the one crate of the bulk engine that
contains `unsafe` (others in the workspace are `streamlog-memory`, for its allocator, and `streamlog-signal`, for its handler); it
has no dependency outside the workspace, and a build needs no SDK or toolkit: Metal is reached through the Objective-C runtime, OpenCL and CUDA through
libraries loaded at run time, by `dlopen` on Unix and by `LoadLibraryExW` on Windows. The
CUDA device needs the driver and the run-time compiler NVRTC: on Linux `libcuda` and
`libnvrtc`; on Windows `nvcuda.dll` and the `nvrtc64_*.dll` of the CUDA toolkit, looked for
under `CUDA_PATH` (`bin\x64`, then `bin`) and then along the `PATH`. A machine without a
device says so when the device is opened.

**Several GPUs.** A machine with several NVIDIA GPUs has a CUDA device for each, in the
order of the driver: `cuda` is the first, `cuda:1`, `cuda:2`, … the others. Each is opened
once in a process, with a context and the compiled kernels of its own, and each conforms on
its own; the batch record names the GPU that evaluated a batch. `xpu` takes every one of
them as a member. OpenCL opens the first GPU of the first platform only.

## Changes since the draft

The draft of this document was written before Stage 3. What changed when it was built:

- Tables are one buffer, column after column, where the draft passed separate columns.
- There is one numbering of the constants, where the draft had one per type.
- `matches` reads a plan; the plan and its layout are part of the contract.
- `compact` returns indices, where the draft compacted columns.
- `project` is new: it gathers the projected columns of the matching pairs together with
  their request number.
- `assemble` is new: it puts ranges of buffers one after the other. The evaluation of
  `ext(p)` needs it to take columns from tables and to put tables together.
- `join` takes two tables of key columns, where the draft named columns to equate.
- There is no `free`: a buffer is released when it is dropped.
