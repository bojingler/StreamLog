# Queries, explanations and plans

Three commands that ask a program instead of running it: `streamlog query` for answers, `streamlog explain` for the derivation of an answer, and `streamlog plan` for the way in
which the bulk engine computes a relation.

## Queries

`streamlog query <file> <query>` asks a program a pure query and prints its answers, as a
Prolog system answers at its prompt. The tool drives the search; the language gets no new
form.

```text
$ streamlog query family.kl1 'ancestor(ann, Y)'
Y = bob
Y = cid
Y = dot
$ streamlog query family.kl1 'listkit::split(X, Y, [1, 2])'
X = nil, Y = cons(1,cons(2,nil))
X = cons(1,nil), Y = cons(2,nil)
X = cons(1,cons(2,nil)), Y = nil
$ streamlog query family.kl1 'ancestor(cid, _)'
no
```

**What a query is.** A query is a condition, as after `once`: atoms (calls of predicates,
tables and built-ins, comparisons and equations) separated by `,` in the KL1-flavoured
syntax and by `.` in the formal one, in the syntax of the program's root file, with operator
and list notation. A full stop may end it in the KL1-flavoured syntax; in the formal one
nothing does. It has no binder, negated call or aggregate. Its variables are
found as those of a clause head are: in the KL1-flavoured syntax every capitalised
identifier, in the formal syntax every identifier that names nothing declared; each `_` is a
variable of its own that no answer shows. Their types are inferred as those of implicit
variables are ([*Implicit variables*](../language/syntax.md#implicit-variables)); where nothing fixes a type, write the variable with
an ascription, `(X : list(int))`.

The query becomes a pure clause of a generated predicate whose parameters are its variables,
all of mode `−`, and the initial process asks it in place of the program's own:

```text
pred query : −τ₁ × … × −τₙ
query(x₁, …, xₙ) :- <the query> . 0
P₀ = (∃x₁:τ₁) … (∃xₙ:τₙ) once query(x₁, …, xₙ) . 0
```

So a query is checked like any clause: it is well-typed, its instances are determined, and
it is well-moded, which here means that every answer gives each variable a ground value. A
query that leaves a variable unbound, or passes one where a predicate wants an input, is
refused with the message of the checker. The predicate is called `query`, or `query_1`, … if
the program declares that name; a query without variables gets a parameter that no answer
shows. A predicate of a library module that the program does not include is refused with
the include line that would bring it in. Messages about the query stand under the file name
`<query>`.

**Answers.** Each answer is a line, `X = cons(1,nil), Y = nil`: the values of the variables in
the order in which they first occur, in their written form (§1.2; [*Values*](host-protocol.md#values)), as a run writes them on a
channel (since 0.4.18; lists stood in list notation before). A query without variables answers `yes`. When there is no answer at all, `no`.
The answers come from the pure engine of the parallel runtime, one at a time as they are
found, in the order of the reference traversal (§3.4, Lemma 6) and as often as the
traversal yields them; the tests hold the engine to the reference machine on this. A search
without end gives its answers as it finds them and goes on.

| Option | Meaning |
| --- | --- |
| `--answers <n>` | stop after `n` answers |
| `--max-steps <n>` | stop with status 5 when the search has taken `n` steps of the engine without finding the next answer, or in all; a step is a call of a predicate, or the return to an alternative left behind (since `1.0.0-beta.6`; each equation was one before, so a search gets further with the same number) |

Status: 0 if there was an answer, 1 if there was none, 5 at the step limit, 65 if the
program or the query is refused, 66 if the file cannot be read.

**At the prompt.** Without a query, `streamlog query <file>` reads queries from standard
input, one per line, after the prompt `?- ` (shown when the input is a terminal). After an
answer it waits for a line: `;` asks for the next answer, and any other line stops the
query with `yes`. When the search has no alternative left, the answer is the last and
`yes` follows at once; when `;` finds no further answer, `no`. The program file is read
again for every query, so it may be edited between them. A refused query prints its
messages and the prompt goes on. The status is 0 at the end of the input.

```text
?- ancestor(ann, Y).
Y = bob ;
Y = cid
yes
?- listkit::append([1], [2], X).
X = cons(1,cons(2,nil))
yes
?- ancestor(cid, X).
no
```

## Explanations

`streamlog explain <file> <query>` shows why each answer of a query holds, as one
derivation in `ext(p)` (§3.6): the clause instance that derives the atom, the atoms it
rests on, each derived in turn, down to the rows of tables.

```text
$ streamlog explain reach.sl 'path(a, d)'
path(a, d)            clause 2 of path, reach.sl:6
├─ edge(a, b)         table edge, reach.sl:3
└─ path(b, d)         clause 2 of path, reach.sl:6
   ├─ edge(b, c)      table edge, data/edges.tsv:2
   └─ path(c, d)      clause 1 of path, reach.sl:5
      └─ edge(c, d)   table edge, data/edges.tsv:3
```

**The query** is written as for `streamlog query` (*Queries*): a condition of atoms, with
variables. Its atoms must be of GPU-eligible predicates and tests, whose meaning is
`ext(p)`; any other query is refused with the reason, status 64 (top-down predicates are
explored with `streamlog ref explore` and the workspace server's stepping instead). Each
answer is explained in the canonical order `≺` of its values, under a line with the values
(`Y = c`), separated by a blank line, and shows every value in its written form (§1.2; [*Values*](host-protocol.md#values); since
0.4.23 the empty list too, as `nil`); `--answers <n>` explains the first `n`. A query
without an answer prints `no`, status 1, and says why on standard error, in one line: an
atom of the query that matches no row (`streamlog: edge(d, d) matches no row of edge`),
or else that each atom matches rows on its own, with how many, and no values satisfy them
all together, or that a test of the query fails for every row.

**Which derivation.** An atom may have many derivations; the one shown is the same on
every run and every device. Its stage is the least `k` with the atom in `T_p^k(∅)`, so the
derivation is one of least depth (another may have fewer atoms); of the clauses that derive it at that stage, the first in
textual order; and of that clause's instances whose premises all have a smaller stage, the
one whose premises are least in `≺`, compared in the order of the body. An atom whose
derivation was shown above is shown again with `(as above)` and without its premises.

**The places.** A clause is named as the checker names it, `clause 2 of path`, with its
file and line. A row of a table is located where it is written: in the declaration, or in
the file it is read from ([*Tables read from files*](files.md#tables-read-from-files)), at its line there. A test of a
built-in is marked `built-in`. Files are named as the command was given them, so a
relative root gives relative names.

**Negated calls and aggregates** (specification v0.12, since 0.2.27). A negated call is a
leaf: `¬dst(a)`, marked `no row of dst`. An aggregate shows its value and, below it, the
rows its tuples come from, each derived in turn:

```text
$ streamlog explain graph.sl 'fan(a, n)'
n = 3
fan(a, 3)                      clause 1 of fan, graph.sl:14
├─ src(a)                      clause 1 of src, graph.sl:8
│  └─ edge(a, b)               table edge, graph.sl:3
└─ count{y | path(a, y)} = 3   aggregate over 3 rows of path
   ├─ path(a, b)               clause 1 of path, graph.sl:5
   │  └─ edge(a, b)            table edge, graph.sl:3
   ├─ path(a, c)               clause 1 of path, graph.sl:5
   │  └─ edge(a, c)            table edge, graph.sl:3
   └─ path(a, d)               clause 2 of path, graph.sl:6
      ├─ edge(a, c)            table edge, graph.sl:3
      └─ path(c, d)            clause 1 of path, graph.sl:5
         └─ edge(c, d)         table edge, graph.sl:3
```

Such a program is evaluated by components (§3.6), each after those it reads, and the
stages of a component are counted on from where those of the components before it ended:
a negated call and an aggregate read components that are complete and of lower stages, and
"least stage" means least in this count.

**Relation arguments** (since 1.0.0-beta.2). A predicate with relation positions (§3.6) is asked about
with the sets written in the query. The derivation shows each atom with its sets, as the relation
instance (§3.6) that it is, and an element read from one as a `built-in`:

```text
$ streamlog explain agent.kl1 'refusal({pair("alice", "ops")}, "alice", "db", R)'
R = "a frozen system depends on it"
refusal({pair("alice","ops")}, "alice", "db", "a frozen system depends on it")  clause 3 of refusal, agent.kl1:67
├─ person("alice")                                             table person, agent.kl1:42
├─ affected("db", "billing")                                   clause 1 of affected, agent.kl1:54
│  └─ depends("billing", "db")                                 table depends, agent.kl1:37
└─ frozen("billing")                                           table frozen, agent.kl1:38
$ streamlog explain agent.kl1 'owner({pair("alice", "ops")}, "alice", S)' --answers 1
S = "billing"
owner({pair("alice","ops")}, "alice", "billing")        clause 1 of owner, agent.kl1:59
├─ owns("billing", "ops")                               table owns, agent.kl1:36
└─ member(pair("alice","ops"), {pair("alice","ops")})   built-in
```

The set stands in the call itself: a variable that an equation binds to a set is refused, and so is
`member` of a set in the query, which needs no derivation.

**JSON.** `--json` prints one line per answer, `{"answer": {"Y": "c"}, "derivation":
[node, …]}`, each node `{"atom": "path(a, c)", "by": "clause 2 of path", "at":
"reach.sl:6", "premises": [node, …]}`, with `"as_above": true` for a repeated atom; values
are written as in the text.

The derivations are computed on the CPU by the reference machine's iteration of `T_p` (by
components for v0.12), which keeps the stage of each atom; for a large table that takes as
long as the iteration.

## Plans

`streamlog plan <file> <query> [--device <name>]` shows how the bulk engine evaluates
`ext(p)` for a query of GPU-eligible predicates, and what it did, on a device (default
`cores`, as a run computes `ext(p)` at load):

```text
$ streamlog plan reach.sl 'path(a, Y)'
component 1 of 2, recursive: path
  clause 1 of path, reach.sl:5: path(x1, x2) :- edge(x1, x2) (round 1 only: it reads no predicate of its component)
    1. edge(x1, x2)  scan; a table
  clause 2 of path, reach.sl:6: path(x1, x3) :- edge(x1, x2), path(x2, x3)
    1. edge(x1, x2)  scan; a table
    2. path(x2, x3)  join on x2; of this component: from round 2, the rows the last round added
  round 1: path +4 (4); 4 inferences; 62 µs
  round 2: path +2 (6); 4 inferences; 25 µs
  round 3: path +1 (7); 1 inference; 5 µs
  round 4: path +0 (7); 0 inferences; 2 µs
component 2 of 2: the query (query)
  the query: query(x1) :- path(a, x1)
    1. path(a, x1)  scan; select column 1 = a; complete, from an earlier component
  round 1: query +3 (3); 3 inferences; 4 µs
  round 2: query +0 (3); 0 inferences; 0 µs
cores: 2 components, 6 rounds, 10 rows derived, 12 inferences, 98 µs
```

A recursive component that takes the **dense plan** (since 0.3.25, A8) says so under its
first line: `dense, n = 4096: after round 3, each round is a product of bit
matrices of 4096 constants (`product` on metal)`, naming the device of the products: the
component's own, and on `xpu` those of its devices that computed some of them, such as
`cores, metal` (`ane` among them, where Core ML's plan puts products of that size on the Neural
Engine). It says `computed on the host, from the bits of its first matrix` if no product had
enough bits for a device. It is a component of one binary predicate whose recursive
clauses are `p(x, z) :- p(x, y), e(y, z)`, the mirror `p(x, z) :- e(x, y), p(y, z)`, or
`p(x, z) :- p(x, y), p(y, z)`, or, since `1.0.0-beta.4`, `p(x, z) :- e(x, u), p(u, v), f(v, z)`, as for the
same generation; with 64 to 65,536 constants. Since then too an atom beside `p` may be one like
`road(y, open, w, z)`, with constants, with columns that nothing else reads and in any order, and with tests on
its own variables, and a clause may ask that the two ends differ (`x ≠ z`); any other test that compares variables of
two atoms keeps the joins. It begins with joins and goes over
between two rounds, as soon as the next joins would go through about as many rows as such a matrix has
elements; so the closure of a graph with few arcs goes over once many pairs are derived (until
`1.0.0-beta.2`: after the first round or never, with 256 to 16,384 constants, and only if one pair
in 32 was there at the start). Its rows, its rounds and its inferences are those
of the joins; only how a round is computed differs.

A recursive component whose recursive clauses all pass the same argument on, as the first of these forms does with
`x` and its mirror with `z`, is evaluated for one value of this argument after the other (since `1.0.0-beta.5`) if it has more
constants than the dense plan takes, or if a sample of its values says that it will hold few of all pairs. It says so under its first line: `for each value: after the first round, …`.
Rows, rounds and inferences are those of the joins here too. A value goes through all rounds before the next one
begins, so the rounds have no time of their own: that of the second is the time of all rounds after the first.

A component of one or several predicates with two arguments whose recursive clauses are chains goes on **row by row** when its joins take too long for the new rows that they find, when a sample says that the next round would (since `1.0.0-beta.24`), or when a round is too large for them (since `1.0.0-beta.17`), with 64 constants or more, often after the first or the second round. In a
chain the atoms lead from the first argument of the head to the second, each to the next by one variable: `alias(x, w) :- points(y, x), same(y, z), points(z, w)`. They may be read in either direction, atoms
of other components may be as for the dense plan, and the clause may ask that the two ends differ. The component says `row by row: …` under its first line. Rows,
rounds and inferences are those of the joins, and each round has its time. If it is one predicate that the dense plan takes, it goes over to that as soon as a round is large enough.

Any other recursion over predicates with one to four arguments is evaluated **by indices** under the same condition (since `1.0.0-beta.18`), with 64 constants or more, unless a recursive clause of it has an aggregate. The
component says `by indices: …`. The clauses are still shown in the order in which they are written; the indices choose their own. Rows, rounds and inferences are those of the joins.
Clauses without recursion are evaluated by indices too (since `1.0.0-beta.19`), if the joins would have more than a million pairs and eight for each row that they read, and a sample derives each row four times or more; or if there is no memory for the joins.
A clause that computes a value can go that way since `1.0.0-beta.21`, if the values of its operands have at most 1,048,576 combinations and every result fits in 32 bits; the plan still shows the computation as `computed per row`.

**What it shows.** The derived predicates the query reaches, by the strongly connected
components of their dependency graph, in the order they were evaluated; a component is
recursive if a rule of it reads a predicate of it. Each rule is written as the engine sees
it: after its equations are solved, so equal variables are one, numbered `x1`, `x2`, …, and
a constant stands where a variable was equated to it. Its atoms are evaluated in the order
they are written, there being no optimizer: the first is scanned, each later one joined to
the rows so far on the variables they share (a product if they share none); constants and
repeated variables select rows; a test is applied as soon as its variables are bound; a
negated call (v0.12, since 0.2.28) is an anti-join, `¬path(a, x1)  anti-join on x1: keeps
the rows that match no row; complete, from an earlier component`, and a negated test is
shown as the inverse test (`¬(b < x)` as `ord::le(x1, b)`); an aggregate (since 0.2.36)
is a reduction, `x3 = count{x2 | edge(x1, x2)}  reduce per x1 over distinct tuples, 0
where no row matches, then join; a table`; an integer built-in is a computation per row,
`int::add(x2, 10, x3)  x3 computed per row (arith; a row that divides by zero goes)`; and a
predicate that makes values the devices do not compute (rationals, strings, sets) is read
as `a table computed at load on the CPU (values the device does not compute)`. In a
recursive component a rule is evaluated in the first round as written, and from the second
round once for each of its atoms on a predicate of the component, that atom reading only
the rows the last round added (semi-naive evaluation), so a rule that reads no predicate
of its component runs in the first round only. Each round lists the rows every predicate of
the component gained, with its total, the inferences (the head rows the rules derived, new
or not) and the time; the last round of a component adds nothing.

Everything but the times is the same on every device (on `xpu` the components may run on
different members). The device `rows` evaluates by the definition and counts no rounds.
A query over other predicates is refused with the reason, status 64.

**`run --bulk-report`** writes the same report of the evaluation of `ext(p)` at load, for
all GPU-eligible predicates of the program, to standard error before the run starts, on
the device of `--device` or else on `cores`; standard output is the run's as always. What
queries ask of sets that tasks hold (relation parameters) is computed when they ask, not at
load: `run --counters` counts it, with the device, and the report says so if there is nothing
else.
