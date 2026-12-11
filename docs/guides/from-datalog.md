# StreamLog for Datalog programmers

The pure part of StreamLog contains Datalog: tables of facts, rules over them, and queries
that ask for every answer as a set. A query can be evaluated **bottom-up**, which
terminates on recursion through cycles and on left recursion as Datalog does, and the
same query can be sent in batches to a **device**, a GPU among them, with the same answer.
Around the queries stand processes, which decide what to ask and what to do with the
answers.

The programs below are in the KL1-flavoured syntax and complete. The repository's test
suite runs each on both machines and holds it to its `% events:` line, which lists what
every run shows. The skill streamlog-bulk-queries goes further into devices and batching.

## The short version

| Datalog | StreamLog | Why |
| --- | --- | --- |
| Facts, the extensional database | `:- table edge(-node, -node) = {(a, b), …}.` | The rows are given with the declaration and fixed when the program is loaded |
| Constants | the constants of a data type, `:- data node = a \| b \| c.`, integers, strings | Every value has a type |
| A rule | a clause of a `pred`, with every parameter `-` | A predicate whose parameters are all outputs, over tables and other such predicates, without constructors or arithmetic, is **eligible** for bottom-up evaluation |
| A query, every answer | `S = tabled all(Y : path(b, Y))` | Bottom-up and semi-naive: the least model, whatever the recursion |
| The same, on a GPU | `S = @gpu all(Y : path(b, Y))` | Batched on a device; the answers are exactly those of `tabled all` |
| A query by top-down search | `all`, `once` | Depth-first: no termination on left recursion or on cycles |
| Comparisons in a rule, `X < Y` | the same, between bound variables | Order tests keep a rule eligible |
| Arithmetic in a rule, `Z = X + Y` | in a predicate that is not eligible | Arithmetic could make the least model infinite; a criterion that keeps it finite is planned for 0.3 |
| Stratified negation | none yet | Planned for release 0.3 |
| Aggregates, `count`, `sum` | collect a set with `all`, then `set::card`, or sum a list | A set has no duplicates: collect pairs when equal values must count twice |
| Facts from files, facts that change | none yet | Both are planned for release 0.3 |

## Reachability

```kl1
% events: out!{a,b,c,d} out!{a,b,c,d} ✓
:- data node = a | b | c | d.
:- ext out : ch(set(node)).
:- table edge(-node, -node) = {(a, b), (b, c), (c, a), (c, d)}.
:- pred path(-node, -node).
path(X, Y) :- edge(X, Y).
path(X, Y) :- path(X, Z), edge(Z, Y).
main :- S = tabled all(Y : path(b, Y)), out ! S,
    T = @gpu all(Y : path(a, Y)), out ! T.
```

The graph has a cycle, `a → b → c → a`, and the second rule is left-recursive. Both
queries terminate: `tabled all` computes the least model of `path` bottom-up, and selects
the rows that begin at `b`; `@gpu all` evaluates the same on a device chosen when the
program is run (`streamlog run --device metal`, say; `cpu` by default). The same query with
`all`, depth-first, would recurse into `path` for ever.

## A join, a comparison and a count

```kl1
% events: names!{ann,dot} count!3 ✓
:- data person = ann | bob | cid | dot.
:- data dept = lab | shop.
:- ext names : ch(set(person)).
:- ext count : ch(int).
:- table works(-person, -dept) = {(ann, lab), (bob, lab), (cid, shop), (dot, lab)}.
:- table age(-person, -int) = {(ann, 41), (bob, 29), (cid, 35), (dot, 52)}.
:- pred colleague_older(-person, -person).
colleague_older(X, Y) :- works(X, D), works(Y, D), age(X, A), age(Y, B), A > B.
main :- S = tabled all(X : colleague_older(X, bob)), names ! S,
    P = tabled all(pair(X, Y) : colleague_older(X, Y)), once set::card(P, N), count ! N.
```

The template of an all form may be a term, here the prelude's `pair`, so the answer is a
relation. `set::card` counts it; it is a predicate of the built-ins, called with `once`.

## A sum, and why sets need care

```kl1
% events: out!46 ✓
:- data item = pen | cup | lamp.
:- ext out : ch(int).
:- table price(-item, -int) = {(pen, 3), (cup, 3), (lamp, 40)}.
:- pred total(+list(pair(item, int)), -int).
total([], 0).
total([pair(_, P) | T], S) :- total(T, R), S = R + P.
main :- S = all(pair(I, P) : price(I, P)), once set::to_list(S, L), once total(L, T), out ! T.
```

`all(P : price(_, P))` would be `{3, 40}`: the pen and the cup cost the same, and a set
holds each value once. Collecting the pairs keeps them apart. `set::to_list` gives the set
as a list in the canonical order, and `total` folds it; there are no higher-order
predicates, so each fold is a recursion of its own (the library has `listkit::sum` for a
list of integers).

## Where to go next

- The skill streamlog-bulk-queries: when to use which form, what makes a predicate
  eligible, and the devices with their batching.
- `streamlog query` to ask a predicate directly, and `ROADMAP.md`, release 0.3, for
  negation, aggregates in rules, facts from files and facts that change.
- The other guides: [from Prolog](from-prolog.md), [from KL1](from-kl1.md),
  [from actors](from-actors.md).
