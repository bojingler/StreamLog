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
| Facts, the extensional database | `:- table edge(-node, -node) = {(a, b), …}.`, or `… from "edges.tsv".` | The rows are written in the program or read from a file (tab-separated, JSON, JSON Lines), and fixed when the program is loaded |
| Constants | the constants of a data type, `:- data node = a \| b \| c.`, integers, strings | Every value has a type |
| A rule | a clause of a `pred`, with every parameter `-` | A predicate whose parameters are all outputs, over tables and other such predicates, without constructors, is **eligible** for bottom-up evaluation; what it may compute stands below |
| A query, every answer | `S = tabled all(Y : path(b, Y))` | Bottom-up and semi-naive: the least model, whatever the recursion |
| The same, on a GPU | `S = @gpu all(Y : path(b, Y))` | Batched on a device; the answers are exactly those of `tabled all` |
| A query by top-down search | `all`, `once` | Depth-first: no termination on left recursion or on cycles |
| Comparisons in a rule, `X < Y` | the same, between bound variables | Order tests keep a rule eligible |
| Arithmetic in a rule, `Z = X + Y` | the same, in a predicate that is not recursive | In a recursion it could make the least model infinite; there it is refused |
| Stratified negation, `!p(X)` | `not p(X)` | Every argument is bound before it, and no predicate depends on itself through it |
| Aggregates | `N = count{Y \| edge(X, Y)}`, and `sum`, `min`, `max` | Over a set of tuples: put into the braces what keeps two equal amounts apart. Not in a recursion |
| Facts that change | a set that a task holds and passes to the rules, `+set(pair(node, node))`, read with `member` | There is no database that all tasks change: a question is about the set it was given |
| Why is this answer there? | `streamlog explain file.kl1 'path(b, a)'` | The shallowest derivation, down to the rows of the tables |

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
program is run (`streamlog run --device metal`, say; `cores` by default). The same query with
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
relation. `set::card` counts the set in the process; it is a predicate of the built-ins,
called with `once`. Inside a rule, an aggregate counts.

## Negation and aggregates

```kl1
% events: alone!{cid} heads!{pair(lab,3),pair(shop,1)} costs!{pair(lab,120),pair(shop,35)} ✓
:- data person = ann | bob | cid | dot.
:- data dept = lab | shop.
:- ext alone : ch(set(person)).
:- ext heads : ch(set(pair(dept, int))).
:- ext costs : ch(set(pair(dept, int))).
:- table dept(-dept) = {(lab), (shop)}.
:- table works(-person, -dept) = {(ann, lab), (bob, lab), (cid, shop), (dot, lab)}.
:- table pay(-person, -int) = {(ann, 40), (bob, 40), (cid, 35), (dot, 40)}.

:- pred colleague(-person).
colleague(X) :- works(X, D), works(Y, D), X \== Y.
:- pred works_alone(-person).
works_alone(X) :- works(X, _), not colleague(X).

:- pred head_count(-dept, -int).
head_count(D, N) :- dept(D), N = count{X | works(X, D)}.
:- pred earns(-dept, -person, -int).
earns(D, X, P) :- works(X, D), pay(X, P).
:- pred cost(-dept, -int).
cost(D, S) :- dept(D), S = sum{P, X | earns(D, X, P)}.

main :- A = tabled all(X : works_alone(X)), alone ! A,
    H = tabled all(pair(D, N) : head_count(D, N)), heads ! H,
    C = @gpu all(pair(D, S) : cost(D, S)), costs ! C.
```

The variables before the bar are the tuples that are counted or summed; the others, here
`D`, are the group, and are bound before the aggregate. An aggregate ranges over a *set* of
tuples: the three of the lab earn 40 each, and `sum{P | …}` would see the amount 40 once, so
the person stands beside it. The first variable is the one that is summed. For a group
without a row, `count` and `sum` give 0, and `min` and `max` give no answer. An aggregate
takes one atom, so the join `earns` is a predicate of its own.

## Facts that change

A table is fixed. Links that come and go are a set that a task holds, and the rules take it
as an argument, a **relation parameter**. This keeps them eligible:

```kl1
% events: out!{b,c} out!{b} ✓
:- data node = a | b | c.
:- ext out : ch(set(node)).
:- pred path(+set(pair(node, node)), -node, -node).
path(E, X, Y) :- member(pair(X, Y), E).
path(E, X, Z) :- path(E, X, Y), member(pair(Y, Z), E).
main :- Links = {pair(a, b), pair(b, c)}, S = tabled all(Y : path(Links, a, Y)), out ! S,
    once set::diff(Links, {pair(b, c)}, Fewer), T = tabled all(Y : path(Fewer, a, Y)), out ! T.
```

A question is about the set it was given, so a change made meanwhile cannot disturb an
answer. `examples/knowledge/reachability.kl1` is a service built on this.

## Where to go next

- The skill streamlog-bulk-queries: when to use which form, what makes a predicate
  eligible, and the devices with their batching.
- [Knowledge](first-steps-knowledge.md), the third part of the first steps: rules over files,
  explanations, and a service whose facts change.
- `examples/knowledge/`: a points-to analysis, an RDFS closure, an authorization check with
  rules that deny, and others, over tables in files.
- `streamlog explain` to see why an answer holds, and `streamlog plan` to see how the bulk
  engine computed it. `streamlog query` asks a predicate directly, by top-down search.
- The other guides: [from Prolog](from-prolog.md), [from KL1](from-kl1.md),
  [from actors](from-actors.md).
