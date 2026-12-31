# Relations, from below

A search goes from the question down to the facts. For relations there is a second way: start from the facts and derive everything that follows, round by round, until nothing new comes. `tabled all` and `@gpu all` do
that. They always end, cycles or not, and they are fast where a search would go the same ways again and again.

## Round by round

```kl1 round.kl1
% events: every!{a,b,c,d} ✓
:- data place = a | b | c | d.
:- ext every : ch(set(place)).

:- table link(-place, -place) = {(a, b), (b, c), (c, a), (c, d)}.

:- pred way(-place, -place).
way(X, Y) :- link(X, Y).
way(X, Z) :- way(X, Y), link(Y, Z).

main :- S = tabled all(Y : way(a, Y)), every ! S.
```

There is a cycle, `a` to `b` to `c` to `a`. From below that is no trouble:

```mermaid
%%{init: {"flowchart": {"wrappingWidth": 420}}}%%
flowchart LR
    subgraph R1["round 1: the links"]
        direction TB
        a1((a)) --> b1((b)) --> c1((c)) --> a1
        c1 --> d1((d))
    end
    subgraph R2["round 2: 4 new, two links far"]
        direction TB
        a2((a)) ==> c2((c))
        b2((b)) ==> a2
        b2 ==> d2((d))
        c2 ==> b2
    end
    subgraph R3["round 3: 4 new, three links far"]
        direction TB
        a3((a)) ==> d3((d))
        a3 ==> a3
        b3((b)) ==> b3
        c3((c)) ==> c3
    end
    R1 --> R2 --> R3 --> R4["round 4:<br/>nothing new,<br/>12 rows"]
```

An arrow is a row of `way`. The first round takes the table over, by the first clause. Each further one joins the rows that the round before has added, and only those, with `link`, by the second clause. A row that is derived a second time is
dropped: the fourth round finds `(a, b)`, `(b, c)`, `(c, a)` and `(c, d)` again, by way of `(a, a)`, `(b, b)` and `(c, c)`. When a round adds nothing, the relation is complete: it is the smallest one that satisfies the clauses. `streamlog plan` shows the
rounds of any program:

```text
$ streamlog plan round.kl1 'way(a, Y)'
  round 1: way +4 (4); 4 inferences
  round 2: way +4 (8); 4 inferences
  round 3: way +4 (12); 4 inferences
  round 4: way +0 (12); 4 inferences
```

## Which predicates can be computed so

Those whose rows are made of what is in the tables, so that there are finitely many. The specification calls them **GPU-eligible** (§3.6), after `@gpu all`; no GPU is needed for them. In short:

- tables, and predicates with outputs only, or with relations, sets of rows, as their inputs;
- whose clauses combine rows, compare values, negate, count, sum, and compute with numbers outside a recursion;
- and neither take structures such as lists apart nor build any.

For all others there is the [search](search.md). `streamlog check` says of each `tabled all` or `@gpu all` whether its predicate qualifies, and if not, why. [The skill on bulk queries](../../.claude/skills/streamlog-bulk-queries/SKILL.md) shows how to bring a
predicate into that form.

| | `all` | `tabled all` | `@gpu all` |
| --- | --- | --- | --- |
| goes | from the question down | from the facts up | from the facts up |
| ends | if the search tree is finite | always | always |
| takes | any pure predicate | a relational one | a relational one |
| is answered | in the task, step by step | in one step | together with other tasks' questions, on a device |

Where `all` ends, the three give the same set. `@gpu` says only where the work may be done; without a GPU, or without `--device`, it runs on the processor. By the rules of the language it changes no result (Theorem 4). That the devices keep to this is
tested, not proved ([device-contract.md](../implementation/device-contract.md) has what is computed where, and how a device is checked).

## Negation and counting

A relation may be used negated or be counted in another one, as long as it does not depend on that one itself. So the engine computes the relations in **levels**: first the one that is counted, completely, then the one that counts.

```kl1
% events: alone!{d} most!3 ✓
:- data place = a | b | c | d.
:- ext alone : ch(set(place)).
:- ext most : ch(int).

:- table link(-place, -place) = {(a, b), (b, c), (c, a), (a, d), (a, c)}.
:- table place_of(-place) = {(a), (b), (c), (d)}.

:- pred starts(-place).
starts(X) :- link(X, _).

:- pred stuck(-place).
stuck(X) :- place_of(X), not starts(X).

:- pred ways_from(-place, -int).
ways_from(X, N) :- starts(X), N = count{Y | link(X, Y)}.

:- pred greatest(-int).
greatest(M) :- M = max{N, X | ways_from(X, N)}.

main :- S = tabled all(X : stuck(X)), alone ! S,
        once greatest(M), most ! M.
```

There is no count, sum or least value *inside* a recursion: a shortest path through a graph with cycles is no question for this engine today.

## Knowledge that changes

No store of facts is shared between tasks. Knowledge that changes is a set that a task holds: it makes a new set when a fact comes or goes, and hands the set to the predicate as an argument. Each answer belongs to the set it was asked about. Ask with `@gpu all`, also a single question: only it computes just the part that the question needs. If sets differ
little from question to question, the engine corrects what it has computed instead of computing it again ([choosing-a-form.md](../performance/choosing-a-form.md)). The example is
[`examples/knowledge/authz-service.kl1`](../../examples/knowledge/authz-service.kl1).

## Seeing it

- `streamlog explain round.kl1 'way(a, d)'` shows the shallowest derivation of a row, down to the lines of the tables ([queries.md](../reference/queries.md#explanations)).
- `streamlog plan` and `streamlog run --bulk-report` show the rounds, and the way in which the engine went through them ([queries.md](../reference/queries.md#plans)).
- How to write a relation so that it is fast: [choosing-a-form.md](../performance/choosing-a-form.md).
