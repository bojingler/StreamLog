# Rules and search

A **predicate** (`pred`) says what holds. It changes nothing, sends nothing and waits for nothing. A **procedure** (`proc`) acts, and it asks predicates through three doors only: `once`, `if` and
`all`. What happens behind such a door is a **search**, and nothing of it comes out but the answers.

## The search tree

```kl1 ways.kl1
% events: first!b every!{b,c,d} ✓
:- data place = a | b | c | d.
:- ext first : ch(place).
:- ext every : ch(set(place)).

:- table link(-place, -place) = {(a, b), (a, c), (b, d)}.

:- pred way(-place, -place).
way(X, Y) :- link(X, Y).
way(X, Y) :- link(X, Z), way(Z, Y).

main :- once way(a, Y), first ! Y,
        S = all(Z : way(a, Z)), every ! S.
```

Asked for `way(a, Y)`, the machine tries the clauses in the order in which they are written, and the rows of a table in their canonical order. Each choice is a branch. It goes **depth first**: down the first branch to its end,
then back to the last choice that is still open.

```mermaid
%%{init: {"flowchart": {"wrappingWidth": 420}}}%%
flowchart TB
    q["way(a, Y)"]
    q -- "clause 1" --> c1["link(a, Y)"]
    q -- "clause 2" --> c2["link(a, Z), way(Z, Y)"]
    c1 -- "row (a, b)" --> s1(["1st answer<br/>Y = b"])
    c1 -- "row (a, c)" --> s2(["2nd answer<br/>Y = c"])
    c2 -- "Z = b" --> w1["way(b, Y)"]
    c2 -- "Z = c" --> w2["way(c, Y)"]
    w1 -- "clause 1" --> s3(["3rd answer<br/>Y = d"])
    w1 -- "clause 2, Z = d" --> f1["way(d, Y)<br/>no row"]
    w2 -- "both clauses" --> f2["no row"]
```

```console
$ streamlog query ways.kl1 'way(a, Y)'
Y = b
Y = c
Y = d
```

| Door | Takes | If there is none | How much of the tree it visits |
| --- | --- | --- | --- |
| `once way(a, Y)` | the first answer, and binds `Y` | the task fails | up to the first answer |
| `if way(a, Y) then … else …` | the first answer, for the `then` branch | the `else` branch | up to the first answer, or all of it |
| `S = all(Y : way(a, Y))` | the set of all answers | the empty set | all of it |

- **An answer is complete.** Its outputs are values without a variable in them; the checker sees to it ([modes.md](modes.md)). So nothing half-known gets out of a search.
- **`all` gives a set:** an answer that is found several times is in it once, and the order in which the answers were found doesn't show.
- **The first answer is always the same**, on every machine and with any number of workers. Workers that have nothing else to do search parts of a large tree, and the answer is still the leftmost one (Theorem 5 of the specification says what the
  depth-first search finds; that the parallel one agrees with it is tested, not proved).

## When the tree is infinite

Add a row `(d, a)` to the table, and there is a cycle. Now `clause 2` leads from `way(a, Y)` over `b` and `d` to `way(a, Y)` again, for ever. `once` still has its answer `b`, because that lies to the left of the infinite branch. `all` never ends, and its task
searches on without a result, while other tasks go on. Theorem 5 says it exactly: the search finds the answers to the left of the leftmost infinite branch.

Three ways out:

- **`tabled all`** computes the relation from below, where a cycle does no harm, if the predicate is a relational one ([relations.md](relations.md)).
- **Carry the way along:** `way(X, Y, Seen)` with `not member(Z, Seen)` goes to no place twice.
- **Write the recursive call last**, after what makes it smaller. `way(X, Y) :- way(X, Z), link(Z, Y)` calls itself with the same question first, and has an infinite branch even without a cycle.

## Negation and counting

`not blocked(X)` holds if the search for `blocked(X)` ends without an answer. Its arguments must be known by then. `N = count{Y | way(a, Y)}` counts the answers of a search, and `sum`, `min` and `max` work alike. A predicate may not depend on itself through a
negation or a count, directly or through others; the checker refuses that.

## Seeing it

- `streamlog query <file> '<query>'` gives the answers in the order of the search, one after the other ([queries.md](../reference/queries.md)).
- The reference machine takes a search step by step. `streamlog mcp` lets an assistant or a tool do that and shows the stack of open branches ([workspace-server.md](../integrations/workspace-server.md)).
- `streamlog explain` shows why an answer holds, but only for relational predicates, not for those that take lists or other structures apart.
