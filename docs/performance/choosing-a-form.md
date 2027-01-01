# Choosing a form that is fast

How a predicate is written never changes an answer of `tabled all` or `@gpu all`, but it decides how the engine gets there: in milliseconds or minutes, with megabytes or
gigabytes. This page says which form to write for which question. The project's tests run every example here and compare its lines `% plan:` or `% counters:` with what the
engine really does, so the page holds for the version it came with. `since` names the first version that evaluates a form that way; `streamlog --version` says what you have.

## Look before you change anything

```sh
streamlog plan prog.kl1 'reach(0, Y)'       # the predicates behind a query, in the order of their evaluation
streamlog run prog.kl1 --bulk-report        # the same for what is computed when the program is loaded
streamlog run prog.kl1 --counters           # how the relations over sets were computed that tasks hold
```

Under each component stands how it was evaluated, and then each round with its new rows, its inferences and its time. **Inferences far above the rows** mean that the same rows are derived again and again; a long time with few
inferences means many rounds, or much that is read in each.

| The plan says | What happens | It costs |
| --- | --- | --- |
| nothing of the lines below | joins, round by round | time and memory for each *way* to a row, also if the row is there already |
| `for each value: …` | a closure, for one value of the argument that is passed on after the other | time for each way, memory for the rows |
| `dense, n = …` | products of bit matrices of `n` constants | `n × n` bits, however many pairs there are; fast if there are many |
| `row by row: …` | lists by the first argument, and marks for what is there | memory for the rows, next to nothing for a row that is found again |
| `by indices: …` | each new row looks the other atoms up, and what is there already is dropped at once | memory for the rows, little time for a row that is found again |

The last two lines stand there only if the engine really left the joins, which it decides by the clock and by samples, so a small table may not show them.

Joins are not bad: where most rows are found once they are the fastest way, above all on a GPU, and every component begins with them. The engine leaves them by itself when they take too long for the new rows that they find, when a sample tells that a large round would find most of them several times (since `1.0.0-beta.24`), or when there is no memory for a round.
So the task is to write a form that *lets* it: predicates with up to four arguments, and in recursive clauses no aggregates. With fewer than 64 constants joins do everything, and that is fast enough. Clauses without recursion are looked at more closely from about a million ways on.

## Which form for which question

| You want to know | Write | Not |
| --- | --- | --- |
| who reaches whom, all pairs | a closure that passes one argument on: `reach(X, Z) :- reach(X, Y), link(Y, Z)` | `reach(X, Y), reach(Y, Z)` over a large graph: each pair is found once for each node between |
| what *one* node reaches, in a large table | a predicate that begins at that node: `from(Y) :- from(X), link(X, Y)` | the closure of the whole table and a constant in the query: what has no relation parameter is computed whole when the program is loaded |
| the same about a set that a task holds | the closure over the set, with the constant in the query | all pairs, and a filter afterwards |
| who has something in common with whom | one clause, `share(X, Z) :- has(X, L), has(Z, L)` | a set of names for each label, and pairs built from it in a task |
| relations that need each other | predicates with two arguments that call each other, each clause a chain from the first argument of the head to the second | one predicate with a tag as a third argument: it works too (`by indices`), but takes more memory for each row |
| how many | an aggregate in a clause *above* the recursion, `N = count{Y \| from(Y)}`, and a query on that predicate alone: then the rows themselves do not stay in memory | an aggregate inside the recursion, which is mostly refused, and keeps the joins where it is not |
| the answer again after a small change | keep the knowledge in one set, change that, and ask again | a table for each state, or a set built anew in each round |

## A closure that passes an argument on

The first argument of `reach` goes through the recursion as it is, so each value of it is a search of its own. This is the form for any number of constants, millions among them (since `1.0.0-beta.5`). Its mirror, `reach(X, Z) :- link(X, Y), reach(Y, Z)`,
passes the second one on and is as good.

```kl1
% prints: n!9
% plan: reach: for each value
:- ext n : ch(int).
:- table digit(-int) = {(0), (1), (2), (3), (4), (5), (6), (7), (8), (9)}.
:- pred hundred(-int).
hundred(N) :- digit(A), digit(B), int::mul(A, 10, T), int::add(T, B, N).
:- pred ten(-int).
ten(N) :- hundred(A), hundred(B), int::mul(A, 1000, T), int::mul(B, 10, U), int::add(T, U, N).
% Ten thousand short lines of ten nodes each.
:- pred link(-int, -int).
link(X, Y) :- ten(T), digit(B), B < 9, int::add(T, B, X), int::add(X, 1, Y).

:- pred reach(-int, -int).
reach(X, Y) :- link(X, Y).
reach(X, Z) :- reach(X, Y), link(Y, Z).

main :- S = @gpu all(Y : reach(0, Y)), once set::card(S, N), n ! N.
```

## Many pairs over few constants

If most nodes reach most others, the closure goes over to bit matrices, up to 65,536 constants. Four shapes qualify: `p(x, y), e(y, z)`, its mirror, `p(x, y), p(y, z)`, and `e(x, u), p(u, v), f(v, z)`. In place of `e` one atom with
constants, more columns and tests on its own variables does as well (`road(Y, open, W, Z), W \== toll`), and the two ends may have to differ (`X \== Z`). Any other test that compares variables of two atoms keeps it from them. On an M4 Max
the closure of a ring of 4,096 constants, 17 million pairs, takes 0.05 s that way. The engine estimates both ways, for the cores that the machine has: on a few cores, or where only half of all pairs are there, it may go value by value instead.

Here each number leads to the ten that begin with its last digit, so two steps lead from any of them to any other:

```kl1
% prints: n!100
% plan: reach: dense
:- ext n : ch(int).
:- table digit(-int) = {(0), (1), (2), (3), (4), (5), (6), (7), (8), (9)}.
:- pred link(-int, -int).
link(X, Y) :- digit(A), digit(B), digit(C), X = 10 * A + B, Y = 10 * B + C.

:- pred reach(-int, -int).
reach(X, Y) :- link(X, Y).
reach(X, Z) :- reach(X, Y), link(Y, Z).

main :- S = @gpu all(Y : reach(0, Y)), once set::card(S, N), n ! N.
```

## Relations that need each other

A points-to analysis asks which variables name the same place, by three predicates that call each other; so do grammars, and the levels of a hierarchy. If all have two arguments, and in each recursive clause the atoms lead from the first argument of the head to the second by
one variable each, the engine goes row by row (since `1.0.0-beta.17`): `va(X, Y) :- vf(Z, X), ma(Z, W), vf(W, Y)` is such a chain, the first atom read backwards. With 30,000 variables that share much, this takes 0.15 s and 337 MiB on an M4 Max, and by joins 1.7 s and 15 GB.

```kl1
% prints: n!50
% plan: odd: row by row
:- ext n : ch(int).
:- table digit(-int) = {(0), (1), (2), (3), (4), (5), (6), (7), (8), (9)}.
:- pred node(-int).
node(N) :- digit(A), digit(B), int::mul(A, 10, T), int::add(T, B, N).
:- pred link(-int, -int).
link(X, Y) :- node(X), int::add(X, 1, Y), node(Y).

:- table start(-int) = {(0)}.
:- pred odd(-int, -int).
:- pred even(-int, -int).
odd(X, Y) :- start(X), link(X, Y).
odd(X, Z) :- even(X, Y), link(Y, Z).
even(X, Z) :- odd(X, Y), link(Y, Z).

main :- S = @gpu all(Y : odd(0, Y)), once set::card(S, N), n ! N.
```

## Begin where the question begins

A predicate without relation parameters is computed whole when the program is loaded, whatever a query asks. For what one node reaches in a graph with millions of them, write a predicate that begins there: it has one row for each node, not one for each pair. It goes by indices, as every
recursion does that is no closure and no chain (since `1.0.0-beta.18`): one argument, or three and four, constants, tests, negated atoms on other predicates.

```kl1
% prints: n!100
% plan: from: by indices
:- ext n : ch(int).
:- table digit(-int) = {(0), (1), (2), (3), (4), (5), (6), (7), (8), (9)}.
:- pred node(-int).
node(N) :- digit(A), digit(B), int::mul(A, 10, T), int::add(T, B, N).
:- pred link(-int, -int).
link(X, Y) :- node(X), int::add(X, 1, Y), node(Y).

:- pred from(-int).
from(0).
from(Y) :- from(X), link(X, Y).

main :- S = @gpu all(Y : from(Y)), once set::card(S, N), n ! N.
```

## Something in common

The clause for `share` finds a pair once for each label that the two have in common. Here 1.4 million ways lead to 90,000 pairs, so it goes by indices, too (since `1.0.0-beta.19`). The engine asks a sample whether that pays: if most pairs had one label in common, it would stay with the joins.
With 3,000 nodes and 200 labels, 279 million ways to 9 million pairs, it takes 0.6 s and 0.8 GB on an M4 Max, and by joins 1.5 s and 18 GB.

```kl1
% prints: n!300
% plan: share: by indices
:- ext n : ch(int).
:- table digit(-int) = {(0), (1), (2), (3), (4), (5), (6), (7), (8), (9)}.
:- pred ten(-int).
ten(N) :- digit(A), digit(B), int::mul(A, 10, T), int::add(T, B, N).
:- pred person(-int).
person(N) :- ten(A), digit(B), B < 3, int::mul(B, 100, T), int::add(T, A, N).
:- pred has(-int, -int).
has(P, L) :- person(P), ten(L), L < 16.

:- pred share(-int, -int).
share(X, Z) :- has(X, L), has(Z, L).

main :- S = @gpu all(Y : share(0, Y)), once set::card(S, N), n ! N.
```

## Few ways to each row

If each row is found about once, joins are what you want, and the plan has no line of its own for them.

```kl1
% prints: n!998
% plan: two: joins
:- ext n : ch(int).
:- table digit(-int) = {(0), (1), (2), (3), (4), (5), (6), (7), (8), (9)}.
:- pred node(-int).
node(N) :- digit(A), digit(B), digit(C), int::mul(A, 100, H), int::mul(B, 10, T), int::add(H, T, U), int::add(U, C, N).
:- pred link(-int, -int).
link(X, Y) :- node(X), int::add(X, 1, Y), node(Y).

:- pred two(-int, -int).
two(X, Z) :- link(X, Y), link(Y, Z).

main :- S = @gpu all(X : two(X, _)), once set::card(S, N), n ! N.
```

## Knowledge that changes: ask for what you need

Such a relation is computed when it is asked for, on the device (`cores` unless you name another), and `tabled all` and `@gpu all` are equally fast. (Before `1.0.0-beta.21` ask with `@gpu all`: `tabled all` computed the whole relation on one thread for each new set, 0.45 s for a set of 1,024 links.)

Over a set that a task holds, a query with a constant computes only what that constant needs (since `1.0.0-beta.13`), if the recursion passes an argument on and the set has 128 elements or more for each constant. Four hundred links are there, and only what node 390 reaches is computed.

```kl1
% prints: n!10
% counters: only for the constants asked for
:- ext n : ch(int).
:- pred link(+set(pair(int, int)), -int, -int).
link(E, X, Y) :- member(pair(X, Y), E).
:- pred reach(+set(pair(int, int)), -int, -int).
reach(E, X, Y) :- link(E, X, Y).
reach(E, X, Z) :- reach(E, X, Y), link(E, Y, Z).

:- proc grow(+int, +set(pair(int, int))).
grow(K, E) :-
    if K == 400 then S = @gpu all(Y : reach(E, 390, Y)), once set::card(S, N), n ! N
    else once set::insert(pair(K, K + 1), E, F), grow(K + 1, F).
main :- grow(0, {}).
```

A predicate above the recursion does the same if another atom of its clause names the values: `exposed(E, X) :- reach(E, X, Y), sensitive(Y)` begins at the sensitive nodes, all of them in one search (since `1.0.0-beta.16`). Put `Y` into the head only
if the answer needs it, since then each value is a search of its own.

```kl1
% prints: n!390
% counters: from a part of a recursion below
:- ext n : ch(int).
:- table sensitive(-int) = {(388), (390)}.
:- pred link(+set(pair(int, int)), -int, -int).
link(E, X, Y) :- member(pair(X, Y), E).
:- pred reach(+set(pair(int, int)), -int, -int).
reach(E, X, Y) :- link(E, X, Y).
reach(E, X, Z) :- link(E, X, Y), reach(E, Y, Z).
:- pred exposed(+set(pair(int, int)), -int).
exposed(E, X) :- reach(E, X, Y), sensitive(Y).

:- proc grow(+int, +set(pair(int, int))).
grow(K, E) :-
    if K == 400 then S = @gpu all(X : exposed(E, X)), once set::card(S, N), n ! N
    else once set::insert(pair(K, K + 1), E, F), grow(K + 1, F).
main :- grow(0, {}).
```

## Knowledge that changes: change it a little

If the next set differs from the last one by a few elements, the engine corrects the relations of the last one, and large answers too (since `1.0.0-beta.14`), from the fifth such set on and with 256 elements or more. So keep one set, change it with
`set::insert` and `set::diff`, and pass it on. One link changed among 100,000 and a question about it take 0.02 ms a round on an M4 Max.

```kl1
% prints: n!419
% counters: followed from the one before
:- ext n : ch(int).
:- pred link(+set(pair(int, int)), -int, -int).
link(E, X, Y) :- member(pair(X, Y), E).
:- pred two(+set(pair(int, int)), -int, -int).
two(E, X, Z) :- link(E, X, Y), link(E, Y, Z).

:- proc grow(+int, +set(pair(int, int)), +int).
grow(K, E, Last) :-
    if K == 420 then n ! Last
    else once set::insert(pair(K, K + 1), E, F), ask(K, F).
:- proc ask(+int, +set(pair(int, int))).
ask(K, E) :-
    if K < 400 then grow(K + 1, E, 0)
    else S = @gpu all(pair(X, Y) : two(E, X, Y)), once set::card(S, N), grow(K + 1, E, N).
main :- grow(0, {}, 0).
```

## What takes long whatever you write

- **A GPU for the wrong work.** Joins, sorting and products of bit matrices can run on it. `for each value`, `row by row` and `by indices` run on the cores whatever `--device` says; the plan calls it *on the host*.
- **Large results.** A relation with a hundred million rows takes gigabytes, however it is computed. Ask whether the program needs it, or only a count, or the part that belongs to one constant.
- **More than four arguments, or an aggregate, in a clause that has many ways to a row.** These keep the joins. Split the predicate: compute the pairs that the recursion needs in one with two arguments, and add the
  other columns in a clause above it.
- **A computed value of two operands with many values each**, in such a clause. `C = A + B` can go by indices since `1.0.0-beta.21`, if the values that `A` can have times those that `B` can have are at most 1,048,576: a table of all results is made first. With more, as for two columns of measured prices, the joins stay. Compute the pairs first and the value in a clause above them, if the pairs are few.
- **Queries one at a time where one would do.** A thousand `@gpu all` queries with a constant each are a batch and fast, but one query with a table of the thousand constants beside the recursion is one search.
- **Rationals, strings and sets made by a predicate** are computed on the CPU by the plain evaluator. Compute them above the relation, in the template of the query or in a task.
