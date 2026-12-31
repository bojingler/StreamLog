# StreamLog for Prolog programmers

StreamLog keeps what Prolog is best at, pure predicates searched depth-first with
backtracking, and puts everything with an effect into procedures that run as tasks. What
changes for a Prolog programmer comes from one decision: every predicate is **moded and
typed**, and the checker proves before a run that every output is ground where a clause
ends. Many of Prolog's control constructs exist because that is not known.

The programs below are in the KL1-flavoured syntax, the closer of the two to Prolog
(`docs/language/syntax.md`). Each is complete, and the repository's test suite runs it on both
machines and holds it to its `% events:` line, which lists what every run shows.

## The short version

| Prolog | StreamLog | Why |
| --- | --- | --- |
| `append/3`, untyped and in any mode | `:- pred app(+list(int), +list(int), -list(int)).` | A predicate runs in the one mode it declares; another mode is another predicate (`listkit::split` takes a list apart) |
| `?- goal.` at the top level | `streamlog query file.kl1 'goal'`, or `once` and `all` in a program | Answers one at a time, `;` for the next, in the order of the search |
| `findall/3`, `setof/3` | `S = all(X : goal)` | A **set**: no duplicates, in the canonical order, not the order of the search |
| `bagof/3` with its duplicates | none | Collect pairs that keep the answers apart, or build a list by recursion |
| `aggregate_all(count, …)`, a sum or a maximum over answers | `N = count{X \| p(X)}`, and `sum`, `min`, `max`, in a clause of a pure predicate | Over the set of answers: put into the braces what keeps two equal amounts apart |
| `once/1` | `once goal` | The first answer of the depth-first search |
| `(C -> T ; E)` | `if C then T else E`, in a procedure | A pure predicate has no `if`: its clauses are the alternatives |
| `\+ G` | `not p(X)` in a pure predicate; `if G then … else …` in a procedure | Negation as failure is sound where the call is ground, and the checker proves that it is |
| `!` | none | Pure predicates enumerate every answer; procedures commit (`once`, `if`, clause sets) |
| `X is N + 1`, `=:=`, `@<` | `X = N + 1`, `==`, `<` | Exact integers of any size and exact rationals; comparisons take ground operands in one order over all values |
| `assert/1`, `retract/1` | none | Facts are tables, written in the program or read from files, and fixed when it is loaded; state lives in arguments and messages, and facts that change are a set that a task holds |
| Tabling, `:- table p/2.` | `S = tabled all(X : p(a, X))` | The caller asks for it, and it is computed bottom-up; `:- table` declares facts here |
| `write/1`, `read/1` | `out ! X`, `inp ? X` on environment channels | Effects belong to procedures, and every one is an event of the run |
| `var/1`, `nonvar/1`, `copy_term/2` | none | Modes make groundness known before the run |
| `call/N`, `maplist/3` | none | No higher-order predicates: one recursive predicate per traversal |
| Partial lists, difference lists | none | Every output is ground at the end of its clause |
| Unification without the occurs check | always with it | `X = f(X)` fails |
| An exception, `catch/3` | `err(fail)`: the task that failed is removed; a `group` contains the failure and reports it | A failure in a pure predicate is backtracking, as in Prolog |
| `"abc"` as a list of codes | `"abc"`, a string, with `string::` built-ins | `textkit::codes` gives the list; `textkit` also splits, joins, searches and trims |
| `:- op(…)` | none | The operators of the notation are fixed |
| Modules | `:- include(listkit).`, names such as `listkit::append` | A namespace is part of the spelling and opens no scope |

## Facts, rules and every answer

Facts are a table: the rows are given with the declaration and are all the table holds. A
rule is a clause of a pure predicate. `all` collects every answer into a set.

```kl1
% events: out!{bob,cid,dot,eve} ✓
:- data person = ann | bob | cid | dot | eve.
:- ext out : ch(set(person)).
:- table parent(-person, -person) = {(ann, bob), (ann, cid), (bob, dot), (dot, eve)}.
:- pred ancestor(+person, -person).
ancestor(X, Y) :- parent(X, Y).
ancestor(X, Z) :- parent(X, Y), ancestor(Y, Z).
main :- S = all(D : ancestor(ann, D)), out ! S.
```

`ancestor(+person, -person)` says that the first argument is given and the second is
computed: the checker refuses a call that leaves the first unbound, and a clause that could
end with the second unbound. A program runs from `main`, which is a process, not a goal.

## One mode per predicate

In Prolog `append/3` both joins and splits. Here a predicate has one mode, so joining and
splitting are two predicates; the library has both.

```kl1
% events: out!cons(1,cons(2,cons(3,nil))) ways!{halves(nil,cons(1,cons(2,nil))),halves(cons(1,nil),cons(2,nil)),halves(cons(1,cons(2,nil)),nil)} ✓
:- include(listkit).
:- data halves = halves(list(int), list(int)).
:- ext out : ch(list(int)).
:- ext ways : ch(set(halves)).
:- pred app(+list(int), +list(int), -list(int)).
app([], M, M).
app([H | T], M, [H | U]) :- app(T, M, U).
main :- once app([1, 2], [3], L), out ! L,
    S = all(halves(X, Y) : listkit::split(X, Y, [1, 2])), ways ! S.
```

The heads take their arguments apart as Prolog heads do (`docs/language/syntax.md`, *Patterns*).
The events show lists as the built-in constructors `cons` and `nil` that `[1, 2, 3]`
stands for.

## Arithmetic

`is` becomes `=` with an expression on one side. The operands must be ground where the
expression stands, which the modes guarantee, so there is no instantiation error at run
time. Integers have no size limit.

```kl1
% events: out!15511210043330985984000000 ✓
:- ext out : ch(int).
:- pred fact(+int, -int).
fact(0, 1).
fact(N, F) :- N > 0, fact(N - 1, G), F = N * G.
main :- once fact(25, F), out ! F.
```

`N > 0` in the second clause matters: without it, `fact(0, F)` would also try the second
clause and recurse below zero, as in Prolog. `div`, `mod` and `/` (on rationals) have no
answer for a zero divisor: in a pure predicate that is a failure like any other, and in a
procedure the task fails with `err(fail)`.

## If-then-else, and negation

A procedure chooses with `if … then … else …`. The condition is a query, and its first
answer decides.

```kl1
% events: out!ann out!bob ✓
:- data person = ann | bob | cid.
:- ext out : ch(person).
:- table likes(-person, -person) = {(ann, bob), (bob, cid)}.
:- proc report(+person).
report(P) :- if likes(P, _) then out ! P else true.
main :- report(ann), report(bob), report(cid).
```

Inside a pure predicate there is no `if`. There `not` asks whether a call has no answer, as
`\+` does, and an aggregate counts the answers:

```kl1
% events: silent!{cid} liked!{pair(ann,0),pair(bob,1),pair(cid,1)} ✓
:- data person = ann | bob | cid.
:- ext silent : ch(set(person)), liked : ch(set(pair(person, int))).
:- table person(-person) = {(ann), (bob), (cid)}.
:- table likes(-person, -person) = {(ann, bob), (bob, cid)}.
:- pred likes_someone(-person).
likes_someone(P) :- likes(P, _).
:- pred likes_nobody(-person).
likes_nobody(P) :- person(P), not likes_someone(P).
:- pred admirers(-person, -int).
admirers(P, N) :- person(P), N = count{Q | likes(Q, P)}.
main :- S = all(P : likes_nobody(P)), silent ! S,
    T = all(pair(P, N) : admirers(P, N)), liked ! T.
```

Every argument of a negated call is ground before it, so `person(P)` comes first; Prolog
would take the clause in the other order too and answer wrongly. For the same reason
`not likes(P, _)` is refused, and "someone" is a predicate of its own. In
`count{Q | likes(Q, P)}` the variable before the bar is counted, and `P` is not among them:
the count is for the person that `P` is, and 0 for one whom nobody likes. A predicate may not depend on itself through `not` or an
aggregate (stratification). A test for difference needs no negation: `X \== Y`.

## Where to go next

- [First steps](first-steps.md) if you would rather see the language grow program by
  program, tasks and servers included.
- `docs/language/syntax.md` for the whole language as written, and the skill
  streamlog-programming for idioms and the checker's messages.
- `streamlog query` to try a predicate on its own before building on it.
- The other guides: [from KL1](from-kl1.md), [from actors](from-actors.md),
  [from Datalog](from-datalog.md).
