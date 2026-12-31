# StreamLog idioms

Every program here is complete, except where a block is called a fragment. It passes
`streamlog check`, and every run on both machines prints exactly the trace in its
`% events:` line (the output of `--trace`, joined by spaces). The repository's test suite checks this, so the programs stay
correct as the implementation changes.

## Contents

1. A result through a future
2. Producer and consumer with a stop message
3. A server with one handler per request, shut down cleanly
4. Searching: `once` and `all`
5. Transitive closure: `tabled all` and `@gpu all`
6. Serving inputs from the environment
7. Consuming a set with `member`
8. Counting with integers: operators and conditions
9. Generic predicates, folds over a set, and rationals
10. Clause sets with guards: an account
11. The standard library
12. Shapes of tasks: a pipeline that grows, a tree over futures
13. A rewrite system in pure code
14. Negation and aggregates
15. Ends, groups and deadlines: a stream that ends, a failure contained
16. A server on TCP: a worker for each connection
17. Shared state in channels, taken in one order
18. A recursive type in the formal syntax: a binary search tree
19. Taking text apart: words and lines

## 1. A result through a future

The task that creates the future hands the write capability to a spawned task and
waits for the value. The capability is *moved*: after the `spawn`, the creator cannot
bind it any more, and the checker would reject a second bind.

```sl
% events: out!green ✓
data color = red | green | blue
Ext: out : ch(color)

proc pick : prom(color)
pick(u) :- (u := green) . 0

P₀ = (νφ:color) spawn pick(φ!) . wait φ(c) . out⟨c⟩ . 0
```

## 2. Producer and consumer with a stop message

Here the data type carries the end of the stream; section 15 has a stream that ends when its
writers are gone. The consumer
receives a message and hands it to a clause set with one clause per form of the message.
A clause whose pattern does not match is simply not taken, whereas an equation such as
`M = item(N)` in a procedure body would make the task fail on `stop`. One producer and
one consumer on a FIFO mailbox give a fixed order.

```kl1
% events: out!1 out!2 out!3 ✓
:- data msg = item(int) | stop.
:- ext out : ch(int).

:- proc producer(+ch(msg)).
producer(C) :- C ! item(1), C ! item(2), C ! item(3), C ! stop.

:- proc consumer(+ch(msg)).
consumer(C) :- C ? M, take(M, C).

:- proc take(+msg, +ch(msg)).
take(item(N), C) :- out ! N, consumer(C).
take(stop, _).

main :- new C : ch(msg, 2), spawn producer(C), consumer(C).
```

## 3. A server with one handler per request, shut down cleanly

Requests carry their reply channel. Each client binds a future when it is done; the
initial task waits for both and only then sends `quit`. Without the `quit`, the server
would wait on its empty inbox for ever and the run would end deadlocked (status 2).

```kl1
% events: out!7 out!7 ✓
:- data req = get(ch(int)) | quit.
:- ext out : ch(int).

:- proc handle(+ch(int), +int).
handle(R, N) :- R ! N.

:- proc server(+ch(req), +int).
server(Inbox, N) :- Inbox ? M, serve(M, Inbox, N).

:- proc serve(+req, +ch(req), +int).
serve(get(R), Inbox, N) :- spawn handle(R, N), server(Inbox, N).
serve(quit, _, _).

:- proc client(+ch(req), prom(int)).
client(Inbox, Done) :- new Reply : ch(int, 1), Inbox ! get(Reply), Reply ? V, out ! V, Done := V.

main :- new Inbox : ch(req, 4), spawn server(Inbox, 7),
        new D1 : fut(int), new D2 : fut(int),
        spawn client(Inbox, D1!), spawn client(Inbox, D2!),
        wait(D1, _), wait(D2, _), Inbox ! quit.
```

## 4. Searching: `once` and `all`

`once` takes the first answer of the depth-first search: clauses in textual order, table
rows in canonical order (here the declaration order of `city`, not the order of the
rows as written). `all` collects every answer; the set prints in canonical order.

```kl1
% events: first!bern out!{bern,basel,geneva} ✓
:- data city = zurich | bern | basel | geneva.
:- ext first : ch(city).
:- ext out : ch(set(city)).

:- table road(-city, -city) = {(zurich, bern), (bern, geneva), (zurich, basel)}.
:- pred reach(-city, -city).
reach(X, Y) :- road(X, Y).
reach(X, Y) :- road(X, Z), reach(Z, Y).

main :- once reach(zurich, C), first ! C, S = all(Y : reach(zurich, Y)), out ! S.
```

A constant in an output position of a query (`zurich` above) selects answers by
unification. That is how to "pass an input" to an all-output predicate.

## 5. Transitive closure: `tabled all` and `@gpu all`

Both evaluate the least fixpoint, which always terminates. They need a *GPU-eligible*
predicate: outputs, or relations as inputs, and no structures built or taken apart (see the streamlog-bulk-queries skill).
The template may build terms (`link(X, Y2)`); the clauses may not. (`Y2` is only for
clarity: an all form binds only its destination, so `Y` could be used again.)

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

Left recursion is fine under `tabled all`. Under plain `all` the same predicate never
returns, because depth-first search recurses before it reaches a table row:

```sl
% events: out!{b,c} ✓
data node = a | b | c
Ext: out : ch(set(node))
table edge : −node × −node rows (a,b), (b,c)
pred path : −node × −node
path(x, y) :- (∃z:node) path(x, z) . edge(z, y) . 0
path(x, y) :- edge(x, y) . 0
P₀ = (∃s:set(node)) (∃y:node) (s = tabled all(y : path(a, y))) . out⟨s⟩ . 0
```

## 6. Serving inputs from the environment

The run reads a line of standard input only when it is waiting, that is, when nothing
can move without the environment. At the end of input the run is terminated from
outside (status 4) and has no outcome, so the trace ends without `✓`.

```kl1
% input: inp?5
% input: inp 6
% events: inp?5 out!5 inp?6 out!6
:- ext inp : ch(int).
:- ext out : ch(int).
:- proc loop(+int).
loop(N) :- inp ? X, out ! X, loop(N).
main :- loop(0).
```

## 7. Consuming a set with `member`

`member(X, S)` enumerates the elements of a set in canonical order, so `once member`
gives the least one. A table's rows are a set too: the order in which they are written
does not matter.

```kl1
% events: all_out!{a,b,c} out!a ✓
:- data d = a | b | c.
:- ext out : ch(d).
:- ext all_out : ch(set(d)).
:- table t(-d) = {(c), (a), (b)}.
main :- S = all(X : t(X)), all_out ! S, once member(Y, S), out ! Y.
```

## 8. Counting with integers: operators and conditions

Arithmetic and comparisons are written with operators, which the checker turns into
calls of the built-ins (`int::add`, `ord::le`, …). A range of numbers is a recursive
predicate that stops by a test, and `all` collects it. The query of an `all`, like the
condition of an `if`, may be a sequence of atoms: `between(1, 5, Y), Y mod 2 == 0` keeps
the even ones. Operands must be ground where their calls stand, so bind them first.

```kl1
% events: range!{1,2,3,4,5} evens!{2,4} large!yes ✓
:- data answer = yes | no.
:- ext range : ch(set(int)).
:- ext evens : ch(set(int)).
:- ext large : ch(answer).
:- pred between(+int, +int, -int).
between(L, H, L) :- L =< H.
between(L, H, X) :- L < H, between(L + 1, H, X).
main :- S = all(X : between(1, 5, X)), range ! S,
        E = all(Y : between(1, 5, Y), Y mod 2 == 0), evens ! E,
        once set::card(S, N),
        if N * N > 10 then large ! yes else large ! no.
```

`streamlog fmt <file> --expand` shows what runs: `between(L + 1, H, X)` becomes
`int::add(L, 1, M), between(M, H, X)`, the filtered query becomes a call of a generated
predicate `main_all1`, and `N * N` is computed by a `once` before the `if`. A partial
operation in a condition fails the condition rather than the task: with `D = 0`,
`if X div D > 0 then … else …` takes the `else`. A set written in a program holds values
only, so `{X}` is rejected; `set::insert(X, {}, S)` builds it. To build a large set one element after the other is cheap: if each version is read once, by the next
`set::insert`, nothing is copied, and a version that is read again (kept in a term, sent, passed to two goals) shares with the next one all but some hundred elements.

## 9. Generic predicates, folds over a set, and rationals

A predicate whose signature mentions a type parameter is checked once and used at every
type: `len` below counts a list of integers and a list of strings. The prelude gives
`list`, `option` and `pair`. `set::to_list` lists a set in canonical order, and every fold
(a sum, a product, a mean) is a recursion over that list, with list notation in the
clause heads: `[]` is `nil` and `[H | T]` is `cons(H, T)`, and `_` is an element nothing
else needs. Rationals are exact; `/` divides rationals,
so `1 / 2` reads its literals at `rat`. To divide two integers into a rational, use
`rat::make(S, N, Q)`: `S / N` with `S, N : int` is rejected, since `int` and `rat` never
mix without a built-in.

```kl1
% events: count!3 count!2 total!6 mean!2 half!1/2 ✓
:- ext count : ch(int).
:- ext total : ch(int).
:- ext mean : ch(rat).
:- ext half : ch(rat).
:- pred len(+list('a), -int).
len([], 0).
len([_ | T], N) :- len(T, M), N = M + 1.
:- pred sum(+list(int), -int).
sum([], 0).
sum([H | T], S) :- sum(T, U), S = H + U.
main :- once set::to_list({3, 1, 2}, L), once len(L, N), count ! N,
        once len(["a", "b"], M), count ! M,
        once sum(L, S), total ! S,
        once rat::make(S, N, Q), mean ! Q,
        H = 1 / 2, half ! H.
```

Where nothing says which type a term has, write it: `len([], N)` alone is rejected as an
*open instance*, and `len(([] : list(int)), N)` is accepted. Inside the clauses of `len`,
`'a` is a type of its own: `len` cannot compare its elements. A predicate that does
compare or collect them marks its parameter name-free, `''a` (or `⋄α`), as the built-ins
do: `pred same(+''a, +''a)` may call `ord::eq`.

## 10. Clause sets with guards: an account

A procedure with several clauses takes the first one whose patterns match and whose
guard holds; the guard is a condition, as after `if`, before `|`. Here a withdrawal is
paid if the balance covers it and refused otherwise, and `close` ends the account.

```kl1
% events: out!paid(20) out!refused(20) out!paid(0) ✓
:- data reply = paid(int) | refused(int).
:- data request = deposit(int) | withdraw(int, ch(reply)) | close.
:- ext out : ch(reply).
:- proc account(+ch(request), +int).
account(In, B) :- In ? R, serve(R, In, B).
:- proc serve(+request, +ch(request), +int).
serve(deposit(N), In, B) :- account(In, B + N).
serve(withdraw(N, C), In, B) :- N =< B | C ! paid(B - N), account(In, B - N).
serve(withdraw(_, C), In, B) :- C ! refused(B), account(In, B).
serve(close, _, _).
main :- new Bank : ch(request, 4), spawn account(Bank, 50), new R : ch(reply, 1),
    Bank ! withdraw(30, R), R ? A, out ! A,
    Bank ! withdraw(30, R), R ? B, out ! B,
    Bank ! deposit(10), Bank ! withdraw(30, R), R ? C, out ! C, Bank ! close.
```

The checker proves that the clauses cover every request: drop the third clause and it
answers *no clause applies to `serve(withdraw(_, _), _, _)`*, because a clause with a guard
covers nothing in that proof. So the last clause never has a guard. It also refuses a
clause that can never apply, such as a second `serve(close, _, _)`. In the formal syntax
the guard's new variables are bound before it, `show(rect(w, h)) :- (∃d:int) bigger(w, h,
d) | out⟨d⟩ . 0`, and an identifier in a head that names no declared constant is a
variable: a misspelt `clse` would match every request. The clauses after it are then
refused as unreachable, with a note on the spelling; if there is none after it, `streamlog check` warns that `clse` occurs only once in its clause.

## 11. The standard library

`:- include(listkit).` and its siblings bring in predicates written in StreamLog and built
into the binary, each name qualified with its module. Here a list of words is sorted,
counted in a map, and summed. `listkit::msort` keeps duplicates. A map is a set of pairs:
`mapkit::of_list` of the words paired with 0 gives every word the count 0, and
`mapkit::put` replaces the pair of its key, so a count is read with `mapkit::get`, raised
and put back. `listkit::elem` and `numkit::between` enumerate: `once` takes the first
answer, `all` collects them.

```kl1
% events: sorted!cons("a",cons("a",cons("b",nil))) counts!cons(2,cons(1,nil)) total!3 first!"b" range!{2,3,4} ✓
:- include(listkit).
:- include(mapkit).
:- include(numkit).
:- ext sorted : ch(list(string)).
:- ext counts : ch(list(int)).
:- ext total : ch(int).
:- ext first : ch(string).
:- ext range : ch(set(int)).

% The counts M0 with the count of each word of the list raised by one.
:- pred tally(+list(string), +set(pair(string, int)), -set(pair(string, int))).
tally([], M, M).
tally([W | Ws], M0, M) :- mapkit::get(W, M0, N), mapkit::put(W, N + 1, M0, M1), tally(Ws, M1, M).

main :- Words = ["b", "a", "a"],
    once listkit::msort(Words, S), sorted ! S,
    once listkit::zip(S, [0, 0, 0], Z), once mapkit::of_list(Z, Zero),
    once tally(S, Zero, M), once mapkit::values(M, V), counts ! V,
    once listkit::sum(V, T), total ! T,
    once listkit::elem(F, Words), first ! F,
    R = all(X : numkit::between(2, 4, X)), range ! R.
```

Which predicates enumerate, and the edge cases (`zip` of unequal lengths fails, `pow(0,
0)` is 1, `gcd(0, 0)` is 0, `divides(d, n)` reads "d divides n"), are listed in
[syntax.md](syntax.md), *Included files and the standard library*. A program of your own
in several files works the same way: `:- include("shapes.kl1").`, each file read once,
each name declared in one of them.

## 12. Shapes of tasks: a pipeline that grows, a tree over futures

The sieve of Eratosthenes as KL1 wrote it: a generator sends numbers down a channel, and
every prime that reaches the end starts a filter task, put between the last filter and the
task that prints. A call in the middle of a body is fine too (rule 7), but here every
call is the last action, so a task's nesting stays flat. Only one task prints, so the
order of the output is fixed; output from several tasks may interleave in any order.

```kl1
% events: out!2 out!3 out!5 out!7 out!11 out!13 out!17 out!19 out!23 out!29 ✓
:- data msg = num(int) | stop.
:- ext out : ch(int).
:- proc gen(+int, +int, +ch(msg)).
gen(N, Max, C) :- N < Max | C ! num(N), gen(N + 1, Max, C).
gen(_, _, C) :- C ! stop.
:- proc filter(+int, +ch(msg), +ch(msg)).
filter(P, In, Out) :- In ? M, filt(M, P, In, Out).
:- proc filt(+msg, +int, +ch(msg), +ch(msg)).
filt(num(N), P, In, Out) :- N mod P == 0 | filter(P, In, Out).
filt(num(N), P, In, Out) :- Out ! num(N), filter(P, In, Out).
filt(stop, _, _, Out) :- Out ! stop.
:- proc sift(+ch(msg)).
sift(In) :- In ? M, sift1(M, In).
:- proc sift1(+msg, +ch(msg)).
sift1(num(P), In) :- out ! P, new Out : ch(msg, 4), spawn filter(P, In, Out), sift(Out).
sift1(stop, _).
main :- new C : ch(msg, 4), spawn gen(2, 30, C), sift(C).
```

A tree of tasks: each inner task spawns its two children with the write capabilities of
two futures, waits for both, and binds its own promise with the sum. A message left in a
mailbox when the last task ends would not prevent `✓`; here none is left.

```kl1
% events: out!32 ✓
:- ext out : ch(int).
:- proc tree(+int, prom(int)).
tree(0, Sum) :- Sum := 1.
tree(D, Sum) :- new L : fut(int), new R : fut(int),
    spawn tree(D - 1, L!), spawn tree(D - 1, R!),
    wait(L, A), wait(R, B), Sum := A + B.
main :- new F : fut(int), spawn tree(5, F!), wait(F, S), out ! S.
```

Every waiting parent stays alive until its children have answered. The parallel runtime works such
a tree off branch by branch, so only a few of its tasks live at the same time: at depth 20, a million
leaves, it prints `out!1048576` after 0.3 s and with 130 MB on an Apple M4 Max. Tasks that really wait all at once are
another matter: each costs about 1 KB (900,000 of them took 690 MB there), and above 1,000,000 live
tasks a run ends with status 5, unless `--max-tasks` allows more. Never run sizes like these on the
reference machine.

## 13. A rewrite system in pure code

Pure clauses do not commit: every clause whose head matches is an alternative, tried in
textual order on backtracking. A rewrite system that must take the first rule that applies
orders its clauses from the most specific to a catch-all, and takes the first answer with
`once`. Under `all` it would also collect every less simplified variant, and a failure
later in a clause would backtrack into the next rule. A procedure clause set would commit
instead (idiom 10), but its inputs must be values and its outputs come back through a
future or a channel. Where the cases can be told apart by tests, make the clauses
exclusive with tests at their front, so that at most one applies and order does not
matter: `min3(A, B, C, A) :- A =< B, A =< C.`, `min3(A, B, C, B) :- B < A, B =< C.`,
`min3(A, B, C, C) :- C < A, C < B.` To pick the best of many candidates, collect
`pair(score, item)` with `all` and take the least with `set::min`.

```kl1
% events: out!add(add(mul(add(x,x),x),mul(x,x)),num(2)) ✓
:- data expr = x | num(int) | add(expr, expr) | mul(expr, expr).
:- ext out : ch(expr).
:- pred d(+expr, -expr).
d(x, num(1)).
d(num(_), num(0)).
d(add(A, B), add(DA, DB)) :- d(A, DA), d(B, DB).
d(mul(A, B), add(mul(DA, B), mul(A, DB))) :- d(A, DA), d(B, DB).
:- pred simp(+expr, -expr).
simp(x, x).
simp(num(N), num(N)).
simp(add(A, B), E) :- simp(A, SA), simp(B, SB), mk_add(SA, SB, E).
simp(mul(A, B), E) :- simp(A, SA), simp(B, SB), mk_mul(SA, SB, E).
:- pred mk_add(+expr, +expr, -expr).
mk_add(num(A), num(B), num(C)) :- C = A + B.
mk_add(num(0), E, E).
mk_add(E, num(0), E).
mk_add(A, B, add(A, B)).
:- pred mk_mul(+expr, +expr, -expr).
mk_mul(num(A), num(B), num(C)) :- C = A * B.
mk_mul(num(0), _, num(0)).
mk_mul(_, num(0), num(0)).
mk_mul(num(1), E, E).
mk_mul(E, num(1), E).
mk_mul(A, B, mul(A, B)).
main :- E = add(add(mul(mul(x, x), x), mul(num(2), x)), num(7)),
    once d(E, D), once simp(D, S), out ! S.
```

The derivative of x·x·x + 2·x + 7 comes out as (x + x)·x + x·x + 2, that is 3x² + 2:
these rules fold constants and drop the units, and collecting like terms would be rules of
its own.

## 14. Negation and aggregates

A negated call `¬moves(x)` holds when the search of `moves(x)` finds no answer; its
arguments must be ground before it, so a call that binds `x` comes first. An aggregate
counts, sums or takes the least or greatest of the answers of one atom, for the values of
its other variables (here none: the whole table). It ranges over a *set of tuples*: two
nodes that cost the same are two tuples when the node is in the tuple, and one value when
it is not, which is why `spend` and `prices` differ. Neither may use its own recursive
group (stratification), and an aggregate's atom must have a finite search.

```sl
% events: stuck!{dot,eve} out!2 out!11 out!6 ✓
data node = ann | bob | cid | dot | eve
Ext: stuck : ch(set(node)), out : ch(int)

table edge : −node × −node rows (ann, bob), (ann, cid), (bob, cid), (cid, dot)
table cost : −node × −int rows (ann, 3), (bob, 1), (cid, 3), (dot, 2), (eve, 2)

pred moves : −node
moves(x) :- (∃y:node) edge(x, y) . 0
pred still : −node
still(x) :- (∃w:int) cost(x, w) . ¬moves(x) . 0
pred nstill : −int
nstill(n) :- (n = count{x:node | still(x)}) . 0
pred spend : −int
spend(s) :- (s = sum{w:int, x:node | cost(x, w)}) . 0
pred price : −int
price(w) :- (∃x:node) cost(x, w) . 0
pred prices : −int
prices(s) :- (s = sum{w:int | price(w)}) . 0

P₀ = (∃s:set(node)) (∃x:node) (s = tabled all(x : still(x))) . stuck⟨s⟩ . (∃a:int) once nstill(a) . out⟨a⟩ . (∃b:int) once spend(b) . out⟨b⟩ . (∃c:int) once prices(c) . out⟨c⟩ . 0
```

`still` is GPU-eligible by specification v0.12 (a negated call outside recursion), so
`tabled all` computes it bottom-up, on both machines; `all(x : still(x))` gives the same set
by search. `@gpu all` over it runs as well, on both machines and every device, where the
negated call is an anti-join.

The same in the KL1-flavoured syntax, with an aggregate under `@gpu all`, a group that has
no answers, and a single value taken out of a set:

```kl1
% events: stuck!{dot,eve} degree!{pair(ann,2),pair(bob,1),pair(cid,1),pair(dot,0),pair(eve,0)} total!{11} out!11 ✓
:- data node = ann | bob | cid | dot | eve.
:- ext stuck : ch(set(node)).
:- ext degree : ch(set(pair(node, int))).
:- ext total : ch(set(int)).
:- ext out : ch(int).

:- table edge(-node, -node) = {(ann, bob), (ann, cid), (bob, cid), (cid, dot)}.
:- table cost(-node, -int) = {(ann, 3), (bob, 1), (cid, 3), (dot, 2), (eve, 2)}.

:- pred moves(-node).
moves(X) :- edge(X, _).
:- pred still(-node).
still(X) :- cost(X, _), not moves(X).
:- pred deg(-node, -int).
deg(X, N) :- cost(X, _), N = count{Y | edge(X, Y)}.
:- pred spend(-int).
spend(S) :- S = sum{W, X | cost(X, W)}.

main :- A = @gpu all(X : still(X)), stuck ! A,
        D = @gpu all(pair(X, N) : deg(X, N)), degree ! D,
        T = @gpu all(S : spend(S)), total ! T,
        once member(S, T), out ! S.
```

- `deg` binds its group `X` with `cost(X, _)` first, so every node gets a row, and `dot`
  and `eve`, which have no edges, get `0`. Without that atom the clause would not be
  well-moded (the group must be ground before the aggregate). `count` and `sum` give `0`
  for a group with no answers; `min` and `max` give no value, and the clause then gives no
  row for that group.
- `sum{W, X | cost(X, W)}` has two tuple variables: two nodes that cost the same are two
  tuples, so `spend` is 11, not the sum of the distinct prices.
- An all form returns a set even when one value is possible: `total` carries `{11}`.
  `once member(S, T)` takes the value out (or call `once spend(S)` directly, by search).
- Every predicate here is outside recursion, so `@gpu all` evaluates the negated call as an
  anti-join and the count and the sum on the device itself.

## 15. Ends, groups and deadlines (v0.13)

Three patterns that the specification's channel ends and groups call for. (In a clone of the
StreamLog repository, `examples/hub.kl1`, `circuit.kl1` and `workflow.kl1` are larger ones.)

**Tell readers "no more" by letting go of the send end.** A reader in `on C ? M then … else
…` takes the `else` branch at the end of the stream, which comes once no task holds a send
end and the mailbox is empty. A stage or a server that stops therefore needs no `done`
message to anyone: when its last call no longer names the channel, the end is gone.

```kl1
% events: out!4 out!10 out!18 total!32 ✓
:- ext out : ch(int).
:- ext total : ch(int).

% Hands on the numbers from N to 3; after the last one no task holds the send end.
:- proc source(+int, +snd(int)).
source(N, Next) :- if N =< 3 then Next ! N, source(N + 1, Next) else true.

% A stage: it reads one channel and writes another, and ends when its input has ended.
:- proc stage(+rcv(int), +snd(int)).
stage(In, Next) :- on In ? N then Next ! N * (N + 3), stage(In, Next) else true.

:- proc sum(+rcv(int), +int).
sum(In, Acc) :- on In ? N then out ! N, sum(In, Acc + N) else total ! Acc.

main :- new A : ch(int, 2), new B : ch(int, 2),
    spawn source(1, A⁺), spawn stage(A⁻, B⁺), sum(B⁻, 0).
```

Give each task only the end it needs. A reader that also holds the send end, or the channel's
one name `C`, keeps the stream open, and waits for ever.

**Contain a failure in a group.** A task that may fail runs in a group of its own. The group
binds its future to the outcome when its last member has gone, so waiting on it is safe
whatever happens. What the work produces comes back through a future of its own, which is
bound only if the outcome is `std::done`: look at the outcome first, for waiting on a future
whose task failed is a failure too. The trace shows the failure as `caught(e)`, in the
place where it happened, and it belongs into the `% events:` line; the run still ends with
`✓` and status 0.

```kl1
% events: report!ok(4,25) caught(fail) report!failed(0) report!ok(5,20) ✓
:- data result = ok(int, int) | failed(int).
:- ext report : ch(result).

:- pred divide(+int, +int, -int).
divide(A, B, Q) :- B \== 0, Q = A div B.

% `once` fails when the query has no answer, and the task with it.
:- proc work(+int, prom(int)).
work(N, F) :- once divide(100, N, Q), F := Q.

:- proc each(+list(int)).
each([]) :- true.
each([N | Rest]) :-
    new F : fut(int), new W : fut(std::outcome),
    group W! work(N, F!), wait(W, O), tell(O, N, F), each(Rest).

:- proc tell(+std::outcome, +int, +fut(int)).
tell(std::done, N, F) :- wait(F, Q), report ! ok(N, Q).
tell(std::failed(_), N, _) :- report ! failed(N).

main :- each([4, 0, 5]).
```

**A send to a channel nobody can receive from fails.** Once every receive end of a channel
is gone, a send on its send end is `err(closed)` (R-SEND-GONE). If a receive end still
exists only where no task can reach it (in the value of a future nobody holds), the send
may also go through, and its message is dropped at once; it never waits, and it does not
go through for ever (specification v0.13.2, R39). A server that sends to
clients who may have left runs each delivery in a group of its own, so the failure is
caught and the server goes on (a fragment):

```text
new W : fut(std::outcome), group W! send_one(C, Text), wait(W, O)   % O is std::failed(...) if C is gone
```

A task outside every group that reads to the end of a stream a failed member could have
written fails too (R-ON-ERR): run a long-lived reader of such a stream in a group of its
own, as the library module `host` runs its server.

**A deadline races the work, and nobody waits for the loser.** StreamLog has no receive on
two channels at once. Let the work and the deadline send on one channel, and let one task
take every message that will come. If the work is first, it cancels the alarm
(`host::cancel`), so the deadline's message comes at once, and takes that message too:
leaving it unread is not an option, since its send would fail. If the deadline is first, the
task fails, and its group removes the rest, here a `listen` that still waits. The requests to
the host and their replies are in the trace; `streamlog run` answers them itself, so the
`% input:` lines are for `streamlog test` only.

```kl1
% input: answer?"yes"
% input: host_in?host::rep(0,host::cancelled)
% input: host_in?host::rep(1,host::done)
% input: host_in?host::rep(2,host::fired(1000))
% events: ask!"Lunch?" host_out!host::req(0,host::named_timer(5000,"answer")) answer?"yes" host_out!host::req(1,host::stop_timer("answer")) host_in?host::rep(0,host::cancelled) host_in?host::rep(1,host::done) log!said("yes") ask!"Dinner?" host_out!host::req(2,host::named_timer(300,"answer")) host_in?host::rep(2,host::fired(1000)) caught(fail) log!silent ✓
:- include(host).
:- data note = answered(string) | late | off.
:- data result = said(string) | silent.
:- ext ask : ch(string), answer : ch(string), log : ch(result).

% The work: here a person who may answer or not.
:- proc listen(+snd(note)).
listen(C) :- answer ? A, C ! answered(A).

% The deadline: `late` when the alarm fires, `off` when it was cancelled.
:- proc deadline(+snd(host::message), +int, +snd(note)).
deadline(K, Ms, C) :- new F : fut(host::reply), host::alarm(K, Ms, "answer", F!), wait(F, Y), tell(Y, C).

:- proc tell(+host::reply, +snd(note)).
tell(host::fired(_), C) :- C ! late.
tell(_, C) :- C ! off.

% Runs in a group: gives the answer if it comes in time, and fails if it does not.
:- proc question(+snd(host::message), +string, +int, prom(string)).
question(K, Q, Ms, R) :-
    ask ! Q, new C : ch(note, 2),
    spawn listen(C⁺), spawn deadline(K, Ms, C⁺), C⁻ ? N, first(N, C⁻, K, R).

:- proc first(+note, +rcv(note), +snd(host::message), prom(string)).
first(answered(A), C, K, R) :- host::cancel(K, "answer"), C ? _, R := A.
first(_, _, _, R) :- 1 = 2, R := "".        % too late: fail, and `listen` is removed

:- proc round(+snd(host::message), +string, +int).
round(K, Q, Ms) :-
    new R : fut(string), new W : fut(std::outcome),
    group W! question(K, Q, Ms, R!), wait(W, O), report(O, R).

:- proc report(+std::outcome, +fut(string)).
report(std::done, R) :- wait(R, A), log ! said(A).
report(std::failed(_), _) :- log ! silent.

main :- host::start(K), round(K, "Lunch?", 5000), round(K, "Dinner?", 300).
```

Work that ends before its alarm has even been asked for makes the cancel miss the alarm: the
result is the same, but it comes only when the deadline has passed. So do not put a long
deadline on work that may take no time at all.

## 16. A server on TCP: a worker for each connection

`host::listen` and `host::accept` give links, and a link is a send end: the connection is
closed when no task holds it. So give each connection to one worker, in a group of its own,
and let go of it; a worker that ends, fails or is removed closes its connection, and the
others go on. State that all connections share belongs to a task outside those groups,
which the workers ask through a channel, each with a channel of its own for the answer. Here
the state is a counter, and every line a client sends is answered with its number.

```kl1
:- include(host).
:- data event = listening(string) | cannot_listen(host::reply).
:- ext log : ch(event).
:- data ask = next(snd(int)).

% The state: outside the workers' groups, and read to its end in a group of its own, since a
% worker that fails marks this stream.
:- proc counter(+rcv(ask), +int).
counter(In, N) :- on In ? M then reply(M, In, N) else true.
:- proc reply(+ask, +rcv(ask), +int).
reply(next(R), In, N) :- new W : fut(std::outcome), group W! give(R, N), wait(W, _), counter(In, N + 1).
:- proc give(+snd(int), +int).
give(R, N) :- R ! N.

:- proc serve(+snd(host::order), +snd(ask)).
serve(L, S) :- host::accept(L, 0, X), take(X, L, S).
:- proc take(+host::link, +snd(host::order), +snd(ask)).
take(host::link(C, _), L, S) :- new W : fut(std::outcome), group W! worker(C, S), serve(L, S).
take(host::no_link(_), L, S) :- serve(L, S).

% One connection: a line, its answer, and again. It ends when the other side has finished, has
% sent no whole line for a minute, or is gone.
:- proc worker(+snd(host::order), +snd(ask)).
worker(C, S) :- host::receive_line(C, 60000, Y), heard(Y, C, S).
:- proc heard(+host::reply, +snd(host::order), +snd(ask)).
heard(Y, C, S) :- if host::text(T) = Y then number(T, C, S) else true.
:- proc number(+string, +snd(host::order), +snd(ask)).
number(T, C, S) :-
    new R : ch(int, 1), S ! next(R⁺), R⁻ ? N, once line(N, T, A),
    host::send_line(C, A, 60000, _), worker(C, S).
:- pred line(+int, +string, -string).
line(N, T, A) :- string::of_int(N, D), string::concat(D, " ", P), string::concat(P, T, A).

main :- host::start(K), host::listen(K, "127.0.0.1:7000", X), begin(X).
:- proc begin(+host::link).
begin(host::no_link(Why)) :- log ! cannot_listen(Why).
begin(host::link(L, A)) :-
    log ! listening(A), new S : ch(ask, 16), new W : fut(std::outcome), group W! counter(S⁻, 1), serve(L, S⁺).
```

Run it with `streamlog run server.kl1 --allow-listen 127.0.0.1:7000 --inputs eager`, and try
it with `nc 127.0.0.1 7000`. Without the grant it shows
`log!cannot_listen(host::failed("not allowed"))`, and if another program has the port
`host::failed("address in use")`; so show the reason, or a server that never started looks like one that ended well.

The state's task answers each worker in a group of its own: a worker may be gone when its
answer comes, and that send then fails (R-SEND-GONE). Without the group it would take the
state with it.

## 17. Shared state in channels, taken in one order

A channel of capacity 1 that always holds one value, except while a task works with it, is a
cell: who receives the value has the cell to itself until it sends a new one. A task that
needs two cells holds the first while it waits for the second. If another task takes them in
the other order, each can hold what the other needs, and the run ends in a deadlock, but only
in the runs where their steps meet that way. So give the cells numbers and let every task take
the lower one first, whichever way the money goes: a task that holds a cell then waits only
for a higher one, and no circle of waiting tasks can form.

```kl1
% events: done!"ann" done!"bea" balance!pair("shop",140) balance!pair("bank",460) ✓
% events: done!"bea" done!"ann" balance!pair("shop",140) balance!pair("bank",460) ✓
:- data box = box(int, ch(int)).
:- ext done : ch(string), balance : ch(pair(string, int)).

% Moves an amount from the first box to the second.
:- proc clerk(+string, +box, +box, +int, prom(string)).
clerk(Name, box(I, _), box(I, _), _, Ready) :- done ! Name, Ready := Name.
clerk(Name, box(I, From), box(J, To), Amount, Ready) :- I < J |
    From ? X, To ? Y, put_back(Name, From, X - Amount, To, Y + Amount, Ready).
clerk(Name, box(_, From), box(_, To), Amount, Ready) :-
    To ? Y, From ? X, put_back(Name, From, X - Amount, To, Y + Amount, Ready).

:- proc put_back(+string, +ch(int), +int, +ch(int), +int, prom(string)).
put_back(Name, From, X, To, Y, Ready) :- From ! X, To ! Y, done ! Name, Ready := Name.

main :-
    new Shop : ch(int, 1), new Bank : ch(int, 1), Shop ! 100, Bank ! 500,
    new Ann : fut(string), new Bea : fut(string),
    spawn clerk("ann", box(1, Shop), box(2, Bank), 30, Ann!),
    spawn clerk("bea", box(2, Bank), box(1, Shop), 70, Bea!),
    wait(Ann, _), wait(Bea, _),
    Shop ? S, balance ! pair("shop", S), Bank ? B, balance ! pair("bank", B).
```

`streamlog ref explore` runs it under every schedule and reports `deadlocks: none`. With the
two receives of the last clause of `clerk` exchanged, `ref explore` shows the deadlock with the steps that lead to it. `streamlog test` finds it too, because it goes through
the other runs of a program as small as this one; with `--explore 0`, or for a program with too many runs, it may say `ok`.

## 18. A recursive type in the formal syntax: a binary search tree

Patterns in the clause heads take the tree apart and build the new one. Their variables need
no `∃`, those of the output included; only what the body introduces does.

```sl
% A binary search tree of integers: 5, 2, 8, 1, 9, 3 inserted in this order, then the tree, its
% elements in ascending order, and its depth (a tree of one element has depth 1).
%
%         5
%       /   \
%      2     8
%     / \     \
%    1   3     9
%
% events: tree!node(node(node(leaf,1,leaf),2,node(leaf,3,leaf)),5,node(leaf,8,node(leaf,9,leaf))) elements!cons(1,cons(2,cons(3,cons(5,cons(8,cons(9,nil)))))) depth!3 ✓

include listkit
include numkit

data bst = leaf | node(bst, int, bst)
Ext: tree : ch(bst), elements : ch(list(int)), depth : ch(int)

% The tree with x in it; a number that is there already changes nothing.
pred insert : +int × +bst × −bst
insert(x, leaf, node(leaf, x, leaf)) :- 0
insert(x, node(l, y, r), node(m, y, r)) :- x < y . insert(x, l, m) . 0
insert(x, node(l, y, r), node(l, y, m)) :- x > y . insert(x, r, m) . 0
insert(x, node(l, x, r), node(l, x, r)) :- 0

pred insert_all : +list(int) × +bst × −bst
insert_all([], t, t) :- 0
insert_all([x | xs], t, u) :- (∃m:bst) insert(x, t, m) . insert_all(xs, m, u) . 0

pred in_order : +bst × −list(int)
in_order(leaf, []) :- 0
in_order(node(l, x, r), e) :- (∃a:list(int)) (∃b:list(int)) in_order(l, a) . in_order(r, b) . listkit::append(a, [x | b], e) . 0

pred depth_of : +bst × −int
depth_of(leaf, 0) :- 0
depth_of(node(l, _, r), d) :- (∃a:int) (∃b:int) (∃m:int) depth_of(l, a) . depth_of(r, b) . numkit::max(a, b, m) . (d = m + 1) . 0

P₀ = (∃t:bst) once insert_all([5, 2, 8, 1, 9, 3], leaf, t) . tree⟨t⟩ . (∃e:list(int)) once in_order(t, e) . elements⟨e⟩ . (∃d:int) once depth_of(t, d) . depth⟨d⟩ . 0
```

## 19. Taking text apart: words and lines

`textkit` of the library splits, joins, searches and trims text. Here the lines of a small file of
settings are cut at the first `:`, and a line without one is left out. `textkit::cut` fails where there
is none, so the choice is a negated `contains`.

What the library does not have, a program does on the list of `textkit::codes`, the numbers of the
characters, with an ordinary recursion over a list. A walk with `string::code(T, I, N)` does as well from
`1.0.0-beta.17` on; before, it counts from the front at each call, so on a long text it takes time with the
square of the length.

```kl1
% events: settings!cons(pair("name","Ada Byron"),cons(pair("born","1815"),nil)) words!3 number!some(1815) number!none ✓
:- include(textkit).
:- include(listkit).
:- ext settings : ch(list(pair(string, string))), words : ch(int), number : ch(option(int)).

main :- T = "name:  Ada Byron\r\n# no colon\nborn: 1815\n",
    once textkit::lines(T, Ls), once pairs(Ls, Ps), settings ! Ps,
    once textkit::words(" one two\tthree ", Ws), once listkit::length(Ws, N), words ! N,
    once number_of("1815", A), number ! A, once number_of("18x5", B), number ! B.

:- pred pairs(+list(string), -list(pair(string, string))).
pairs([], []).
pairs([L | Ls], [pair(K, V) | Ps]) :- textkit::cut(L, ":", K, W), textkit::trim(W, V), pairs(Ls, Ps).
pairs([L | Ls], Ps) :- not textkit::contains(L, ":"), pairs(Ls, Ps).

% The natural number that the text writes in digits, if it does.
:- pred number_of(+string, -option(int)).
number_of(T, some(N)) :- T \== "", textkit::codes(T, Cs), digits(Cs, 0, N).
number_of(_, none).
:- pred digits(+list(int), +int, -int).
digits([], N, N).
digits([C | Cs], A, N) :- C >= 48, C =< 57, digits(Cs, 10 * A + C - 48, N).
```

`number_of` has `none` as its last answer in every case, so ask it with `once`. A line that comes over TCP
in pieces is cut in the same way: keep the text without a line feed, put what comes next behind it, and
take off what `textkit::cut` gives.
