# StreamLog idioms

Every program here is complete. It passes `streamlog check`, and every run on both
machines prints exactly the trace in its `% events:` line (the output of `--trace`,
joined by spaces). The repository's test suite checks this, so the programs stay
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

There is no channel closing; the data type carries the end of the stream. The consumer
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
predicate: all-output and function-free (see the streamlog-bulk-queries skill).
The template may build terms (`link(X, Y2)`); the clauses may not.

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
only, so `{X}` is rejected; `set::insert(X, {}, S)` builds it.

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
refused as unreachable, with a note on the spelling, and `streamlog check` warns that
`clse` occurs only once in its clause.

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
