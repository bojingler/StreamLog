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
8. Counting with integers
9. Generic predicates, folds over a set, and rationals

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
branches with a pure predicate in an `if`, because an equation such as `M = item(N)` in a
procedure would make the task fail on `stop`. One producer and one consumer on a FIFO
mailbox give a fixed order.

```kl1
% events: out!1 out!2 out!3 ✓
:- data msg = item(int) | stop.
:- ext out : ch(int).

:- pred item_of(+msg, -int).
item_of(M, N) :- M = item(N).

:- proc producer(+ch(msg)).
producer(C) :- C ! item(1), C ! item(2), C ! item(3), C ! stop.

:- proc consumer(+ch(msg)).
consumer(C) :- C ? M, if item_of(M, N) then out ! N, consumer(C) else true.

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

:- pred reply_to(+req, -ch(int)).
reply_to(M, R) :- M = get(R).

:- proc handle(+ch(int), +int).
handle(R, N) :- R ! N.

:- proc server(+ch(req), +int).
server(Inbox, N) :- Inbox ? M,
    if reply_to(M, R) then spawn handle(R, N), server(Inbox, N) else true.

:- proc client(+ch(req), prom(int)).
client(Inbox, Done) :- new Reply : ch(int, 1), Inbox ! get(Reply), Reply ? V, out ! V, Done := V.

main :- new Inbox : ch(req, 4), spawn server(Inbox, 7),
        new D1 : fut(int), new D2 : fut(int),
        spawn client(Inbox, D1!), spawn client(Inbox, D2!),
        wait(D1, X1), wait(D2, X2), Inbox ! quit.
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

## 8. Counting with integers

Arithmetic is done by built-in predicates with an output, so a range of numbers is a
recursive predicate that stops by a test, and `all` collects it. A sum over a set is a
recursion that takes the least element away until the set is empty. A test in an `if`
chooses a branch. Built-ins compute from their `+` arguments, so bind those first.

```kl1
% events: range!{1,2,3,4,5} sum!15 large!yes ✓
:- data answer = yes | no.
:- ext range : ch(set(int)).
:- ext sum : ch(int).
:- ext large : ch(answer).
:- pred between(+int, +int, -int).
between(L, H, X) :- ord::le(L, H), X = L.
between(L, H, X) :- ord::lt(L, H), int::add(L, 1, M), between(M, H, X).
:- pred total(+set(int), -int).
total(S, T) :- S = {}, T = 0.
total(S, T) :- set::min(S, X), set::insert(X, {}, One), set::diff(S, One, R),
               total(R, U), int::add(X, U, T).
main :- S = all(X : between(1, 5, X)), range ! S, once total(S, T), sum ! T,
        if ord::lt(10, T) then large ! yes else large ! no.
```

`{X}` would not be accepted: a set written in a program holds values only, so a set with
a variable is built with `set::insert`. `set::min` has no answer for the empty set, so
the second clause of `total` simply does not apply there.

## 9. Generic predicates, folds over a set, and rationals

A predicate whose signature mentions a type parameter is checked once and used at every
type: `len` below counts a list of integers and a list of strings. The prelude gives
`list`, `option` and `pair`. `set::to_list` lists a set in canonical order, and every fold
(a sum, a product, a mean) is a recursion over that list. Rationals are exact and their
built-ins say which type a literal has: `rat::div(1, 2, H)` reads `1` and `2` at `rat`.

```kl1
% events: count!3 count!2 total!6 mean!2 half!1/2 ✓
:- ext count : ch(int).
:- ext total : ch(int).
:- ext mean : ch(rat).
:- ext half : ch(rat).
:- pred len(+list('a), -int).
len(L, N) :- L = nil, N = 0.
len(L, N) :- L = cons(_H, T), len(T, M), int::add(M, 1, N).
:- pred sum(+list(int), -int).
sum(L, S) :- L = nil, S = 0.
sum(L, S) :- L = cons(H, T), sum(T, U), int::add(H, U, S).
main :- once set::to_list({3, 1, 2}, L), once len(L, N), count ! N,
        once len(cons("a", cons("b", nil)), M), count ! M,
        once sum(L, S), total ! S,
        once rat::make(S, N, Q), mean ! Q,
        once rat::div(1, 2, H), half ! H.
```

Where nothing says which type a term has, write it: `len(nil, N)` alone is rejected as an
*open instance*, and `len((nil : list(int)), N)` is accepted. Inside the clauses of `len`,
`'a` is a type of its own: `len` cannot compare its elements. A predicate that does
compare or collect them marks its parameter name-free, `''a` (or `⋄α`), as the built-ins
do: `pred same(+''a, +''a)` may call `ord::eq`.
