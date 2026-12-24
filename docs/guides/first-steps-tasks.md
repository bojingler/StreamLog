# First steps, part 2: tasks

[Part 1](first-steps.md) · part 2 · [part 3](first-steps-knowledge.md) · [part 4](first-steps-systems.md)

The program of part 1 answers one question after the other. Here several things happen at the
same time. You will start tasks, let them talk to each other, and build a desk that sells the
seats of a ferry. On the way there is a mistake that a test finds only when it is lucky, and a
tool that finds it always.

## Two searches at once

A **task** carries out a procedure by itself, while others do the same. `spawn` starts one.
Tasks share no variables: what one of them finds, the others do not see, so nothing can
change under their hands. A task has to hand its result over, and the simplest way is a
**future**, a place for one value that will be there later. Save this as `both.kl1`, next to
the `network.kl1` of part 1:

```kl1 both.kl1
% events: best!route(185,cons(alva,cons(dunn,cons(cray,cons(eday,nil))))) best!route(160,cons(eday,cons(alva,cons(brim,nil)))) ✓

:- include("network.kl1").
:- data answer = route(int, list(port)) | no_route.
:- ext best : ch(answer).

:- proc quickest(+port, +port, prom(answer)).
quickest(From, To, Found) :-
    S = all(route(M, Ports) : way(From, To, [From], M, Ports)),
    if set::min(S, Best) then Found := Best else Found := no_route.

main :-
    new A : fut(answer), new B : fut(answer),
    spawn quickest(alva, eday, A!), spawn quickest(eday, brim, B!),
    wait(A, X), best ! X, wait(B, Y), best ! Y.
```

```console
$ streamlog run both.kl1
best!route(185,cons(alva,cons(dunn,cons(cray,cons(eday,nil)))))
best!route(160,cons(eday,cons(alva,cons(brim,nil))))
```

`new A : fut(answer)` makes a future. `wait(A, X)` waits until it has its value, and any
number of tasks may do that. The right to give the value is a thing of its own, written `A!`
and called a **promise**. `main` hands it to the task it starts; the parameter there has the
type `prom(answer)`, and `Found := Best` keeps the promise. The two searches may end in
either order. `main` asks for `A` first and for `B` second, so the output is the same in every
run.

A promise is kept exactly once. That is no advice but a rule that the checker enforces, on
every path through the program, because someone may be waiting for the value. Suppose the
case without a way is forgotten:

```kl1 forgot.kl1
% expect-error: every promise is used exactly once on each path

:- include("network.kl1").
:- ext best : ch(int).

:- proc quickest(+port, +port, prom(int)).
quickest(From, To, Found) :-
    S = all(M : way(From, To, [From], M, _)),
    if set::min(S, Best) then Found := Best else true.

main :- new A : fut(int), spawn quickest(alva, eday, A!), wait(A, X), best ! X.
```

```console
$ streamlog check forgot.kl1
forgot.kl1:9:8: clause of quickest: the branches of `if` do not use the same write capabilities (Found): every promise is used exactly once on each path (if)
  9 |     if set::min(S, Best) then Found := Best else true.
    |        ^
```

(`true` is the process that does nothing. `% expect-error:` makes a test of a program that
has to be refused; the text must occur in the message.)

## A task that keeps something: the desk

A ferry has ten seats, and a desk sells them. The number of free seats changes, and two
clients must not both get the last one. In StreamLog the desk is a task, and the number is
an argument of its procedure. No other task can read it or change it: whoever wants a seat
sends the desk a message, and the desk takes one message after another. So there is nothing to
lock. Save this as `desk.kl1`:

```kl1 desk.kl1
% events: says!booked(4) says!full(4) says!booked(0) δ

:- data reply = booked(int) | full(int).
:- data request = book(int, ch(reply)).
:- ext says : ch(reply).

% The desk: it owns the number of free seats.
:- proc desk(+ch(request), +int).
desk(In, Free) :- In ? R, serve(R, In, Free).

:- proc serve(+request, +ch(request), +int).
serve(book(N, Back), In, Free) :- N =< Free | Back ! booked(Free - N), desk(In, Free - N).
serve(book(_, Back), In, Free) :- Back ! full(Free), desk(In, Free).

main :-
    new Desk : ch(request, 8), spawn desk(Desk, 10),
    new Back : ch(reply, 1),
    Desk ! book(6, Back), Back ? A, says ! A,
    Desk ! book(5, Back), Back ? B, says ! B,
    Desk ! book(4, Back), Back ? C, says ! C.
```

- `new Desk : ch(request, 8)` makes a channel inside the program. It holds up to 8 messages.
  Whoever sends to a full one waits until there is room, so a fast sender cannot run far
  ahead of a slow receiver. Messages come out in the order in which they went in.
- A request carries the channel for its answer, `Back`. A channel is a value like any other
  and may be sent.
- `serve` has two clauses. A process does not search: it takes the first clause whose head
  fits and whose **guard**, the condition before `|`, holds, and stays with it. The checker
  makes sure that some clause fits every request.

## Nobody says stop: a deadlock

```console
$ streamlog run desk.kl1
says!booked(4)
says!full(4)
says!booked(0)
streamlog: deadlock: 1 task remains, and none can move
  task 0.s0: waitc(Desk#0) at a receive in `desk`
    the mailbox of `Desk#0` holds 0 of 8 messages
```

The three answers are right, and then something is wrong. `main` has come to its end, and the
desk is still waiting for the next request, which nobody can send. No task can move any more:
that is a **deadlock**. A run does not hang then. It ends, with exit status 2 and a report of
every task that is left: where it stands, and what it waits for. `task 0` would be `main`, and
`0.s0` is the first task that `main` spawned. In a trace a deadlock is written `δ`, where a
run that came to its end has `✓`; it stands in the first line of `desk.kl1`, and it is what we
want to get rid of.

## Two clients, and a mistake

The desk needs a request that ends it, and a desk with one client is no desk. So here is
`sales.kl1`, a file without `main`, with a third clause for the desk and a client that books
once and keeps a promise with the answer:

```kl1 sales.kl1
:- data reply = booked(int) | full(int).
:- data request = book(int, ch(reply)) | close.
:- ext says : ch(reply).

% The desk: it owns the number of free seats.
:- proc desk(+ch(request), +int).
desk(In, Free) :- In ? R, serve(R, In, Free).

:- proc serve(+request, +ch(request), +int).
serve(book(N, Back), In, Free) :- N =< Free | Back ! booked(Free - N), desk(In, Free - N).
serve(book(_, Back), In, Free) :- Back ! full(Free), desk(In, Free).
serve(close, _, _).

% A client: one booking. It keeps its promise with what the desk says.
:- proc client(+ch(request), +int, prom(reply)).
client(Desk, N, Said) :- new Back : ch(reply, 1), Desk ! book(N, Back), Back ? R, Said := R.
```

`main` starts two clients and closes the desk when they are done. The second client was
started last, so when that one is done, the first is done too. Save this as `early.kl1`:

```kl1 early.kl1
:- include("sales.kl1").

main :-
    new Desk : ch(request, 8), spawn desk(Desk, 10),
    new A : fut(reply), new B : fut(reply),
    spawn client(Desk, 6, A!), spawn client(Desk, 5, B!),
    wait(B, Y), Desk ! close, wait(A, X),
    says ! X, says ! Y.
```

Run it, and it works: one client gets its seats, and the other hears that there are too few.
Run it again, and it works again, perhaps the other way round. It is wrong all the same. While
this page was written it ran sixty times on an Apple M4 Max, and one of the sixty runs ended
in a deadlock.

`streamlog ref explore` does not try its luck. It runs a small program on the reference
machine in **every** order in which its tasks can take turns:

```console
$ streamlog ref explore early.kl1
early.kl1: every run explored: 4473 states, 12943 transitions
traces of the runs that end:
  says!booked(4) says!full(4) ✓
  says!full(5) says!booked(5) ✓
  δ
deadlocks, each with a shortest way to it:
  δ
    main (task 0) starts desk (task 0.s0)
    main (task 0) starts client (task 0.s1)
    main (task 0) starts client (task 0.s2)
    client (task 0.s2) sends book(5,Back@0.s2#3) on Desk@0#0
    desk (task 0.s0) receives book(5,Back@0.s2#3) from Desk@0#0
    desk (task 0.s0) sends booked(5) on Back@0.s2#3
    client (task 0.s2) receives booked(5) from Back@0.s2#3
    client (task 0.s2) keeps the promise B@0#2! := booked(5)
    main (task 0) sends close on Desk@0#0
    desk (task 0.s0) receives close from Desk@0#0
    desk (task 0.s0) ends
    client (task 0.s1) sends book(6,Back@0.s1#3) on Desk@0#0
    client (task 0.s2) ends
    deadlock: 2 tasks remain, and none can move
      task 0: waitf(A@0#1) at `wait A@0#1(X) . says⟨X⟩ . says⟨booked(5)⟩ . 0`
        `A@0#1` is unresolved; task 0.s1 owns `A@0#1!`
      task 0.s1: waitc(Back@0.s1#3) at `Back@0.s1#3(R) . (A@0#1! := R) . 0`
        the mailbox of `Back@0.s1#3` holds 0 of 1 messages
runs that never end: none
```

These are all the runs there are, and the third is a deadlock. Below it stands a shortest way
that leads there. A task has the name of the procedure it was started with and a number, and a
name such as `Desk@0#0` is the channel `Desk` that task 0 made. Read the lines from top to
bottom: the second client books and gets its answer, `main` sends `close`, the desk takes it
and ends, and only then does the first client send its booking, to nobody. Then come the tasks
that are left, each with what it waits for: `main` for a promise that the first client holds,
and that client for an answer that no one will give. Started first is not done first. A task
may be slow at any moment, for a reason that is not in the program.

## The repair

`main` has to wait for both promises before it closes the desk. Save this as `seats.kl1`:

```kl1 seats.kl1
% events: says!booked(4) says!full(4) ✓
% events: says!full(5) says!booked(5) ✓

:- include("sales.kl1").

main :-
    new Desk : ch(request, 8), spawn desk(Desk, 10),
    new A : fut(reply), new B : fut(reply),
    spawn client(Desk, 6, A!), spawn client(Desk, 5, B!),
    wait(A, X), wait(B, Y), Desk ! close,
    says ! X, says ! Y.
```

```console
$ streamlog ref explore seats.kl1
seats.kl1: every run explored: 3345 states, 9635 transitions
traces of the runs that end:
  says!booked(4) says!full(4) ✓
  says!full(5) says!booked(5) ✓
deadlocks: none
runs that never end: none
$ streamlog test seats.kl1
ok   seats.kl1 (16 runs; every run explored, 3345 states)
1 of 1 files passed
```

`streamlog test` explores too: after its sixteen runs it goes through the others, up to 5,000 states,
and with the first version it fails and shows the deadlock.

No deadlock is left. There are still two results, and that is right: the client whose
request comes first gets its seats, and nobody has said which that is. A program whose tasks
compete has several correct runs, and the test lists them, one `% events:` line for each.
`ref explore` tells you which lines you need.

It explores small programs: the number of orders grows quickly with the tasks. So let it look
at a small version, with two clients, and run the large one with `streamlog run`.

**What you may rely on.** Messages of one channel come out in the order in which they were
sent. Every task that can move gets its turn at some time. The result of `once`, `if` and
`all` does not depend on what other tasks do. Everything else about the order of two tasks is
open, unless one waits for the other.

## When a task fails

A predicate that finds nothing makes a search go back. A process has no way back. If its
`once` finds no answer, the task has **failed**, and it is removed:

```kl1 unlucky.kl1
% events: err(fail) err(poisoned(fail)) ✓

:- include("network.kl1").
:- ext best : ch(int).

:- proc quickest(+port, +port, prom(int)).
quickest(From, To, Found) :-
    S = all(M : way(From, To, [From], M, _)), once set::min(S, Best), Found := Best.

main :- new A : fut(int), spawn quickest(alva, fara, A!), wait(A, X), best ! X.
```

```console
$ streamlog run unlucky.kl1
err(fail)
err(poisoned(fail))
streamlog: completed with errors
```

There is no way from `alva` to `fara`, and `once` had to have an answer: `err(fail)`. The
task still had the promise of `A`. A promise that nobody can keep any more is **poisoned**, so
that `main`, which waits for it, does not wait for ever: it learns of the failure and fails
too, `err(poisoned(fail))`. The first `err` names the cause, the others follow from it. The
exit status is 1.

Where an answer may be missing, ask with `if`, as `both.kl1` does. For the failures that you
did not foresee there are groups, in [part 4](first-steps-systems.md).

## Read on: the tasks of 0.2

[`bank.kl1`](../../examples/bank.kl1) is the desk once more: an account owns a balance and
serves deposits and withdrawals. Three clients deposit at the same time, and each keeps a
promise when it has made its last deposit. `main` waits for the three and then makes its own
requests. Although the deposits arrive in any order, the test has only one `% events:` line.
Find out why. (What do the clients do, and what does nobody print?)

```console
$ streamlog run examples/bank.kl1
statement!refused(240)
statement!paid(120)
statement!paid(120)
```

[`sieve.kl1`](../../examples/sieve.kl1) finds prime numbers with a chain of tasks. Each takes
the first number that reaches it as its prime, reports it, and starts the next task; from then
on it passes on only what its prime does not divide. Read `filter` first, which starts a
stage, and then `sift`, which is the stage at work. The number of tasks is not written
anywhere: the chain grows as long as numbers come through.

```console
$ echo 'limit 30' | streamlog run examples/sieve.kl1
primes!2
primes!3
primes!5
primes!7
primes!11
primes!13
primes!17
primes!19
primes!23
primes!29
```

After these, [`quicksort.kl1`](../../examples/quicksort.kl1) has the same algorithm once as a
predicate and once as tasks, [`tree.kl1`](../../examples/tree.kl1) adds up a tree with a
future for every branch, and in [`hamming.kl1`](../../examples/hamming.kl1) three streams are
merged in order.

**Things to try.** Give `seats.kl1` a third client, and look at its traces again. Let a
client book one seat after another until the desk is full. In `early.kl1`, wait for `A`
instead of `B` before the desk is closed: is that better?

Next: [part 3, knowledge](first-steps-knowledge.md).
