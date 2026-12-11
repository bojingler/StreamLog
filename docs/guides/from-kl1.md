# StreamLog for KL1 and GHC programmers

StreamLog comes from the line of the Fifth Generation project: KL1 on the PIM machines,
Guarded Horn Clauses and Flat GHC before it. A KL1 programmer will recognise the clauses,
the guards and the bar, the processes that recurse with their state as arguments, and the
syntax of the KL1-flavoured front end. What changed is how processes wait and talk to each
other, and that the search KL1 gave up is back, closed inside the processes that use it.

The programs below are complete. The repository's test suite runs each on both machines
and holds it to its `% events:` line, which lists what every run shows.

## The short version

| KL1 | StreamLog | Why |
| --- | --- | --- |
| `p(X) :- G \| B.` | `p(X) :- G \| B.` in a procedure's clause set | Clauses are tried in textual order; the first whose head matches and whose guard has an answer commits |
| `otherwise` | the last clause, without a guard | The checker proves that the clauses cover every value of the inputs |
| Passive unification in the head | patterns at `+` parameters | An input is ground when the procedure is called, so a match never waits |
| Suspension on an unbound variable | `C ? X` on a channel, `wait(F, X)` on a future | Waiting is written where it happens, and nowhere else |
| A shared logic variable, bound by one goal and read by another | a future: `new F : fut(int)`, `F! := V`, `wait(F, V)` | The write capability `F!` is linear: one owner, one assignment, and the checker proves it |
| A stream `[M \| Ms]` with an open tail | a channel `ch(msg)` of a given capacity | A full channel makes its sender wait: streams have back-pressure |
| `merge/3` | several senders on one channel | The order between senders is the scheduler's, and fair |
| The end of a stream, `[]` | a message of the data type, such as `stop` | Channels are not closed |
| A process with state, `p([M \| Ms], S) :- … p(Ms, S1).` | `p(In, S) :- In ? M, … p(In, S1).` | |
| Failure of a goal, and the shoen that catches it | `err(fail)`: the task is removed, the futures it owned report the failure to whoever waits on them | Shoen and meta-control are not part of the language |
| Perpetual suspension | a deadlock, reported with what each task waits on (status 2) | |
| `@priority`, `@node` | none; `@gpu all` places bulk queries on a device | The scheduler is fair by contract (§5, F1–F6) |
| No search | pure predicates with backtracking, run by `once`, `if` and `all` inside a procedure | Search is encapsulated: it binds nothing outside the query until it has an answer |

## A stream between two processes

A KL1 stream is a list whose tail the producer binds as it goes. Here it is a channel, and
the message `stop` marks its end. The consumer receives a message and hands it to a clause
set with a clause per form of the message.

```kl1
% events: out!55 ✓
:- data msg = item(int) | stop.
:- ext out : ch(int).
:- proc gen(+int, +int, +ch(msg)).
gen(I, N, C) :- I =< N | C ! item(I), gen(I + 1, N, C).
gen(_, _, C) :- C ! stop.
:- proc sum(+ch(msg), +int).
sum(C, S) :- C ? M, add(M, C, S).
:- proc add(+msg, +ch(msg), +int).
add(item(X), C, S) :- sum(C, S + X).
add(stop, _, S) :- out ! S.
main :- new C : ch(msg, 2), (gen(1, 10, C) | sum(C, 0)).
```

The channel holds two messages: the producer runs ahead of the consumer by at most two,
and then waits. `|` runs both sides as tasks of their own.

## Merging without merge

Two producers send on one channel. The order in which their messages arrive depends on the
schedule, so the consumer must not depend on it: here it adds them, and counts the stops to
know when both are done.

```kl1
% events: out!39 ✓
:- data msg = item(int) | stop.
:- ext out : ch(int).
:- proc gen(+int, +int, +ch(msg)).
gen(I, N, C) :- I =< N | C ! item(I), gen(I + 1, N, C).
gen(_, _, C) :- C ! stop.
:- proc sum(+ch(msg), +int, +int).
sum(C, Open, S) :- C ? M, add(M, C, Open, S).
:- proc add(+msg, +ch(msg), +int, +int).
add(item(X), C, Open, S) :- sum(C, Open, S + X).
add(stop, C, Open, S) :- Open > 1 | sum(C, Open - 1, S).
add(stop, _, _, S) :- out ! S.
main :- new C : ch(msg, 1), (gen(1, 3, C) | gen(10, 12, C) | sum(C, 2, 0)).
```

`streamlog ref explore` runs a program like this under every schedule and lists every
trace it can show; here there is one.

## A logic variable that one process binds: a future

```kl1
% events: out!49 ✓
:- ext out : ch(int).
:- proc square(+int, prom(int)).
square(X, R) :- R := X * X.
main :- new R : fut(int), spawn square(7, R!), wait(R, V), out ! V.
```

`R!` is the capability to bind `R`. Passing it to `square` moves it: the initial process
cannot bind `R` any more, and the checker refuses a program that binds a future twice or
never. A task that fails while it owns a capability poisons the future: a task that waits
on it fails in turn, with `err(poisoned(fail))`, instead of waiting for ever.

## Guards, and `otherwise`

```kl1
% events: out!neg out!zero out!pos ✓
:- data sign = neg | zero | pos.
:- ext out : ch(sign).
:- proc classify(+int).
classify(N) :- N < 0 | out ! neg.
classify(0) :- out ! zero.
classify(_) :- out ! pos.
main :- classify(-5), classify(0), classify(3).
```

The clauses are tried in their order, so the last one, without a guard, is `otherwise`. A
clause set that leaves a value uncovered is refused, with a call no clause would take; so is
a clause that earlier ones make unreachable.

## Perpetual suspension is a deadlock

```kl1
% events: out!1 δ
:- ext out : ch(int).
main :- new C : ch(int, 1), out ! 1, C ? X, out ! X.
```

The run ends with `δ` and status 2, and `streamlog run` prints what is left:

```text
streamlog: deadlock: 1 task remains, and none can move
  task 0: waitc(C#0) at a receive in the initial process
    the mailbox of `C#0` holds 0 of 1 messages
```

A run that waits for its environment is not a deadlock: it waits for input, and ends when
the input does (status 4).

## Search, which KL1 left out

A pure predicate may have several answers and is searched depth-first with backtracking,
as in Prolog. A process asks for the first answer with `once`, decides with `if`, or
collects every answer with `all`; the search binds nothing outside it until it has an
answer, so it never mixes with the committed choice around it.

```kl1
% events: out!7 out!8 ✓
:- include(numkit).
:- ext out : ch(int).
:- pred digit(-int).
digit(D) :- numkit::between(0, 9, D).
main :- once (digit(X), digit(Y), X + Y == 15, X * Y == 56), out ! X, out ! Y.
```

## Where to go next

- `docs/syntax.md`, *KL1-flavoured syntax*, for the whole grammar and how it maps to the
  core language of the specification.
- `examples/` for the classics of the line in StreamLog: the sieve as a chain of filter
  tasks, Hamming's problem from three streams, a bank account as a server, a ring and a
  tree of tasks.
- The other guides: [from Prolog](from-prolog.md), [from actors](from-actors.md),
  [from Datalog](from-datalog.md).
