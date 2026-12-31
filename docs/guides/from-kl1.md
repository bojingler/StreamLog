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
| A shared logic variable, bound by one goal and read by another | a future: `new F : fut(int)`, `F! := V`, `wait(F, V)` | The write capability `F!` is linear: one owner, one assignment, and the checker proves it. It can travel in a message, `C ! (M ; F!)` |
| A stream `[M \| Ms]` with an open tail | a channel `ch(msg)` of a given capacity | A full channel makes its sender wait: streams have back-pressure |
| `merge/3` | several senders on one channel | The order between senders is the scheduler's, which is fair; the stream ends when the last sender has let go |
| The end of a stream, `[]` | the channel closes when no task holds its send end `C⁺` any more; `on C⁻ ? X then … else …` takes the `else` there | Nobody closes a channel by hand; a message such as `stop` serves as well |
| A process with state, `p([M \| Ms], S) :- … p(Ms, S1).` | `p(In, S) :- In ? M, … p(In, S1).` | |
| Failure of a goal | `err(fail)`: the task is removed, the futures it owned report the failure to whoever waits on them, and a stream it could still write to reports it at its end | A partner learns of it instead of waiting for ever |
| The shoen that contains a failure | `group W! p(…)`: the call and every task it creates are members; `W` says how they ended | A failure removes the other members and nothing outside. A group cannot be stopped, resumed or given a budget from outside |
| Perpetual suspension | a deadlock, reported with what each task waits on (status 2) | |
| `@priority`, `@node` | none; `@gpu all` places bulk queries on a device | The scheduler is fair by contract (§5, F1–F6) |
| No search | pure predicates with backtracking, run by `once`, `if` and `all` inside a procedure | Search is encapsulated: it binds nothing outside the query until it has an answer |

## A stream between two processes

A KL1 stream is a list whose tail the producer binds as it goes, and `[]` ends it. Here it
is a channel with two ends. The producer gets the send end `C⁺` and the consumer the receive
end `C⁻` (`C^+` and `C^-` in ASCII), and the stream ends when no task holds the send end any
more: here when `gen` comes to its last clause, which does not hand it on.

```kl1
% events: out!55 ✓
:- ext out : ch(int).
:- proc gen(+int, +int, +snd(int)).
gen(I, N, C) :- I =< N | C ! I, gen(I + 1, N, C).
gen(_, _, _).
:- proc sum(+rcv(int), +int).
sum(C, S) :- on C ? X then sum(C, S + X) else out ! S.
main :- new C : ch(int, 2), (gen(1, 10, C⁺) | sum(C⁻, 0)).
```

The channel holds two messages: the producer runs ahead of the consumer by at most two,
and then waits. `|` runs both sides as tasks of their own.

A channel may also be used through its one name `C`, of type `ch(int)`, which sends and
receives. Such a channel does not close while a task waits on it, and its stream then ends
with a message of the data type, `item(int) | stop`; `examples/sieve.kl1` is written so.

## Merging without merge

Two producers send on one channel. The order in which their messages arrive depends on the
schedule, so the consumer must not depend on it: here it adds them. It need not know how
many producers there are, since the stream ends when both have let go of it.

```kl1
% events: out!39 ✓
:- ext out : ch(int).
:- proc gen(+int, +int, +snd(int)).
gen(I, N, C) :- I =< N | C ! I, gen(I + 1, N, C).
gen(_, _, _).
:- proc sum(+rcv(int), +int).
sum(C, S) :- on C ? X then sum(C, S + X) else out ! S.
main :- new C : ch(int, 1), (gen(1, 3, C⁺) | gen(10, 12, C⁺) | sum(C⁻, 0)).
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
cannot bind `R` any more, and the checker refuses a program that could bind a future twice, or a clause that ends without binding it or passing it on. A task that fails while it owns a capability poisons the future: a task that waits
on it fails in turn, with `err(poisoned(fail))`, instead of waiting for ever.

## A shoen: a group of tasks

A shoen runs a goal, contains its failure and reports on a stream what became of it. Here
that is a **group**: the call and every task it creates are its members, and when the last
one has gone, the group binds a future to `std::done` or to `std::failed(E)`.

```kl1
% events: out!50 caught(fail) out!-1 ✓
:- ext out : ch(int).
:- proc share(+int, +int).
share(X, N) :- out ! X div N.
:- proc guarded(+int, +int).
guarded(X, N) :- new W : fut(std::outcome), group W! share(X, N), wait(W, O), report(O).
:- proc report(+std::outcome).
report(std::done).
report(std::failed(_)) :- out ! -1.
main :- guarded(100, 2), guarded(100, 0).
```

The failure shows as `caught(fail)`, which is no error of the run. A failed member takes the
others with it, so a group ends as a whole. What KL1's shoen has besides, stopping and
resuming a group from outside, a budget of reductions and a priority, StreamLog has not.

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

- `docs/language/syntax.md`, *KL1-flavoured syntax*, for the whole grammar and how it maps to the
  core language of the specification.
- `examples/` for the classics of the line in StreamLog: the sieve as a chain of filter
  tasks, Hamming's problem from three streams, a bank account as a server, a ring and a
  tree of tasks; and with groups and closing channels a publish and subscribe hub and a
  workflow with a deadline.
- [First steps](first-steps.md), which builds a server up from its first message.
- The other guides: [from Prolog](from-prolog.md), [from actors](from-actors.md),
  [from Datalog](from-datalog.md).
