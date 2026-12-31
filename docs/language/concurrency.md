# Tasks, channels and failure

A running program is a set of **tasks**. Each has variables of its own, and no other task sees them. Tasks send messages through **channels**, hand each other results through
**futures**, and join their work in **groups**. This page shows how each of them begins and ends, who holds a promise at which moment, and what a failure reaches. The rules are
those of §3 of the [specification](../../spec/foundation_specification.md); their names stand in brackets.

## The life of a task

```mermaid
stateDiagram-v2
    [*] --> Running: main, spawn, group
    Running --> Searching: once, if or all asks a predicate
    Searching --> Running: the search has its result
    Running --> Waiting: nothing to receive, no room to send, no value yet
    Waiting --> Running: it is there, or never can be
    Running --> Ended: nothing is left to do
    Running --> Failed: a step has no way on
    Searching --> Failed: once finds no answer
    Running --> Removed: a member of its group failed
    Searching --> Removed: a member of its group failed
```

- **`spawn q(…)`** makes a new task and goes on at once; nobody waits for the new one (R-SPAWN). **`group W! q(…)`** does the same and puts it into a new group (R-GROUP).
- **A search belongs to its task.** It takes its steps one by one, so a long search holds up no other task (R-SEARCH). What a search is, is on the page [search.md](search.md).
- **A waiting task is woken** when what it waits for is there, and also when it can never come any more: then it goes on with an error or an else-branch, and not into silence (R-WAKE).
- **Every task gets its turn.** The scheduler is fair (§3.7): a task that can go on is not passed over for ever.
- When no task is left, the run ends with `✓`. When tasks are left and none can ever move, it ends with `δ`, a **deadlock**, and a report that names each task and what it waits for. Two tasks that wait for each other while a third goes on, or while the run waits for input, are stuck as well, but no report comes: `streamlog run --inspect <ms>` shows
  where every task stands.

## The life of a channel

`new C : ch(T, 4)` makes a channel with room for four messages. It has a send end `C⁺` and a receive end `C⁻`, which are values and can be handed on; a task that holds plain `C` has both.
Three things change independently of each other:

```mermaid
stateDiagram-v2
    state "messages" as M {
        [*] --> Empty
        Empty --> Holding: a message is sent
        Holding --> Empty: the last one is received
        Holding --> Full: the last place is taken
        Full --> Holding: a message is received
    }
    state "the way in" as I {
        [*] --> Writable
        Writable --> Closed: no task can reach a send end any more
    }
    state "the way out" as O {
        [*] --> Readable
        Readable --> Abandoned: no task can reach a receive end any more
    }
```

Nobody calls a function to close a channel. It *is* closed as soon as no task can send on it any more, and it stays so. (`C ! close` in some examples is an ordinary message with a name of their own.)

| | What happens |
| --- | --- |
| send, and there is room | the message goes in (R-SEND) |
| send, and it is full | the sender waits (R-SEND-BLK) |
| send, and the channel is abandoned | the sender fails with `closed` (R-SEND-GONE). Where a receive end still lies in a place that no task can reach, the message may also be dropped and the sender goes on; it never waits, and that does not go on for ever |
| receive, and a message is there | the oldest one is taken (R-RECV) |
| receive, nothing there, not closed | the receiver waits (R-RECV-EMPTY) |
| receive, nothing there, closed: **the end of the stream** | `on C ? X then … else …` takes its `else` (R-ON-END); a plain receive fails with `closed` (R-RECV-END) |
| the same, but a task that could send had failed | both fail with `poisoned(e)` (R-ON-ERR, R-RECV-END) |

The channels of the environment, declared with `ext`, are different: a send never waits, and they are never closed. What the outside can do with them is in [host-protocol.md](../reference/host-protocol.md).

## The life of a future

```mermaid
stateDiagram-v2
    [*] --> Unresolved: new A
    Unresolved --> Value: whoever holds A! binds it
    Unresolved --> Poisoned: the holder fails or is removed, or the promise is lost
    Value --> [*]
    Poisoned --> [*]
```

`new A : fut(int)` makes a future and, with it, one **promise** `A!`: the right and the duty to give it a value. Everybody may hold `A` and wait for it. Only one holds `A!`.
`wait(A, X)` gives the value, and fails with `poisoned(e)` if none will ever come.

## Who holds the promise

A promise is held in exactly one place at every moment: by a task, by a message in a mailbox, or by a group. It moves with a call, with `spawn`, and with a message. The checker refuses a
program that would copy it or forget it ([modes.md](modes.md)). In this program it goes through four hands:

```kl1 reply.kl1
% events: out!25 ✓
:- ext out : ch(int).

% A question is a number together with the promise of its answer.
:- proc server(+rcv(int ; prom(int))).
server(In) :- on In ? (N ; Reply) then spawn work(N, Reply), server(In) else true.

:- proc work(+int, prom(int)).
work(N, Reply) :- Reply := N * N.

:- proc client(+snd(int ; prom(int))).
client(Ask) :- new A : fut(int), Ask ! (5 ; A!), wait(A, X), out ! X.

main :- new Q : ch(int ; prom(int), 1), spawn server(Q⁻), client(Q⁺).
```

```mermaid
sequenceDiagram
    participant C as client
    participant Q as mailbox of Q
    participant S as server
    participant W as worker
    Note over C: new A<br/>the client holds A!
    C->>Q: 5 with A!
    Note over Q: the message holds A!
    Note over C: waits for A
    Q->>S: 5 with A!
    Note over S: the server holds A!
    S->>W: spawn work(5, A!)
    Note over W: the worker holds A!
    W-->>C: A! := 25
    Note over C: goes on with 25
```

Wherever the promise is lost on the way, the client hears of it instead of waiting for ever:

| What goes wrong | What the client's `wait` gives |
| --- | --- |
| the server ends with the message still in the mailbox | `poisoned(dropped)` |
| the server or the worker fails while it holds the promise | `poisoned(e)`, with the error of that task |
| the holder is removed because a member of its group failed | `poisoned(aborted)` |

And if the server had gone before the client sent, the sending itself fails with `closed`. Both can happen here, and the test names both:

```kl1
% events: err(poisoned(dropped)) ✓
% events: err(closed) ✓
:- ext out : ch(int).

% This server ends without a look into its mailbox.
:- proc server(+rcv(int ; prom(int))).
server(_) :- true.

:- proc client(+snd(int ; prom(int))).
client(Ask) :- new A : fut(int), Ask ! (5 ; A!), wait(A, X), out ! X.

main :- new Q : ch(int ; prom(int), 1), spawn server(Q⁻), client(Q⁺).
```

This is what Theorem 3 of the specification says: a future is bound at most once, by the one who holds its promise, and as long as it has no value the promise is held somewhere. It is proved in Lean, about the
language. It does *not* say that the holder gets round to it: a holder that itself waits for ever keeps the client waiting, and if nothing else can move, the run ends in a deadlock and says so.

## What a failure reaches

A task fails when a step has no way on: `once` finds no answer, an equation does not hold, a stream has ended, a future is poisoned. The task is gone then, and this follows from it (R-ERROR):

```mermaid
%%{init: {"flowchart": {"wrappingWidth": 420}}}%%
flowchart TB
    fail["a task fails with error e"]
    fut["every promise it still held:<br/>that future is poisoned with e"]
    chan["every channel on which it could send:<br/>marked with e"]
    waiter["who waits for the future<br/>fails with poisoned(e)"]
    reader["who receives gets all messages first,<br/>then fails with poisoned(e) at the end of the stream"]
    grp{"is it in a group?"}
    err["the run shows err(e)<br/>and will not end with status 0"]
    caught["the run shows caught(e),<br/>which is no error of the run"]
    others["the other members are removed,<br/>those of groups below it too:<br/>their promises are poisoned with aborted"]
    outcome["when the last one is gone,<br/>the future of the group gets std::failed(e)"]
    sup["who waits for that decides:<br/>start again, make up for it, go on"]
    fail --> fut --> waiter
    fail --> chan --> reader
    fail --> grp
    grp -- no --> err
    grp -- yes --> caught --> others --> outcome --> sup
```

A failure goes no further than that. Tasks that share neither a future, nor a channel, nor a group with the failed one notice nothing, and a failed group is, for the groups above and beside it, a task that has ended.

```kl1
% events: caught(fail) says!std::failed(std::fail) ✓
:- ext says : ch(std::outcome).

:- pred half(+int, -int).
half(N, H) :- N mod 2 == 0, H = N div 2.

:- proc player(+int).
player(N) :- once half(N, _).

:- proc team(+list(int)).
team([]).
team([N | Rest]) :- spawn player(N), team(Rest).

main :- new End : fut(std::outcome), group End! team([4, 5]), wait(End, How), says ! How.
```

If all goes well, the outcome is `std::done`, and it comes when the *last* member has ended, those included that members have spawned.

## What you may rely on, and what not

- Messages of one channel come out in the order in which they went in.
- The result of `once`, `if` and `all` does not depend on what other tasks do.
- Everything else about the order of two tasks is open, unless one waits for the other. `streamlog ref explore` runs a program with few states in every order ([testing.md](../reference/testing.md#every-interleaving)).
- Time plays no part in the language. A time limit is a message from the clock of the host, and the program says what it does with it ([standard-library.md](../reference/standard-library.md)).

Programs of `examples/` that use all this: [`pipeline.kl1`](../../examples/pipeline.kl1), [`hub.kl1`](../../examples/hub.kl1), [`workflow.kl1`](../../examples/workflow.kl1), and [`knowledge/agent.kl1`](../../examples/knowledge/agent.kl1).
