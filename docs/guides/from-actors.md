# StreamLog for programmers of actors

An Erlang process, an Akka actor or a Go goroutine with its channels: StreamLog has the
same parts, tasks that share nothing and talk by messages, and makes three things explicit.
A mailbox is a **channel**: a value of its own, with a type and a capacity, that a task
creates and passes on. A one-shot answer is a **future** with exactly one writer. And when no task at all can move any more, the run ends and reports the **deadlock**
instead of hanging. (Tasks that are stuck while others go on are not reported.)

The programs below are in the KL1-flavoured syntax and complete. The repository's test
suite runs each on both machines and holds it to its `% events:` line, which lists what
every run shows.

## The short version

| Actors | StreamLog | Why |
| --- | --- | --- |
| `spawn(fun …)` | `spawn p(…)` | A task runs a procedure; it returns nothing to the spawner |
| A process's mailbox, its pid | a channel `new In : ch(req, 4)`, whose send end `In⁺` is passed to whoever may send | There is no `self()`: a task is addressed through the channels it was given |
| `Pid ! Msg` | `In ! M` | A full channel makes the sender wait: back-pressure is built in |
| `receive` with patterns | `In ? M`, then a clause set over the forms of `M` | Messages are taken in the order they came; there is no selective receive. Use one channel per protocol, or one data type with a constructor per kind of message |
| `receive … after T` | a timer of the library module `host` that sends on the same channel, `host::after`, or `host::alarm`, which can be cancelled | A task waits on one channel at a time, so the message and the deadline race there (`examples/workflow.kl1`) |
| Selecting over several channels | one channel with a constructor for each source | |
| `gen_server:call` | a request that carries a reply channel, `get(ch(int))`, or the promise of the answer, `In ! (get ; F!)` | A caller that waits on the promise learns it when the server fails; one that waits on a reply channel does not |
| A one-shot result, a promise | a future: `new F : fut(int)`, `F! := V`, `wait(F, V)` | One writer, one assignment, both checked before the run |
| State in the loop's arguments | the same: `counter(In, N + K)` | |
| A mailbox whose senders have all gone | the channel closes: `on In⁻ ? M then … else …` takes the `else` | Only a channel whose ends were handed out closes |
| `exit(Pid, kill)` | none: send a message that makes the task end | `examples/kv-server.kl1` puts a task beside each worker that fails when told to, and takes the group with it |
| A supervisor | `group W! p(…)`: the call and the tasks it creates; `wait(W, O)` gives `std::done` or `std::failed(E)` | A failure in the group removes its other members and nothing outside. What to do then, restarting included, the supervisor says itself |
| Links and monitors between single tasks | none | A task that fails is removed; futures it owned and streams it could still write to report the failure. More is a theme for after 1.0 |
| Files, sockets, the clock | the library module `host`; files and sockets only as far as the command line grants them | |
| Distribution across nodes | none; TCP connects programs, in text | Several machines are planned after 1.0 |
| Shared state | none | Messages are ground values; a channel may be sent, as a value |

## A server with state, request and reply

```kl1
% events: out!8 ✓
:- data req = add(int) | get(ch(int)) | stop.
:- ext out : ch(int).
:- proc counter(+ch(req), +int).
counter(In, N) :- In ? R, serve(R, In, N).
:- proc serve(+req, +ch(req), +int).
serve(add(K), In, N) :- counter(In, N + K).
serve(get(Back), In, N) :- Back ! N, counter(In, N).
serve(stop, _, _).
main :- new In : ch(req, 4), spawn counter(In, 0),
    In ! add(5), In ! add(3),
    new Back : ch(int, 1), In ! get(Back), Back ? V, out ! V,
    In ! stop.
```

The request `get` carries the channel to answer on. The client waits on that channel, and
the server, which takes its messages in order, has seen both additions before the request.
`stop` ends the server: that clause does not go on.

The same server with the two ends of its channel, and with the promise of an answer in each
message. Nobody stops it: it ends when its client has let go of the send end.

```kl1
% events: out!8 ✓
:- data req = add(int) | get.
:- ext out : ch(int).
:- proc counter(+rcv(req ; prom(int)), +int).
counter(In, N) :- on In ? (R ; Answer) then serve(R, Answer, In, N) else true.
:- proc serve(+req, prom(int), +rcv(req ; prom(int)), +int).
serve(add(K), Answer, In, N) :- Answer := N + K, counter(In, N + K).
serve(get, Answer, In, N) :- Answer := N, counter(In, N).
:- proc user(+snd(req ; prom(int))).
user(S) :- new A : fut(int), S ! (add(5) ; A!), new B : fut(int), S ! (add(3) ; B!),
    new C : fut(int), S ! (get ; C!), wait(C, V), out ! V.
main :- new In : ch(req ; prom(int), 4), spawn counter(In⁻, 0), user(In⁺).
```

The checker sees to it that no clause forgets a request: one of `serve` without `Answer`
would be refused. (A server that never comes to its answer, since it loops or waits, it does not find.) If the server failed, `wait(C, V)` would fail in turn, with
`err(poisoned(fail))`.

## Fan out, fan in

```kl1
% events: out!17 ✓
:- ext out : ch(int).
:- proc work(+int, prom(int)).
work(X, R) :- R := X * X + 1.
main :- new A : fut(int), new B : fut(int), new C : fut(int),
    spawn work(1, A!), spawn work(2, B!), spawn work(3, C!),
    wait(A, X), wait(B, Y), wait(C, Z), out ! X + Y + Z.
```

Each worker gets the capability to bind a future of its own. Whichever finishes first, the
results are read in the order they were asked for, and the sum is the same in every run.

## A pipeline

```kl1
% events: out!4 out!20 ✓
:- data msg = item(int) | stop.
:- ext out : ch(int).
:- proc double(+ch(msg), +ch(msg)).
double(In, Out) :- In ? M, step(M, In, Out).
:- proc step(+msg, +ch(msg), +ch(msg)).
step(item(X), In, Out) :- Out ! item(2 * X), double(In, Out).
step(stop, _, Out) :- Out ! stop.
:- proc print(+ch(msg)).
print(In) :- In ? M, show(M, In).
:- proc show(+msg, +ch(msg)).
show(item(X), In) :- out ! X, print(In).
show(stop, _).
main :- new A : ch(msg, 1), new B : ch(msg, 1), new C : ch(msg, 1),
    spawn double(A, B), spawn double(B, C), spawn print(C),
    A ! item(1), A ! item(5), A ! stop.
```

Each stage passes `stop` on and ends, so the whole pipeline ends when the last stage has
printed. With capacity 1, no stage runs more than one message ahead of the next.

## A supervisor

A worker runs in a group, and whoever started it learns how it ended:

```kl1
% events: out!50 caught(fail) out!-1 out!20 ✓
:- ext out : ch(int).
:- proc work(+int, prom(int)).
work(N, R) :- R := 100 div N.
:- proc supervise(+list(int)).
supervise([]).
supervise([N | Rest]) :-
    new R : fut(int), new W : fut(std::outcome), group W! work(N, R!),
    wait(W, O), settle(O, R), supervise(Rest).
:- proc settle(+std::outcome, +fut(int)).
settle(std::done, R) :- wait(R, V), out ! V.
settle(std::failed(_), _) :- out ! -1.
main :- supervise([2, 0, 5]).
```

The division by zero fails the worker, not the run: `caught(fail)` shows that a group caught
it. The supervisor looks at the outcome before it reads the result, since waiting on a
future whose writer failed is a failure too.

## An actor nobody stops

```kl1
% events: out!1 δ
:- ext out : ch(int).
:- proc echo(+ch(int)).
echo(In) :- In ? X, out ! X, echo(In).
main :- new In : ch(int, 1), spawn echo(In), In ! 1.
```

When its only client is done, `echo` waits on a channel nobody will send to any more. In
Erlang the process would sit there unnoticed. Here the run ends with `δ`, status 2, and a
report that names the task and the channel it waits on. Give a server the receive end, and
let it read with `on`, so that it ends with its clients, or stop it with a message, as the
first counter above is stopped.

## Where to go next

- [First steps](first-steps.md), whose second and fourth parts build a server from its first
  message to a program on TCP.
- The skill streamlog-programming, idiom *A server with one handler per request*, and
  `examples/bank.kl1`, a bank account as a server with clients that deposit at the same
  time.
- `streamlog ref explore` to see every interleaving of a small program, and a shortest
  schedule to each deadlock; `streamlog mcp`'s live runs (`start`, `offer`) to talk to a
  server one message at a time.
- The other guides: [from Prolog](from-prolog.md), [from KL1](from-kl1.md),
  [from Datalog](from-datalog.md).
