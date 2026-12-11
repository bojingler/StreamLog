# StreamLog for programmers of actors

An Erlang process, an Akka actor or a Go goroutine with its channels: StreamLog has the
same parts, tasks that share nothing and talk by messages, and makes three things explicit.
A mailbox is a **channel**: a value of its own, with a type and a capacity, that a task
creates and passes on. A one-shot answer is a **future** with exactly one writer. And a
task that waits for something nobody can send is reported as a **deadlock**, not left
hanging.

The programs below are in the KL1-flavoured syntax and complete. The repository's test
suite runs each on both machines and holds it to its `% events:` line, which lists what
every run shows.

## The short version

| Actors | StreamLog | Why |
| --- | --- | --- |
| `spawn(fun …)` | `spawn p(…)` | A task runs a procedure; it returns nothing to the spawner |
| A process's mailbox, its pid | a channel `new In : ch(req, 4)`, passed to whoever may send | There is no `self()`: a task is addressed through the channels it was given |
| `Pid ! Msg` | `In ! M` | A full channel makes the sender wait: back-pressure is built in |
| `receive` with patterns | `In ? M`, then a clause set over the forms of `M` | Messages are taken in the order they came; there is no selective receive. Use one channel per protocol, or one data type with a constructor per kind of message |
| `receive … after T` | none | A run has no clock; time, files and sockets come with the host of release 0.4 |
| `gen_server:call` | a request that carries a reply channel, `get(ch(int))` | |
| A one-shot result, a promise | a future: `new F : fut(int)`, `F! := V`, `wait(F, V)` | One writer, one assignment, both checked before the run |
| State in the loop's arguments | the same: `counter(In, N + K)` | |
| `exit(Pid, kill)` | none: send a message that makes the task end | |
| Links, monitors, supervisors | none yet | A task that fails is removed with `err(fail)`, and the futures it owned report the failure to their waiters; a failure that reaches the receivers of a channel is planned for 0.4 |
| Distribution across nodes | none | Several machines are planned after 1.0 |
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
`stop` ends the server: its clause set has no clause that continues.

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

## An actor nobody stops

```kl1
% events: out!1 δ
:- ext out : ch(int).
:- proc echo(+ch(int)).
echo(In) :- In ? X, out ! X, echo(In).
main :- new In : ch(int, 1), spawn echo(In), In ! 1.
```

When its only client is done, `echo` waits on a channel nobody can send to any more. In
Erlang the process would sit there unnoticed. Here the run ends with `δ`, status 2, and a
report that names the task and the channel it waits on. Stop servers with a message, as
the counter above is stopped.

## Where to go next

- The skill streamlog-programming, idiom *A server with one handler per request*, and
  `examples/bank.kl1`, a bank account as a server with clients that deposit at the same
  time.
- `streamlog ref explore` to see every interleaving of a small program, and a shortest
  schedule to each deadlock; `streamlog mcp`'s live runs (`start`, `offer`) to talk to a
  server one message at a time.
- The other guides: [from Prolog](from-prolog.md), [from KL1](from-kl1.md),
  [from Datalog](from-datalog.md).
