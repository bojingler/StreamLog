# First steps, part 4: systems

[Part 1](first-steps.md) · [part 2](first-steps-tasks.md) · [part 3](first-steps-knowledge.md) · part 4

A program that stays up has to deal with others: clients that come and go, work that fails or
takes too long, files, a network. This part gives the desk an end that nobody has to think
of, keeps a failure where it happened, asks the clock and the file system, and ends with a
harbour that answers callers on TCP.

## A stream that ends by itself

In part 2 `main` had to know when all clients were done, only to close the desk. With more
clients, or clients that start clients, this becomes the hardest part of the program. There is
a better way: a channel has two **ends**, one to send, `Desk⁺`, and one to receive, `Desk⁻`,
and each task gets the end it needs. When no task holds the send end any more, nothing can come,
and the receiver is told. (On a keyboard without these signs write `Desk^+` and `Desk^-`.)
Save this as `ending.kl1`:

```kl1 ending.kl1
% events: says!booked(4) says!full(4) ✓
% events: says!full(4) says!booked(4) ✓
% events: says!booked(5) says!full(5) ✓
% events: says!full(5) says!booked(5) ✓

:- data reply = booked(int) | full(int).
:- data request = book(int, snd(reply)).
:- ext says : ch(reply).

% The desk takes requests until nobody can send one any more.
:- proc desk(+rcv(request), +int).
desk(In, Free) :- on In ? R then serve(R, In, Free) else true.

:- proc serve(+request, +rcv(request), +int).
serve(book(N, Back), In, Free) :- N =< Free | Back ! booked(Free - N), desk(In, Free - N).
serve(book(_, Back), In, Free) :- Back ! full(Free), desk(In, Free).

:- proc client(+snd(request), +int).
client(Desk, N) :- new Back : ch(reply, 1), Desk ! book(N, Back⁺), Back⁻ ? R, says ! R.

main :-
    new Desk : ch(request, 8), spawn desk(Desk⁻, 10),
    spawn client(Desk⁺, 6), spawn client(Desk⁺, 5).
```

```console
$ streamlog ref explore ending.kl1
ending.kl1: every run explored: 2413 states, 6984 transitions
traces of the runs that end:
  says!booked(4) says!full(4) ✓
  says!booked(5) says!full(5) ✓
  says!full(4) says!booked(4) ✓
  says!full(5) says!booked(5) ✓
deadlocks: none
runs that never end: none
```

- The types say who may do what: `snd(request)` only sends, `rcv(request)` only receives.
- `on In ? R then … else …` receives if a message comes, and takes `else` when the stream has
  ended.
- There is no `close` in the data type and no promise. A client lets go of its end by not
  naming it any more, after it has sent its request, and `main` by coming to its end.

Add as many clients as you like: the desk ends after the last of them. (There are four
results now and not two, since the clients print their answers themselves, in either order.)
Only a channel whose ends were handed out closes. The desk of part 2 used `Desk` itself, which
sends and receives, and whoever waits on that could also send on it. This is why it waited for
ever.

It works in the other direction too: when nobody can receive from a channel any more, a send
to it fails with `closed` instead of waiting for ever.

## A failure that stays where it happened

In part 2 a task failed, and `main`, which waited for it, failed with it. For a program that
stays up this is wrong. One bad question must not end the service. An `if` helps against
failures that you foresee. For the others there is the **group**. Save this as `guarded.kl1`:

```kl1 guarded.kl1
% events: says!minutes(185) caught(fail) says!no_answer(std::fail) says!minutes(170) ✓

:- include("network.kl1").
:- data question = trip(port, port).
:- data word = minutes(int) | no_answer(std::error).
:- ext says : ch(word).

% Fails when there is no way: `once` must have an answer.
:- proc answer(+port, +port).
answer(From, To) :-
    S = all(M : way(From, To, [From], M, _)), once set::min(S, Best), says ! minutes(Best).

% Each question in a group of its own.
:- proc each(+list(question)).
each([]).
each([trip(From, To) | Rest]) :-
    new W : fut(std::outcome), group W! answer(From, To),
    wait(W, O), report(O), each(Rest).

:- proc report(+std::outcome).
report(std::done).
report(std::failed(Why)) :- says ! no_answer(Why).

main :- each([trip(alva, eday), trip(alva, fara), trip(brim, eday)]).
```

```console
$ streamlog run guarded.kl1
says!minutes(185)
caught(fail)
says!no_answer(std::fail)
says!minutes(170)
```

`group W! answer(From, To)` starts a task as `spawn` does, in a group of its own. All tasks
that this one starts belong to the group too. When the last of them has gone, the group keeps
the promise `W!` with the outcome: `std::done`, or `std::failed(Why)`. If one member fails, the
others are removed, so nothing half done goes on in the background. Outside the group nothing
has happened: `caught(fail)` is a note on standard error and no error of the program, and the
exit status is 0.

Whoever started the group decides what a failure means: report it, as here, try again, or
undo what was done. That task is called a supervisor.

## Asking the host

A StreamLog program cannot read the clock or open a file by itself. It asks its **host**, the
command that runs it, and the library module `host` does the asking. Put a line of text into
`notice.txt`:

```text notice.txt
No ferries on Sunday.
```

```kl1 notice.kl1
% host-file: "notice.txt" "No ferries on Sunday.\n"
% events: says!"No ferries on Sunday.\n" ✓

:- include(host).
:- ext says : ch(string), sorry : ch(string).

:- proc show(+host::reply).
show(host::text(T)) :- says ! T.
show(host::failed(Why)) :- sorry ! Why.
show(_) :- sorry ! "no answer that a file gives".

main :- host::start(K), host::read_file(K, "notice.txt", Y), show(Y).
```

```console
$ streamlog run notice.kl1
sorry!"not allowed"
$ streamlog run notice.kl1 --allow-read .
says!"No ferries on Sunday.\n"
```

`host::start(K)` starts the server that asks, once per program, and `K` is the way to it; hand
it to every task that needs the host. A program may do nothing to your files unless you allow
it on the command line: `--allow-read .` lets it read in this directory and below. The refusal
is an answer like any other, and the program decides what to do with it. The last clause of
`show` has to be there. A later version may add kinds of replies, and a program written today
must have something to say to them.

The tables of part 3 needed no permission. They are part of the program, read before it runs.

The first two lines are a test. A test must not depend on your files or on the time of day, so
`streamlog test` does not look at them: the lines `% host-…:` say what the program finds, here a
file and its text.

```console
$ streamlog test notice.kl1
ok   notice.kl1 (16 runs; every run explored, 366 states)
1 of 1 files passed
```

`--trace` shows the talk with the host, which is otherwise hidden:

```console
$ streamlog run notice.kl1 --allow-read . --trace
host_out!host::req(0,host::read("notice.txt"))
host_in?host::rep(0,host::text("No ferries on Sunday.\n"))
says!"No ferries on Sunday.\n"
✓
```

## Not for ever: a time limit

The harbour is asked to confirm a booking and takes its time. How long do we wait? A task
waits on one channel at a time, so the answer and the time limit come on the same one, and
whichever is first counts:

```kl1 patience.kl1
% host-clock: 0
% events: says!too_late ✓
:- include(host).
:- data word = confirmed | too_late.
:- ext says : ch(word).

% Says a word after some milliseconds.
:- proc after(+snd(host::message), +int, +word, +snd(word)).
after(K, Ms, Word, C) :- new T : fut(int), host::after(K, Ms, T!), wait(T, _), C ! Word.

main :-
    host::start(K), new C : ch(word, 2),
    spawn after(K, 1000, confirmed, C⁺),     % the harbour, which is slow
    spawn after(K, 100, too_late, C⁺),       % our patience
    C⁻ ? First, says ! First, C⁻ ? _.
```

```console
$ streamlog run patience.kl1
says!too_late
```

`main` takes the second message as well, although it does not care for it: if it ended
before, the slower task would send to nobody and fail. So this run lasts until the harbour
has answered, one second. To stop the harbour when the patience is over, put both into
a group and let it fail; `workflow.kl1`, below, does that.

A test does not wait. Its clock, which `% host-clock:` sets, stands still while the program has
something to do, and then goes to the next timer at once.

## The harbour on the network

Now everything comes together. The harbour listens on a port of your machine. A caller sends
the name of a port of ours and gets the ports that can be reached from there; the harbour
master cancels ferries from the keyboard, while callers are being answered. Save this next to
`sailing.kl1` and the two tables of part 3, as `harbour.kl1`:

```kl1 harbour.kl1
% host-client: "127.0.0.1:7000" "dunn\nfara\n" "alva brim cray dunn eday\nalva brim cray dunn eday\n"
% events: log!listening("127.0.0.1:7000") log!open(1) log!closed(1,std::done)

:- include(host).
:- include("sailing.kl1").
:- data note = listening(string) | open(int) | closed(int, std::outcome) | cannot(host::reply).
:- ext log : ch(note), cancel : ch(pair(string, string)).

% ---- What is cancelled: one task holds the set and gives it to whoever asks. ----
:- data word = cancelled(pair(string, string)) | which(snd(set(pair(string, string)))).

:- proc board(+rcv(word), +set(pair(string, string))).
board(In, Off) :- In ? W, heard(W, In, Off).

:- proc heard(+word, +rcv(word), +set(pair(string, string))).
heard(cancelled(Ferry), In, Off) :- once set::insert(Ferry, Off, New), board(In, New).
heard(which(Back), In, Off) :- Back ! Off, board(In, Off).

% The harbour master, on standard input.
:- proc master(+snd(word)).
master(Board) :- cancel ? Ferry, Board ! cancelled(Ferry), master(Board).

% ---- One caller: a line with a port, a line with the ports one can get to. ----
:- proc caller(+snd(host::order), +snd(word)).
caller(Line, Board) :- host::receive_line(Line, 60000, Y), answer(Y, Line, Board).

:- proc answer(+host::reply, +snd(host::order), +snd(word)).
answer(host::text(X), Line, Board) :-
    once port(X), new Back : ch(set(pair(string, string)), 1), Board ! which(Back⁺), Back⁻ ? Off,
    S = @gpu all(Y : reach(Off, X, Y)), once set::to_list(S, L), once joined(L, T),
    host::send_line(Line, T, 60000, _), caller(Line, Board).
answer(_, _, _).

:- pred joined(+list(string), -string).
joined([], "nowhere").
joined([X], X).
joined([X, Y | Rest], T) :-
    joined([Y | Rest], T1), string::concat(X, " ", X1), string::concat(X1, T1, T).

% ---- The door: every caller in a group of its own. ----
:- proc door(+snd(host::order), +snd(word), +int).
door(Listener, Board, N) :- host::accept(Listener, 0, X), enter(X, Listener, Board, N).

:- proc enter(+host::link, +snd(host::order), +snd(word), +int).
enter(host::link(Line, _), Listener, Board, N) :-
    log ! open(N), new W : fut(std::outcome), group W! caller(Line, Board),
    spawn watch(W, N), door(Listener, Board, N + 1).
enter(host::no_link(Why), _, _, _) :- log ! cannot(Why).

:- proc watch(+fut(std::outcome), +int).
watch(W, N) :- wait(W, O), log ! closed(N, O).

% ---- Start. ----
:- proc begin(+host::link).
begin(host::no_link(Why)) :- log ! cannot(Why).
begin(host::link(Listener, Address)) :-
    log ! listening(Address), new Board : ch(word, 16),
    spawn board(Board⁻, {}), spawn master(Board⁺), door(Listener, Board⁺, 1).

main :- host::start(K), host::listen(K, "127.0.0.1:7000", X), begin(X).
```

The first two lines are its test. `% host-client:` is a caller: what it sends, and what it must have
received when the run ends. No network is needed for that:

```console
$ streamlog test harbour.kl1
ok   harbour.kl1 (16 runs; 5000 states explored, not every run)
1 of 1 files passed
```

A program may use the network only at the addresses that you allow:

```console
$ streamlog run harbour.kl1
log!cannot(host::failed("not allowed"))
```

So start it with permission, and leave it running. `--inputs eager` lets it take a message
from outside as soon as some task waits for one; without it, one caller's long computation
would hold up the others.

```text
$ streamlog run harbour.kl1 --allow-listen 127.0.0.1:7000 --inputs eager
```

(If it says `address in use`, some other program has the port. Then write another number in
the program and in the command.)

In a second terminal, call it with `nc` (netcat), or with any other program that sends lines
over TCP, and type the name of a port:

```text
$ nc 127.0.0.1 7000
dunn
alva brim cray dunn eday
```

Now go back to the first terminal and cancel the only ferry that leaves `dunn`, by typing

```text
cancel?pair("dunn","cray")
```

Ask again in the second terminal, and then for a port that does not exist:

```text
dunn
nowhere
brim
alva brim cray dunn eday
atlantis
```

`nc` ends, since the harbour has closed the connection. Call once more, ask for `fara`, and
leave with Ctrl-C. The first terminal shows what the harbour has seen of all this:

```text
log!listening("127.0.0.1:7000")
log!open(1)
caught(fail)
caught(poisoned(fail))
log!closed(1,std::failed(std::fail))
log!open(2)
log!closed(2,std::done)
```

(`caught(fail)` is the caller that failed, and `poisoned(fail)` a task that waited for
something from it.)

Every piece of this program you have met before:

- `board` is the desk of part 2. It owns the set of cancelled ferries, takes one message after
  another, and nothing has to be locked.
- A caller gets the set as it is at that moment, and computes its answer by itself, with the
  rules of part 3. Ten callers compute at the same time, and one who asked before a ferry was
  cancelled gets an answer that was right when they asked.
- `door` never talks to a caller. It takes the next connection, starts a group for it, and
  goes back to the door.
- Nobody closes a connection. `Line` is a send end like any other, and when no task holds it
  any more, the host closes the connection. A caller that ended, failed, or was removed holds
  nothing.
- `atlantis` is no port, so `once port(X)` fails. That is a rude way to treat a caller, and a
  mistake that the harbour survives: the group of caller 1 is gone and its connection with it,
  and the next caller is served.

Ctrl-C ends the harbour. It says where it stood, and the exit status is 4: a server has no end
of its own. What is sent can be read by anyone on the way, since StreamLog encrypts nothing,
so keep such a program on your own machine, `127.0.0.1`, or behind a proxy that does.

## Looking into a run

When a program does something that you do not understand, these help, besides `ref explore`:

| Command | Shows |
| --- | --- |
| `streamlog run … --trace` | inputs, outputs and failures in their order |
| `streamlog run … --counters` | at the end, how often each procedure was called, the messages of each channel, and how often tasks waited |
| `streamlog run … --inspect 1000` | every second, each task, where it stands and what it waits for; once if the whole program waits for an input |
| `streamlog run … --record run.rec` | nothing, but writes down what happened; `streamlog replay harbour.kl1 run.rec` goes through the same run again on the reference machine, without a network, and checks every step |

## Read on: the systems of 0.4

- [`pipeline.kl1`](../../examples/pipeline.kl1): three stages, the last of them slow. The
  channels between them hold two messages, so the first stage waits for the last, and
  `--counters` shows how often.
- [`hub.kl1`](../../examples/hub.kl1): publishers and subscribers. The hub holds the send end
  of every subscriber. One of them has gone, and to send to it fails. So each delivery is a
  group, as each question was in `guarded.kl1`; the hub drops that subscriber and goes on. When
  the hub stops, it lets go of all its ends, and every subscriber sees its stream end.
- [`workflow.kl1`](../../examples/workflow.kl1): `patience.kl1` grown up. A trip is a hotel and
  a flight, booked at the same time in one group with a deadline. If the deadline comes first,
  the group fails, what still runs is removed, and the supervisor cancels what was already
  booked. If all goes well, the alarm is cancelled, so nobody waits for it.
- [`kv-server.kl1`](../../examples/kv-server.kl1): `harbour.kl1` with four commands. Its store
  is the board. Here a caller can be killed from outside, in the middle of a request, so the
  store gives every answer in a group of its own, because the one who asked may be gone.
- [`knowledge/analysis-server.kl1`](../../examples/knowledge/analysis-server.kl1): a server for
  an editor, with rules over what the files of a project define and use at this moment.

```console
$ streamlog run examples/workflow.kl1
log!booked("trip 1")
caught(fail)
caught(poisoned(aborted))
log!timed_out("trip 2")
log!cancelled("hotel")
```

The second `caught` tells of the host's own server, which ends beside the program: the line may also come
later.

**Things to try.** Let the harbour answer a caller who names no port of ours, and keep the
line. Let the master also restore a ferry. Let a caller ask `from to` and get the quickest
way: `kv-server.kl1` shows how to take a line apart.

## Where to go next

- [The reference](../syntax.md): both syntaxes, the built-in predicates, the library, every
  option and exit status. Its section
  [What is normative, and what is promised](../syntax.md#what-is-normative-and-what-is-promised)
  says what stays as it is in every later version, and what may still change.
- [What the language has](../features.md), and [`examples/`](../../examples/README.md).
- The [other guides](README.md), if you know Prolog, KL1, Datalog or an actor language, and
  your friends do not.
- [Highlighting](../../editors/vscode/README.md) for Visual Studio Code, and
  [skills and a workspace server](../../README.md#claude-code) for Claude Code.
- [The specification](../../spec/foundation_specification.md), which decides every question
  that these pages leave open.
