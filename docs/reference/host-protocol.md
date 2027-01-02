# Between a program and its host

How the environment channels of a program are connected to the outside: the lines and the JSON that `streamlog run` and `streamlog ref run` read and print, the services of the module `host`, and TCP.

## Values

Values appear in the output of a run, in inputs, and in test scripts. A value is an integer,
a rational, a string, a constant, a constructor applied to values, or a set `{v₁, …, vₙ}`.
Output is canonical: no spaces, set elements in the canonical order `≺` without duplicates
(§1.2), for example `pair(42,done)` and `{b,c,d}`. A rational is written in lowest terms
with the sign in front, `-1/2`, and an integer value is written as an integer on a channel of
either type, `2` and not `2/1` or `4/2`. On input, a set may be written in any order and
with duplicates, and a value is read at the payload type of its channel: at `rat` an
integer or rational literal (`4/2` is `2`), at `int` an integer literal only, so `4/2` is not
an input for an `int` channel. A list may be written in list notation, `[1,2,3]`; output
writes it with its constructors, `cons(1,cons(2,cons(3,nil)))`. Values that cross the
environment boundary contain no channels or futures (§3.2).

This *written form* is the only one (§1.2, specification v0.13.12): traces, reports, the answers of
`query` and `explain`, the plans of `plan` and the workspace server show a value in it (the account of a
deadlock may cut a long one short). List notation is
notation of programs, so `streamlog fmt` prints it, and so does a message that quotes a condition of the
program. JSON and tab-separated files are encodings of values with rules of their own (*JSON at the
boundary*, [*Sets written to files*](files.md#sets-written-to-files)).

```
value ::= integer | rational | string
        | name [ '(' value (',' value)* ')' ]                  a constant, or a constructor
        | '{' [ value (',' value)* ] '}'                       a set
        | '[' [ value (',' value)* [ '|' value ] ] ']'         a list
        | '(' value ')'
```

The tokens are those of a program ([*Lexical rules*](../language/syntax.md#lexical-rules-both-syntaxes)), with white space between them and a
comment after them as there. A value has no operators, no ascription and no variables: `1 + 1`,
`(1 : int)` and `x` are refused, and `x` is a constant only if the program declares it. A string
is written on output as a literal that denotes it.

## Host interface of `streamlog run` and `streamlog ref run`

`streamlog run` executes a program on PIM, the parallel runtime; `streamlog ref run`
executes it on PSI, the reference machine. Both connect the environment channels of the
program (`Ext`) to the standard streams by the same line protocol.

- **Output.** Each output event `c!v` is written to standard output as one line, `c!v`.
- **Input.** Each line of standard input is one input event, written `c?v` or `c v`, in UTF-8.
  The name ends at the first `?` or white space; a `?` after it belongs to the value. White space
  around `c` and `v` has no meaning, and a line may end in CR LF. Blank
  lines and lines starting with `%` are skipped, and a byte order mark (UTF-8) at the start of the
  input is no part of its first line. A line that is not UTF-8 is reported and skipped. A line is read only when the run is
  waiting, that is, when the state is quiescent (§4.4): some task is receiving on an
  environment channel and nothing else can move. A line that is malformed, names a channel
  on which no task is receiving, or carries a value that is not of the channel's payload
  type is reported on standard error and skipped; it is never delivered. While the host has
  something to deliver to the waiting run (a timer of the module `host` is pending), a line for
  a channel on which no task receives yet is not skipped but waits, and the lines after it
  wait behind it: the timer may bring the program to its receive (since 0.3.41; before, such a
  line was lost). A line for a channel on which no task of the program ever receives, because
  the program only sends on it, is reported at once.
- **Diagnostics.** `err(e)` and `caught(e)` events, the deadlock report and all other
  messages go to standard error. `caught(e)` (v0.13) reports a failure of a member of a
  group, which the group caught: it is not an error of the run.
- **`--trace`** writes the complete visible trace to standard output instead, one event per
  line and in order: `c!v`, `c?v`, `err(e)`, `caught(e)`, and the outcome `✓` or `δ`.
- **`--io json`** (0.3.13) puts JSON on both sides instead, one value per line (*JSON at
  the boundary*, below).
- **`--inputs eager`** (0.3.13): an input line is offered as soon as a task receives on its
  channel, while the program can still move, and not only when it waits. Lines keep their
  order: one for a channel on which no task receives yet waits, and the lines after it
  wait behind it; when the run is quiescent and no timer of the host is pending, such a line
  is reported and skipped, as without the option. §3.2 allows both ways (item 2); the default, `--inputs quiescent`,
  keeps the moment at which a line arrives out of the run, so that a run depends on its inputs and the order of its tasks alone; an eager run depends on that moment too.
- **Errors** are `fail`, `poisoned(e)`, and since v0.13 `closed` (a receive at the end of a
  stream, or a send to a channel no one can receive from), `dropped` (a promise carried by
  a message that no one can receive any more) and `aborted` (a member removed after its
  group failed). `err(e)` and `caught(e)` name them without the namespace `std::` of their
  constructors: `err(poisoned(closed))`.

### Services of the host

A program that includes the module `host` ([*The standard library*](standard-library.md#the-standard-library)) asks the host for the
time, timers, random numbers, its arguments, environment variables, files and TCP connections
(*TCP*, below). The module sends each request on its environment channel `host_out` as `host::req(n, r)`, numbered by its
server, and `run` and `ref run` answer it, instead of printing the line, with
`host::rep(n, y)` on `host_in`. Replies are inputs of the run (§3.2): they are delivered
when the run waits, as every input is, or as soon as they exist with `--inputs eager`. A
timer's reply exists from its time on; a run that waits only for timers sleeps until the
first is due, and a run that waits for nothing else ends with its last timer. With
`--trace`, requests and replies appear in the trace as the lines `host_out!…` and
`host_in?…`. The replies are the values of `host::reply` in the table of [*The standard library*](standard-library.md#the-standard-library), with
`host::time(t)` for `now`, `host::fired(t)` for a timer, `host::number(x)` for `random`, `host::strings(l)`
for `args`, and `host::opened(address)` for a link. The requests:

| Procedure | Request in the trace |
| --- | --- |
| `now` | `host::time_now` |
| `after(K, ms, F!)`, `alarm(K, ms, name, F!)`, `cancel(K, name)` | `host::timer(ms)`, `host::named_timer(ms, name)`, `host::stop_timer(name)` |
| `random(K, n, X)`, `args`, `env(K, name, Y)` | `host::draw(n)`, `host::arguments`, `host::variable(name)` |
| `read_file(K, path, Y)`, `list_dir(K, path, Y)` | `host::read(path)`, `host::list(path)` |
| `write_file(K, path, text, Y)`, `append_file` | `host::write(path, text)`, `host::append(path, text)` |
| `listen(K, address, X)`, `connect(K, address, ms, X)` | `host::open_listener(address)`, `host::open_connection(address, ms)` |
| `accept(L, ms, X)` | `host::of_link(l, host::next_peer, ms)`, `l` the number of the request that opened the link |
| `receive(C, ms, Y)`, `receive_line` | `host::of_link(c, host::some_text, ms)`, `host::of_link(c, host::one_line, ms)` |
| `send(C, text, ms, Y)`, `send_line` | `host::of_link(c, host::put_text(text), ms)`, for `send_line` with `\n` at the end of the text |
| `finish(C, Y)` | `host::of_link(c, host::end_output, 0)` |

```kl1
:- include(host).
:- ext out : ch(int).

main :- host::start(K), host::random(K, 6, X), out ! X.
```

- **`--seed n`**: the seed of the random numbers. Without it the seed comes from the
  clock, and the run says on standard error which seed it used, so that a run can be
  repeated: `streamlog: random numbers from the seed 7 (--seed 7 repeats them)`. The
  numbers are a fixed function of the seed (xorshift), the same on every system.
- **`-- args…`**: the arguments for the program, after every option of `streamlog`.
- **`--allow-env`**: environment variables may be read. Without it the reply is
  `host::failed("not allowed")`, which is data and no error: environment variables often
  hold secrets.
- **`--allow-read <path>`, `--allow-write <path>`** (0.3.15, each repeatable): files may be
  read (and directories listed), written and appended to inside the directory `<path>` and below
  it. If `<path>` is a file, that file alone is granted (since 1.0.0-beta.2); one to write need not exist
  yet, but its directory must. Nothing is granted without them, and writing does not grant reading. A path is
  relative to the run's working directory. It is allowed if it lies inside a granted
  directory both as written, with `.` and `..` taken out, and with symbolic links
  followed, so neither `..` nor a link leads out. A write through a link that leads
  nowhere is refused too, since it would create the file wherever the link points. The path is checked
  first and the file opened after that: a link that another program puts in place between the two is
  followed, so grant no directory in which somebody writes whom you do not trust. A path
  outside is refused before it is looked up, so the reply does not tell whether it
  exists. The grant of a path that does not exist, but for a new file to write, is a usage error
  (status 64).
- **Files are text in UTF-8, whole.** A failure is `host::failed(why)`, data again:
  `"not allowed"`, `"not found"`, `"not UTF-8"`, `"a directory"`, `"not a directory"` (`list_dir` of a
  file), `"permission denied"`, or the system's message. The words in quotation marks are the same on every system.
- **A deadline races the work it bounds** (`examples/workflow.kl1`): the work and an
  alarm send on one channel, and whoever receives takes every message that will come; on
  success it cancels the alarm, so the deadline's message comes at once and nobody waits
  for it. A send to a channel nobody can receive from any more fails (R-SEND-GONE), so
  the alarm's message must be received, not left behind.
- **The server runs in a group of its own.** A client that a group of the program
  removes (R-KILL) leaves the server's stream marked `aborted`, and the server, reading
  to its end, fails (R-ON-ERR); in its own group that is caught, shows as
  `caught(poisoned(aborted))`, and is no error of the run.
- **A client removed while it waits for a reply** harms no other (0.4.3): its reply comes
  all the same, finds nobody, and shows as `caught(closed)`. Until then the server failed
  with it, and the rest of the program lost the host. A timer (`after`, `alarm`) that the
  removed client waited for is cancelled, so the run does not wait for it: the server sends
  `host::hang_up(n)` on `host_out`, `n` the number of the request.
- A program without the module `host` is not affected: `host_out` and `host_in` are then
  ordinary channels of the line protocol.
- **In a test** the lines `% host-…:` of the file say what the clock, the files and the network
  are ([*The host of a test*](testing.md#the-host-of-a-test)). Without them `streamlog test` answers nothing, and neither
  does the tool `run` of the workspace server `streamlog mcp`: the replies are then given as input
  lines (`lib/tests/host.kl1`).

### TCP

Since `0.4.4` the module `host` opens TCP listeners and connections for `run` and `ref run`.
An echo server:

```kl1
:- include(host).
:- ext log : ch(string).

main :- host::start(K), host::listen(K, "127.0.0.1:7000", X), begin(X).

:- proc begin(+host::link).
begin(host::link(L, Address)) :- log ! Address, serve(L).
begin(host::no_link(_)) :- log ! "cannot listen".

:- proc serve(+snd(host::order)).
serve(L) :- host::accept(L, 0, X), take(X, L).

% A worker for each connection, in a group of its own.
:- proc take(+host::link, +snd(host::order)).
take(host::link(C, _), L) :- new W : fut(std::outcome), group W! worker(C), serve(L).
take(host::no_link(_), L) :- serve(L).

:- proc worker(+snd(host::order)).
worker(C) :- host::receive_line(C, 60000, Y), answer(Y, C).

:- proc answer(+host::reply, +snd(host::order)).
answer(Y, C) :-
    if host::text(T) = Y then host::send_line(C, T, 60000, _), worker(C) else true.
```

```text
$ streamlog run echo.kl1 --allow-listen 127.0.0.1:7000 --inputs eager
log!"127.0.0.1:7000"
```

- **Links.** `listen`, `connect` and `accept` give `host::link(E, address)` or
  `host::no_link(why)`. `E` is an end of type `snd(host::order)`, on which the other
  procedures ask; the address is the one listened on, with the port that the system chose if
  port 0 was asked for, or that of the other side. `why` is a reply: `host::failed(…)`,
  `host::late`, or `host::ended`.
- **A link lives as long as some task holds its end.** There is nothing to close: when no
  task holds the end any more, because the last one has let go of it, has ended, failed or
  been removed with its group, the host closes the socket. It does so soon and beside the
  program: a `connect` to the address of a listener that was let go of a moment ago may still
  give a link, on which nothing comes. What was sent before still arrives, however long the other side
  takes over it, also after the end of the program, which waits for that; it is given up when the other
  side takes nothing for five seconds, or when the run is told to end (SIGTERM, Ctrl-C). A task that waits for a reply holds the link until it has it.
- **Time limits.** The number in every request that can wait is a limit in milliseconds; 0
  means none. It counts from the request on: for `receive_line` it is the time for the whole line,
  however often a piece of it comes. After it the reply is `host::late`, and nothing is lost: a
  connection or a text that comes later is there for the next request, what has come of a line stays,
  and a text being sent goes on.
- **Text** is UTF-8. A character that comes in pieces is held back until it is whole. Lines
  end with `\n` or `\r\n`; the last one may have no end; one may have 65,536 characters.
  After `host::failed("not UTF-8")` and `host::failed("line too long")` nothing more can be
  received on that connection; sending goes on. Bytes that are not text cannot be sent or
  received.
- **Other reasons** of `host::failed` are `"not allowed"`, `"refused"`, `"connection lost"`,
  `"address in use"`, `"address not available"`, `"unreachable"`, `"no such host"`,
  `"permission denied"`, `"too many connections"` (of `connect`), an address that is none, or
  the system's message. A send can be `host::done` although the other side has just gone:
  the system took the text, and only a later request finds the connection lost.
- **`--allow-listen <address:port>`** and **`--allow-connect <host:port>`**, each repeatable,
  grant addresses; without them every request is `"not allowed"`. The port may be `*`, any
  port. An address is compared as it is written, a name without regard to case: a grant of
  `localhost:7000` does not grant `127.0.0.1:7000`. A program listens on every interface only
  with an address that says so, `0.0.0.0:7000` or `[::]:7000`.
- **`--max-connections <n>`** (256): how many connections are open at a time. Further ones
  wait in the system's queue until one is closed; `connect` fails instead. Each connection
  takes one open file, of which the system may allow a process few (`ulimit -n`), and two
  threads: this is made for hundreds of connections, not for tens of thousands.
- **A program that does not receive holds the other side back.** The host reads at most 64 KiB
  ahead of it for each connection.
- **When the run waits.** A run with a request open waits for it, also after standard input
  has ended; SIGTERM or Ctrl-C ends a server, with status 4. Replies are inputs: by default
  one is delivered when the run is quiescent, so a long computation for one connection holds up
  the others. Run a server with `--inputs eager`.
- **A recorded run** (`--record`) has what came over the network in its record, and its
  replay needs no network. A test gives the replies as `% input:` lines
  (`lib/tests/tcp.kl1`). In a trace a link has the number of the request that opened it, and
  `host_out!host::hang_up(n)` is the end of link `n`.
- **Nothing is encrypted.** The standard library has no TLS and StreamLog takes no
  dependency for it: what is sent can be read and changed on the way. Listen on the
  loopback interface, and put a proxy with TLS in front of a server that others reach.

### JSON at the boundary

With `--io json`, `run` and `ref run` write each output event as one line of JSON,
`{"channel": "c", "value": v}`, and read each input line in the same form. Values are mapped as
`--write` maps them ([*Sets written to files*](files.md#sets-written-to-files)): an integer as a number, a rational whose decimal
ends as that number, any other rational as `{"rat": "n/d"}`, a string or a constant as a string,
a list or a set as an array (a set in the order `≺`), and a constructor with arguments as an
object with one member, `{"std::failed": ["std::fail"]}`. An input is read at its channel's
payload type, so `"a"` is a string for a `string` channel and the constant `a` for a channel of
a data type, and `0.25` and `{"rat": "1/4"}` are the same input for a `rat` channel. Numbers and
strings are read as in a JSON table file ([*Formats*](files.md#formats)): `5.0` and `1e2` are integers, `2.5` is
none; a `rat` channel takes no string. A list may also be written with its constructors,
`{"cons": [1, "nil"]}`, and `null`, `true` and `false` are no values. The members may stand in
either order, each once (a line that has a member twice is skipped with a message, since 0.4.17);
members of other names are ignored, so an input line of `--trace`, with its
`"input": true`, can be given back as it is. A line that is not such an object, names no
environment channel, or carries a value of another type is reported on standard error and
skipped, as a line of text is. Blank lines and lines starting with `%` are skipped. In a string
written, `"`, `\`, the characters below U+0020, U+2028 and U+2029 are escaped, and every other
character stands for itself.

With `--trace` every event is a line of JSON, in order: outputs as above, inputs with
`"input": true`, `{"err": e}` and `{"caught": e}` with the error as a value of
`std::error` (`"std::fail"`, `{"std::poisoned": ["std::closed"]}`), and the outcome
`{"outcome": "✓"}` or `{"outcome": "δ"}`. Diagnostics stay text on standard error. With
`--write`, a written channel goes to its file as before.

```text
$ printf '{"channel": "ask", "value": {"rat": "7/3"}}\n' | streamlog run p.sl --io json
{"channel": "outr", "value": {"rat": "7/3"}}
```
