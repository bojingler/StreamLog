# Tests, and every interleaving

`streamlog test` holds programs to the traces that are written in them, and `streamlog ref explore` runs a small program under every schedule.

## Every interleaving

`streamlog ref explore <file>` runs a small program on the
reference machine under every schedule and reports what it found: the traces of all runs
that end, one per line as `--trace` would print them joined by spaces; for each state that
ends in `δ`, a shortest way to it (*What led to a deadlock*, below); and whether a run never ends. Inputs come from standard input, one per line as
for `run` (unless standard input is a terminal), and every run reads the next line whenever
it is waiting, so they are offered to every interleaving at the same point; a run that is
waiting when they are used up ends there, without an outcome. They are read to their end
before the first run; if that takes more than a second, a note on standard error says what the
command waits for. A program of which no task ever receives on an environment channel takes no
input, and standard input is not read (both since 0.3.41).

- **What led to a deadlock** (since 0.4.21). Of the moves of a shortest schedule, those by which
  tasks start, reach one another and end are told, one per line, with the message or the value:
  `client (task 0.s2) sends book(5,…) on Desk@0#0`. A task has the name of the procedure it was
  started with, the first one is `main`. Then stands what `streamlog run` says of a deadlock: every
  task that remains, what it waits for, and which task could end the wait. With `--moves`, every move
  is printed instead, numbered, as `task <id> <rule> <label>`, with the rules of §3.
- **States up to renaming** (§3.1). Two states that differ only in the identities of their
  tasks, the names allocated, their variables, and in mailboxes and futures that no task can
  reach any more, have the same future, so they are explored once. A server that answers on
  a fresh reply channel every round, or a search `p(x) :- p(x)` that takes a fresh variant at
  every call, comes back to the same state up to renaming, where the states themselves grow
  without end (the specification never deallocates a mailbox or a future). Tasks are numbered
  by age, so two independent spawns made in different orders are kept apart.
- **Runs that never end are fair ones** (§3.7). A cycle of states is a run only if no task
  stays in `run` or `srch` with a step of its own enabled throughout it without ever taking
  one, and no task stays suspended throughout it while R-WAKE for it is enabled somewhere in
  it. So two tasks that pass a ball forever while a third could stop them are not a run that
  never ends: a fair scheduler lets the third act. A receiver that is woken every round and
  loses the message every time is one, since fairness gives waking, not service. The report
  gives a schedule into the cycle and the cycle itself, which repeated is a fair run; its
  moves name each task as it is in the states the cycle passes, which come back up to a
  renaming. (Before `0.1.16`, every cycle of states counted, fair or not, and states were
  compared as they are.)
- **Incomplete explorations.** An exploration that reaches `--max-states` (default
  1,000,000) or fills the memory stops, prints what it found, says that it is incomplete,
  and ends with status 5: a trace, a deadlock or a run that never ends that it found is real,
  but `none` is not concluded. A program in which a task ends in every round, a server that
  spawns a handler per request say, always has infinitely many states: a task that has done
  its work can wait for its R-END while the others go on, so finished tasks pile up in some
  interleavings. Its exploration is incomplete; breadth first, it meets the rounds
  themselves early, and a run that never ends among them is found.

- **More traces than are printed.** The list says so (`(the first 100)`). A run that can show an
  event any number of times before it ends has traces without end, and then the list says it
  whatever `--traces` is. (Before 0.4.20 a few of them were printed as if they were all.) The
  deadlocks, the runs that never end and the exit status are about every run, not only about those
  whose traces are printed.

Options: `--max-states <n>`, `--traces <n>`, the most traces printed (default 100), `--moves`, and
`--no-validate`. Status: 0 if every run ends with `✓` or waits at the end of the input,
without an `err`; 1 if some run deadlocks, emits an `err` or never ends; 5 if the
exploration is incomplete.

## Tests

`streamlog test <file or directory>…` holds program files to what is written in them,
in comment lines: `% events: <trace>` is an allowed trace, the lines of `--trace` joined by
spaces (several lines allow several traces, and `% events: none` one without an event, of a run
that waits); `% input: <line>` is a line of standard input, in
order; `% expect-error: <text>` says that the program must be rejected with a message containing
the text; `% max-steps: <n>` is the step limit of its reference runs (default 100,000, or
`--max-steps`); `% validate: off` turns off the check of configuration typing in its reference
runs, as `--no-validate` does for every file (`on`, the default, leaves it to the command line).
Such a line begins in the first column with `%`, one space, the word and the colon, exactly so.
An expectation that would not be read fails the file, since a test that passes for want of it proves
nothing (since 0.4.18): a word that is close to one of the five (`% event:`, `% expect-eror:`,
`% Events:`, `% expect:`) or not written so (`%events:`, one with space before it, one after code), a line
that says nothing (`% events:`), `% events:` beside `% expect-error:`, and either of them in a file without an
initial process. The message names the line and what was meant. Every other line that starts
with `%` is a comment. The space around the text after the colon does not count. A trace is
compared as text, so its events stand as `--trace` prints them, with one space between two of
them, and end with the outcome if the run has one. If there are several lines `% expect-error:`,
each text is in some message, and the program is not run. A file with `% events:` runs on the
reference machine round-robin and with `--runs` random schedules (default 3), and on the
parallel runtime `--runs` times each with one worker, four workers, four workers with a quantum
of one, and the default; every run must end with a status from 0 to 4 and show one of the
allowed traces. When all these runs do, the reference machine goes through the other runs of the
file as `streamlog ref explore` does, with the same inputs, up to 5,000 states (`--explore <n>`; 0
leaves it out), and the file fails if one of them shows another trace, a deadlock included, or
never ends. The message shows that trace and, for a deadlock, a shortest way to it. The `ok` line
says how far it went, `every run explored, 312 states` or `5000 states explored, not every run`:
only the first excludes a rare deadlock. The bound counts states and no time, so the verdict is the
same on every machine. A file with none of these lines is only checked. A file without an initial
process, and without an expectation, is a file to include and is skipped (`skip`), since the files that include it check it.
A directory stands for the `.sl` and `.kl1` files below it. `--device <name>` evaluates the
batches of the parallel runs on a device, and `--no-validate` turns off the check of
configuration typing in the reference runs, which takes most of their time on a long search. It
prints `ok` or `FAIL` per file, with the first wrong trace, the allowed ones and the
diagnostics, and a count of the files tested at the end. If the first run takes all its steps, the
others are not made, since they might never end. Status: 0 every file passed, 1 some did
not, 64 usage, 66 a path that does not exist, 69 a device this machine does not have.

## The host of a test

(Since `1.0.0-beta.2`.) A program that includes the module `host` asks for the
time, files and connections ([*Services of the host*](host-protocol.md#services-of-the-host)). In a test, lines of the file say what it finds,
so that every run finds the same, on every machine, and nothing outside the test is read, written or
connected to:

| Line | What it says |
| --- | --- |
| `% host-clock: 1000` | the time at the start, in milliseconds (0 without the line); `1000 to 61000`: and the clock goes no further |
| `% host-args: "one" "two"` | the arguments |
| `% host-env: "NAME" "value"` | an environment variable; without such a line none may be read |
| `% host-seed: 7` | the seed of the random numbers, as `--seed` (1 without the line) |
| `% host-file: "path" "text"` | a file; `"path" failed "not UTF-8"`: one that cannot be used, and why |
| `% host-file-after: "path" "text"` | the file as it must be at the end of every run; `"path" none`: there must be none |
| `% host-client: "127.0.0.1:7000" "sends" "receives"` | a client that connects to the program's listener at this address, sends the first text and finishes; at the end of every run it must have received the second, if there is one |
| `% host-server: "example.org:80" "sends" "receives"` | a server for one connection of the program, likewise; `failed "refused"` after the address: the connection fails so; `late`: it does not answer |

```kl1
% host-file: "notice.txt" "No ferries on Sunday.\n"
% host-clock: 5000
% events: says!"No ferries on Sunday.\n" at!5250 ✓

:- include(host).
:- ext says : ch(string), at : ch(int).

:- proc show(+host::reply).
show(host::text(T)) :- says ! T.
show(_) :- says ! "no notice".

main :-
    host::start(K), host::read_file(K, "notice.txt", Y), show(Y),
    new T : fut(int), host::after(K, 250, T!), wait(T, At), at ! At.
```

- **One such line turns the host of the test on.** What no line gives is not there: another file is
  `"not found"`, another address `"refused"`. Texts are strings as in a program, on one line, with `\n` for
  its end. A line that is not written so fails the file, and so does one in a program without the
  module `host` or without `% events:`.
- **The clock stands still while the program can move.** When everything waits it goes to the next
  timer at once: a time limit of an hour is tested without waiting, and of two timers the
  shorter always comes first. Work therefore takes no time, and a test does not show whether it is done
  before a limit on a real machine. A program that sets one timer after the other for ever needs
  an end, `% host-clock: 0 to 5000`: it then waits when the next timer is later.
- **Files are in memory**, and the program may write everywhere but to a file that `failed`. A directory
  is there if a file lies in it, so a program may write to a directory that a real host would have to have. The
  answers are otherwise those of a real host, in the same words.
- **Connections.** Clients at one address are accepted in the order of their lines. A listener on port 0
  gets the port 49152, the next one 49153, and the client lines give the address as the program
  does, `127.0.0.1:0`. Clients show as `127.0.0.1:50001` and so on, in the order of all
  lines for connections. The other side has sent everything at once: a test does not show what
  happens when a text arrives in parts.
- **The talk with the host is not in the trace** of such a test, so `% events:` has only what
  the program shows; a `caught(…)` of the module stays. Replies come before lines of `% input:`, and both
  before the clock moves.
- The runs on both machines and the exploration each have a host of their own. A fault at the
  end of a run (a file, what a client received, a client or server nobody connected to) fails the
  test with a sentence that says so.

`streamlog --version` prints the version of the build, its stage (`beta` now,
`alpha` while the version began with 0), the commit it was built from, the specification it implements, and the
devices built in, for example:

```text
streamlog 1.0.0-beta.1 (beta), commit 3e815c2, specification v0.13.12
devices built in: cpu, rows, host, cores, metal, opencl, cuda, ane, xpu
```

`streamlog help` prints the usage of every command, status 0; so does `--help` or `-h`
anywhere on the line, also after a command (`streamlog run --help`; since 0.3.0).
