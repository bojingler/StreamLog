# The workspace server

`streamlog mcp` serves StreamLog to an assistant over the Model Context Protocol, on
standard input and output, after Smalltalk's Workspace and Transcript (ROADMAP,
*Decided*, item 32). It works on the files of one directory, which stay the source: every
call reads them afresh, and nothing is kept in an image.

```text
streamlog mcp [--root <dir>] [--transcript <file> | --transcript none]
```

`--root` is the directory (default: the current one); the plugin `streamlog` starts the
server with `--root ${CLAUDE_PROJECT_DIR}`. The memory limit is 2 GiB, or four fifths of what the machine
has if that is less, unless `--max-memory` says otherwise, since an assistant starts the server without being asked.

## Tools

A program is named by its **root file**, the one with `main`, relative to the directory.

| Tool | What it does | Changes |
| --- | --- | --- |
| `check` | parses, checks and elaborates the program; `ok` and the warnings, or the messages with file, line, column and the source line | nothing |
| `definitions` | without `name`, every name the program declares, with its kind, signature, file and line; with `name`, its declaration and clauses as written, and with `expand` what they expand to | nothing |
| `define` | adds or replaces definitions in a file of the program (below) | the file |
| `remove` | removes the declarations and clauses of names from a file, under the same rule | the file |
| `query` | asks a query as `streamlog query` does ([*Queries*](../reference/queries.md#queries)); the first answers (10 by default, at most 50 a call), and a handle while the search has alternatives left | nothing |
| `explain` | explains the answers of a query over GPU-eligible predicates as `streamlog explain` does ([*Explanations*](../reference/queries.md#explanations)): the first answers (10 by default, at most 50 a call) with their trees as text and as data, and the number of answers in all; with no answer, `no` and the reason. Bounded by `budget`, the atoms the iteration of `T_p` derives over all its iterations (default 10,000,000), so its result is reproducible | nothing |
| `run` | runs the program on the parallel runtime (`machine: "pim"`, one worker by default) or on the reference machine (`"psi"`), with input lines given up front; the events as `--trace` prints them, and the state of the run (below) | nothing |
| `explore` | every interleaving, as `ref explore` ([*Every interleaving*](../reference/testing.md#every-interleaving)): the traces, the deadlocks with their schedules, a fair run that never ends; `complete` is false when a bound cut it off | nothing |
| `test` | `streamlog test` on files or directories, with its exploration and the host that the lines of a file describe; a file whose runs spent their budget is *not concluded* rather than failed | nothing |
| `next` | goes on with an open query (more answers) or a paused run (a new budget), or ends it with `close: true` | nothing |
| `start` | starts a **live run**: as `run`, but when it is quiescent with no input left it stays open, *waiting*, with the channels it receives on | nothing |
| `offer` | gives a live run an input (`c?v` or `c v`, R-IN) and lets it go on until it halts, waits again or spends its budget; an input for a channel that no task of the waiting run receives on is refused | nothing |
| `events` | the events a run has kept, and for a paused run more of them, with a new budget; a waiting run stays waiting | nothing |
| `inspect` | lists every task of a run paused between calls (since 0.3.20): its status, where it stands, the mailbox it waits on and how full it is, and the owner of the future it waits for, named as the reports name tasks; the run goes on with the next call | nothing |
| `stop` | ends a run from outside (status 4), with the events it kept, what the machine says of the state it ended in, and on the parallel runtime the run's counters, as `run --counters` reports them (since 0.3.20) | nothing |
| `ref_start` | starts the reference machine on a program, to be stepped; gives its state (below) | nothing |
| `ref_step` | takes transitions of the reference machine: of the task named (`0.L`, `0.s1`), of the rule named (`R-SEND`, or `send`), or with neither the next ready task in turn, `count` of them (default 1, at most 10,000); `input` takes R-IN with that value on a task receiving on its channel. Each transition is given as its task, its rule and its label; a series ends early at R-HALT, when only inputs are enabled, or when the task or rule named has nothing enabled | nothing |
| `ref_state` | the state of a stepped reference machine | nothing |

The state of the reference machine lists every task with its status (`run`, `srch`,
`waitf(φ)`, `waitc(c)`, `blk(c)`), its process and the transition it has enabled, named by
its rule (`R-RECV`; `R-IN on inp: needs an input`; `none (suspended)`), then the mailboxes
with their messages and capacity, the futures, and whether the state is well-typed: the
validator of §4.1 runs after every transition and on every state shown, and checks the
search invariant of a searching task against the traversal witness it carries, never by
searching for a prefix, which can hang (R19).

The tools that change nothing carry the annotation `readOnlyHint`; `define` and `remove`
carry `destructiveHint`. Every result is given as text, much as the command line would
print it, and as structured data. A value has its written form (§1.2; [*Values*](../reference/host-protocol.md#values)) in answers
(`X = cons(1,cons(2,nil))`, in the data `{"X": {"value": "cons(1,cons(2,nil))"}}`) as in events
(`out!cons(1,cons(2,nil))`), which so compare with `% events:` lines. Before 0.4.23 answers had lists in
list notation, with the written form beside it in the data as `canonical`.

## Writing definitions

`define` takes `program`, `text` (items in the syntax of the file) and `file` (the file to
change, the root by default; one of the program's own files):

- A name the file declares has its declaration and all its clauses replaced by those in the
  text, where they stood. Clauses without a declaration replace the clauses and keep the
  declaration. `main` replaces the initial process. A new name goes before the initial
  process, or at the end of a file without one.
- A name declared in another file, or whose items are interleaved with those of another
  name, is refused.
- The change is made on a copy of the text; the whole program is loaded from its root with
  the copy, checked and elaborated, and only then is the file written, to a temporary file
  renamed over it. Before the rename every file the check read is compared with what it
  read; if one changed meanwhile, nothing is written. A file that starts with a byte order
  mark is written back in its encoding, with the mark; one without stays UTF-8. A message
  about the new text names `<text>` and its line there.
- The result says, for each name, whether its declaration was replaced, added or kept, how
  many clauses were removed and added, and the lines where it now stands, with the
  program's warnings.

"The whole program" is the program read from the root given: another program that includes
the same file is not checked. These writes bypass the client's own permissions for editing
files and its change tracking (Claude Code shows no diff of them, and its rewind does not
undo them); each is in the transcript, and the project belongs under version control.

## Budgets and the states of a run

Every evaluation is bounded by a **budget of steps** (`budget`), so that what it returns is
reproducible: steps of the pure engine for `query` (10,000,000 by default), transitions for
`run` and `next` (1,000,000) and `explore`, and for `test` the transitions of each run. A
**backstop of time** (`seconds`, 60 by default) ends a call the steps have not ended, since
a single step can be long; a call it ends is marked `reproducible: false`, and so is every
later pause of that run. On the parallel runtime the budget is granted in slices of 4,096
transitions; with one worker the point at which a run pauses is the same every time.

A call leaves a run in one of these states:

| State | Meaning | `status` |
| --- | --- | --- |
| `halted` | R-HALT, `✓` or `δ`, with the deadlock report for `δ` | 0 to 3, as `streamlog run` |
| `stopped from outside` | the inputs given were used up while the run waited, as at the end of standard input; also a run closed by `close` or to make room | 4 |
| `resource stop` | the limit on tasks or memory | 5 |
| `paused` | the budget is spent, the backstop took, or 10,000 events wait to be taken: `next` or `events` goes on | none: a paused run has no outcome |
| `waiting` | a live run (`start`) is quiescent and has no input left: tasks receive on the channels named, and `offer` gives one an input | none: the run has not ended |

A run that waits for the environment with inputs still to give takes the next one, as
`streamlog run` reads standard input. A call returns at most 200 events and says how many
more are kept.

**Handles.** At most 16 queries and runs are open; opening another closes the oldest, and
the result and the transcript say which and what became of it (a run is stopped from
outside). **Cancellation**: a call the client cancels (`notifications/cancelled`) stops at
its next slice and gets no response; the answers or events it found stay with its handle
and come with the next `next`, and a first `query`, `run` or `start` that is cancelled is
dropped. A cancelled `explore` stops within 256 states, a cancelled `test` after the file
it is testing; neither keeps anything to go on from.

## Files and the transcript

The directory and every path are resolved, symbolic links included, before the server
reads or writes: a file outside the directory is refused, and so is an include line or a table (`from "…"`) that
leads outside it, whichever tool loads the program. The server runs no shell and opens no network connection.
The path is resolved first and the file opened after that. Another program that may write in the directory, and
puts a link in the place of a file or a folder just between the two, is not stopped by this.
(Until `1.0.0-beta.11` tables were not held to this, nor what the programs of the tool `test` include.)

Every call appends one entry to `.streamlog/transcript.log` (the time in UTC, the tool, the
program, a summary, and the first lines of answers, events or messages), in one write, to the
file opened by its path for that entry, so that two servers in one directory never mix their
lines. At 10 MiB it is renamed to `transcript.log.1`, under a lock file that names its owner
and is taken over after ten seconds if a server died holding it. The directory gets a
`.gitignore` of `*`. Watch it with `tail -f .streamlog/transcript.log`.

## The protocol

One JSON-RPC message per line. The server serves both eras of MCP on one process: the
stateless revision 2026-07-28 (`server/discover`; the protocol version and client
capabilities in the `_meta` of every request, checked on each, `-32022` for a version it
does not serve; `resultType` and `serverInfo` in `_meta` on every result; `ttlMs` and
`cacheScope` on `server/discover` and `tools/list`), and the `initialize` handshake of
2025-11-25 and 2025-06-18 with `ping`. Tools are its only capability. It ends when standard
input ends.
