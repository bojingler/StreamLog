# What the language has, in detail

| Page | What it explains |
| --- | --- |
| [search.md](search.md) | rules, the search tree, `once`, `if` and `all` |
| [relations.md](relations.md) | relations computed from below, round by round: `tabled all` and `@gpu all`, negation and counting, knowledge that changes |
| [concurrency.md](concurrency.md) | tasks, channels, futures and groups: how each begins and ends, who holds a promise, what a failure reaches |
| [modes.md](modes.md) | inputs, outputs and promises, and what the checker refuses |
| [types.md](types.md) | types, data, sets, and the one order of all values |
| [syntax.md](syntax.md) | how it is written: both syntaxes, operators, patterns, several files |

These pages explain. The language itself is defined by the [specification](../../spec/foundation_specification.md). Below, everything the README lists in a line, with what it means and where to read on.

## Two worlds

`pred` is pure and backtracks; `proc` is deterministic and has effects. Search is
encapsulated: `once`, `if … then … else`, and `all` are the only doors from a procedure into
a search, and nothing of a search escapes but its answers. More: [search.md](search.md).

## Modes and linear promises

Parameters are inputs (`+`) or outputs (`−`). The right to bind a future (`φ!`) is a linear
capability: used exactly once, moved by calls, messages and `spawn`. A future is bound at most once,
by its one owner, and a task that waits on it for ever always has a live owner of it
(Theorem 3). More: [modes.md](modes.md).

## Tasks, channels, futures

`spawn` creates tasks; channels are bounded, so a fast producer waits for a slow consumer;
a failing task poisons the futures it still owns, so that no one waits on them for ever. More: [concurrency.md](concurrency.md).

## Failure and capabilities

A channel has a send end and a receive end, which can be handed on. It is closed when no task can reach a send end any more, and abandoned when no task can reach a receive end: a receiver
then sees the end of the stream, and a send to nobody fails instead of waiting for ever. Promises can be sent in messages. A **group** runs a call and the tasks it creates as members, keeps a failure to itself, and tells how it ended, so that a
supervisor can start the work again. All since specification v0.13. More: [concurrency.md](concurrency.md#what-a-failure-reaches).

## Bulk queries

`tabled all` and `@gpu all` compute a relation from its tables, round by round, on every core or on a GPU through Metal, OpenCL or CUDA. `@gpu` says where, and never changes a result (Theorem 4). Requests that wait at the same time are evaluated as one
batch. The engine has several ways to go through a recursion and picks one: [choosing-a-form.md](../performance/choosing-a-form.md) says which, since which version, and how to write a relation so that it is fast. More:
[relations.md](relations.md).

## Negation, aggregates and relations as values

A pure clause may negate a call whose arguments are ground,
`allowed(U, P, R) :- granted(U, P, R), not denied(U, P, R).`, and aggregate over the answers
of a call, `N = count{R | allowed(U, "read", R)}`, with `sum`, `min` and `max` beside
`count`, as long as no predicate depends on itself through either (stratification).
`tabled all` and `@gpu all` take such rules, integer arithmetic outside recursion, and sets
passed as arguments and read with `member`: knowledge that changes is a set value that a
task holds, replaces and hands to its queries (`examples/knowledge/authz-service.kl1`).
If each set differs little from the last one, the engine corrects what it computed for that one, instead of computing it again.

## Built-in predicates

Exact integer arithmetic (`int::add`, `int::sub`, `int::mul`, and `int::div` and `int::mod`,
which round toward minus infinity), comparison in the canonical order (`ord::lt`, `ord::le`,
`ord::eq`, `ord::ne`), and operations on strings and sets, besides `member` (§1.8). They are
pure predicates: a call that has no answer, such as a division by zero, fails its branch of
the search. Integers have no size limit, sets can be written in a program (`{2, 1, 2}` is
the set `{1, 2}`), and relations may use most of them, too ([relations.md](relations.md#which-predicates-can-be-computed-so)).

## Type parameters and the prelude

`data tree(α) = …`, `pred len : +list(α) × −int`: a declaration is checked once and used at
its instances, and a parameter written `⋄α` stands for types without channels and futures,
so that it may be compared and put in a set. Every program has `list(α)`, `option(α)` and
`pair(α, β)`, and `set::to_list` turns a set into a list in canonical order, over which a
sum or any other fold is written. The instances of each clause must be determined;
`(nil : list(int))` says which one is meant where nothing else does. More: [types.md](types.md).

## Exact rationals

The base type `rat`, with literals `1/2`, nine built-ins (`rat::add`, `rat::make`,
`rat::floor`, …) and the integers among its values: `4/2` is `2`, written `2` in a trace.

## Operators and lists

`x + 1`, `n div 2`, `q / 3`, `x < y`, `a == b` and `[h | t]`, in both syntaxes. The notation
is syntax: the checker expands it into calls of the built-ins, `int::` or `rat::` by the
types of the operands, and a condition may be a sequence such as
`if edge(x, y) . y > 3 then …`, which becomes a call of a generated predicate.
`streamlog fmt --expand` prints what runs.

## Patterns and clause sets

Clause heads take their arguments apart, `app([H | T], M, [H | U]) :- app(T, M, U).`, and a
procedure may have several clauses with patterns and guards,
`serve(withdraw(N, C), In, B) :- N =< B | …`, the first that applies being taken. The front
end proves that the clauses of a procedure cover every value (one with a guard counts for nothing here, so the last one has none), and refuses a clause whose values the earlier ones all take. `_` is the anonymous
variable, and `streamlog check` warns about a named variable used only once.

## Qualified names

A program may give its own names a namespace: `geo::area`, `lists::len`. The namespace is
spelling only and opens no scope, so `lists::len` and `len` are two predicates. The
namespaces of the built-ins (`int`, `rat`, `string`, `ord`, `set`, `std` and six more) are
reserved.

## Included files and a standard library

`:- include("shapes.kl1").` or `include "shapes.sl"` makes a program of several files, in
either syntax, each read once; every name is declared in one file, with its clauses.
`include listkit` brings in a module of the standard library, written in StreamLog and
built into the binary: `listkit` for lists (`listkit::append`, `listkit::msort`, …),
`mapkit` for finite maps as sets of pairs, `numkit` for numbers (`numkit::gcd`,
`numkit::between`, …), `textkit` for text (`textkit::split`, `textkit::words`, …), and `host` for the clock, timers, random numbers, arguments,
environment variables, files and TCP connections of a run (`host::now`, `host::listen`, …),
which `run` and `ref run` answer (*Talking to other programs*). A program uses the public names of
a module and nothing else of it, and the module promises to keep them, the sequence of their
answers, and that every search ends (`docs/reference/standard-library.md`, *The standard library*).

## Tables from files, results to files

`table edge : −node × −node from "edges.tsv"` reads a table's rows when the program is
loaded, decimals such as `12.50` read exactly as rationals: tab-separated, JSON or JSON Lines
by the extension, in UTF-8, UTF-16 or UTF-32 by the byte order mark or the declaration, with a bad byte or cell reported at its line and column, one for each file at a time. `streamlog run … --write
report=reach.tsv` writes what a channel sends to a file in the same formats, rationals exact
or with `--decimals`, and the file reads back as a table. Program sources may be UTF-16 or
UTF-32 too, when they start with a byte order mark.

`examples/knowledge/` has the programs of 0.3 on such files (points-to analysis, RDFS
closure over FOAF, vulnerable packages, a chart parser, an authorization check with rules
that deny, counted triangles, a reachability service whose links change while it answers,
and an authorization service whose memberships do), and `public-data/` runs three of them on
public data at pinned releases: the RDFS closure of schema.org, RustSec's advisories against
a real `Cargo.lock`, and a points-to analysis on the facts Doop generates from a Java
program.

## Talking to other programs

`run` and `ref run` read and write the environment's channels one event per line, as text
(`out!42`) or with `--io json` as JSON (`{"channel": "out", "value": 42}`, rationals that are
no decimal as `{"rat": "1/3"}`). Inputs are read when the run waits, so the moment at which a line arrives changes nothing, or with `--inputs eager` as soon as a task receives. Which of several possible orders a run shows still depends on the schedule; `--record` keeps it. The module
`host` asks the command line for the time, timers (cancellable ones among them), random
numbers and arguments, which need no option; for environment variables only with `--allow-env`, and for files only
inside the directories of `--allow-read` and `--allow-write`. Its replies are inputs of the
run, so a run that uses it replays (*Runs you can check*).

The module also speaks TCP, in text, at the addresses that `--allow-listen` and
`--allow-connect` grant (since `0.4.4`; [syntax.md](syntax.md), *TCP*). A connection is a send
end like any other, and lives as long as some task holds it: a worker that fails, or is
removed with its group, closes its connection without a line of code for it. Every request
that can wait takes a time limit (0 for none). There is no encryption.

## Queries and explanations

`streamlog query family.kl1 'ancestor(ann, Y)'` prints the answers of a pure query,
`Y = bob`, `Y = cid`, …, and without a query a `?-` prompt gives them one at a time, `;` for
the next. The query is checked like a clause, and its answers come in the order of the
reference machine. `streamlog explain reach.sl 'path(a, d)'` shows why an answer of a
GPU-eligible predicate holds: the shallowest derivation, with every clause and table row
located by file and line, negated calls and aggregates (`¬dst(a)`,
`count{y | path(a, y)} = 3` over the rows it counts), and predicates that take relations as arguments
included, whose sets are written in the query. A predicate that is searched from the top down, over lists for example, has no explanation. `streamlog plan` shows how the bulk
engine evaluates a relation that is computed when the program is loaded: its components, the way it went, and the rows of every round.

## Tests in the program file

A program says in comment lines what must happen to it, `% events: out!1 out!2 ✓`, and `streamlog
test` holds it to that on both machines, with different schedules, workers and turns. When these
runs pass, the reference machine explores the others, up to 5,000 states (`--explore <n>`). A deadlock or a trace among these is found, with a shortest way to it; the `ok` line says whether every
run was explored, and only then is a rare deadlock excluded. A program that uses the module `host` finds what lines of the file give it
(`% host-clock:`, `% host-file:`, `% host-client:` and others): a time limit of an hour is tested at once,
and a server is tested with its clients, without a network ([syntax.md](syntax.md), *The host of a
test*). `streamlog check` tells the errors of the text and of names together, the first 20 of them, and those of types and modes once these are mended.

## Runs you can check

`streamlog run --record run.rec` records what the parallel runtime did, and `streamlog
replay prog.kl1 run.rec` runs the reference machine along it: the run is shown to be one of
the specification's executions, or the first step where it is not is named. Programs of every kind can be
replayed, those with ends and groups and those that use the host included. The replay goes at the pace of the reference machine, and slowly where many tasks live at once: it is for small runs. Who doubts the reference machine can have its steps
[checked by something proven](../../proofs/README.md#what-runs). Both
machines name tasks alike (`0.L.s1`), in their reports too. `run --counters` says what a run
did (calls per procedure, messages per channel, how often tasks waited), `run --batches`
how its bulk queries were batched, and `run --inspect <ms>` where every task stands, while
the run goes on.

## A workspace for an assistant

`streamlog mcp` serves the programs of a directory over the Model Context Protocol: check,
show, define and remove definitions (a file is written only if the program that was named still checks; others that include the file are not looked at), queries and runs that pause at a budget of steps and go on, live runs that wait for
the inputs offered to them and can be inspected task by task between calls, with their
counters when they stop, the reference machine one named transition at a time, every
interleaving, tests, and a transcript you can watch. The Claude Code plugin of this
repository teaches an assistant to use it ([`claude-code.md`](../integrations/claude-code.md)).
