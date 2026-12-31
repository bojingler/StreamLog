# What the language has, in detail

The README lists each of these in a line. Here they are with what they mean and an
example. The concrete syntax of both front ends, the command-line options and the formats
are in [`syntax.md`](syntax.md); the semantics is the specification's
([`../spec/foundation_specification.md`](../spec/foundation_specification.md)), which is
normative.

## Two worlds

`pred` is pure and backtracks; `proc` is deterministic and has effects. Search is
encapsulated: `once`, `if … then … else`, and `all` are the only doors from a procedure into
a search, and nothing of a search escapes but its answers.

## Modes and linear promises

Parameters are inputs (`+`) or outputs (`−`). The right to bind a future (`φ!`) is a linear
capability: used exactly once, moved by calls and `spawn`. A future is bound at most once,
by its one owner, and a task that waits on it for ever always has a live owner of it
(Theorem 3).

## Tasks, channels, futures

`spawn` creates tasks; channels are bounded, so a fast producer waits for a slow consumer;
a failing task poisons the futures it still owns, so that no one waits on them for ever.

## Failure and capabilities

Since specification v0.13. A channel has two ends, a send end `c⁺` and a receive end `c⁻`,
which are values of their own types and can be handed on. A channel is **closed** when no
task can reach a send end any more, and **abandoned** when no task can reach a receive end:
a receiver then sees the end of the stream (`on c⁻ ? x then … else …` takes its `else`, a
plain receive fails with `closed`), and a send to nobody fails with `closed` instead of
waiting for ever. Since v0.13.2, where a receive end survives only out of every task's
reach, such a send may also go through, its message dropped at once; it never waits, and it
does not go through for ever.

A task that fails marks the channels it could send on, and a receiver reads the mark at the
end of the stream (`err(poisoned(e))`). **Promises can be sent in messages**,
`c⟨v ; φ!⟩`: the mailbox holds the capability until a receiver takes it, and one that is
left in a mailbox nobody will read is poisoned with `dropped`, so that no promise is
orphaned.

A **group**, `group w q(ē)`, runs a call and the tasks it creates as members; when the last
member has gone it binds `w` to `std::done`, or to `std::failed(e)` if a member failed. A
failure stays in its group: the other members are removed (R-KILL), the run shows
`caught(e)`, which is no error of the run, and a supervisor outside can start the work again
or compensate. Programs of v0.12, which use each channel through one name, behave as
before. The programs of `examples/` that use this: `pipeline.kl1`, `hub.kl1`,
`workflow.kl1`, and `knowledge/agent.kl1`.

## Bulk queries

`tabled all` and `@gpu all` compute the model of a Datalog fragment bottom-up, by
semi-naive iteration over columns of codes: on the CPU as a row engine, on every core, or on
a GPU through Metal, OpenCL or CUDA ([`device-abi.md`](device-abi.md)). `@gpu` is a placement
annotation and never changes a result (Theorem 4). Requests that wait at the same time are
evaluated as one batch. A recursion over a binary relation of 64 to 65,536 constants, such as a closure, runs its rounds as
products of bit matrices from where that is less work than joins (since 0.3.25). One whose clauses all pass the same argument on
is evaluated for each value of it, one after the other, where the relation is large and has few of all pairs (since
`1.0.0-beta.5`). Binary relations that need each other, as in a points-to analysis, are evaluated row by row if their clauses are chains of
atoms (since `1.0.0-beta.17`), and other recursions over up to four arguments by indices, in memory that follows their rows (since
`1.0.0-beta.18`; clauses without recursion since `1.0.0-beta.19`, where they derive most rows many times). Either way its rows, rounds and
inferences are those of the joins. On a Mac with Apple silicon the products can run on
the Neural Engine, through Core ML (the device `ane`, since 0.3.26); `xpu` gives each product
to the device that was the fastest at its size so far, and tries the others now and then.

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
the set `{1, 2}`), and the order tests may be used inside predicates that `@gpu all`
evaluates.

## Type parameters and the prelude

`data tree(α) = …`, `pred len : +list(α) × −int`: a declaration is checked once and used at
its instances, and a parameter written `⋄α` stands for types without channels and futures,
so that it may be compared and put in a set. Every program has `list(α)`, `option(α)` and
`pair(α, β)`, and `set::to_list` turns a set into a list in canonical order, over which a
sum or any other fold is written. The instances of each clause must be determined;
`(nil : list(int))` says which one is meant where nothing else does.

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
end proves that the clauses cover every value and that each can apply. `_` is the anonymous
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
answers, and that every search ends (`docs/syntax.md`, *The standard library*).

## Tables from files, results to files

`table edge : −node × −node from "edges.tsv"` reads a table's rows when the program is
loaded, decimals such as `12.50` read exactly as rationals: tab-separated, JSON or JSON Lines
by the extension, in UTF-8, UTF-16 or UTF-32 by the byte order mark or the declaration, with
every bad byte or cell reported at its line and column. `streamlog run … --write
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
no decimal as `{"rat": "1/3"}`). Inputs are read when the run waits, so that a run is
reproducible from them, or with `--inputs eager` as soon as a task receives. The module
`host` asks the command line for the time, timers (cancellable ones among them), random
numbers, arguments and files; environment variables only with `--allow-env`, files only
inside the directories of `--allow-read` and `--allow-write`. Its replies are inputs of the
run, so a run that uses it replays (*Runs you can check*).

The module also speaks TCP, in text, at the addresses that `--allow-listen` and
`--allow-connect` grant (since `0.4.4`; [syntax.md](syntax.md), *TCP*). A connection is a send
end like any other, and lives as long as some task holds it: a worker that fails, or is
removed with its group, closes its connection without a line of code for it. Every request
that can wait has a time limit. There is no encryption.

## Queries and explanations

`streamlog query family.kl1 'ancestor(ann, Y)'` prints the answers of a pure query,
`Y = bob`, `Y = cid`, …, and without a query a `?-` prompt gives them one at a time, `;` for
the next. The query is checked like a clause, and its answers come in the order of the
reference machine. `streamlog explain reach.sl 'path(a, d)'` shows why an answer of a
GPU-eligible predicate holds: the shortest derivation, with every clause and table row
located by file and line, negated calls and aggregates (`¬dst(a)`,
`count{y | path(a, y)} = 3` over the rows it counts), and predicates that take relations as arguments
included, whose sets are written in the query. `streamlog plan` shows how the bulk
engine evaluates it: components, joins or the dense plan, and the rows of every round.

## Tests in the program file

A program says in comment lines what must happen to it, `% events: out!1 out!2 ✓`, and `streamlog
test` holds it to that on both machines, with different schedules, workers and turns. When these
runs pass, the reference machine explores the others, up to 5,000 states, so a deadlock or a trace
that shows only in rare schedules is found, with a shortest way to it; the `ok` line says whether every
run was explored. A program that uses the module `host` finds what lines of the file give it
(`% host-clock:`, `% host-file:`, `% host-client:` and others): a time limit of an hour is tested at once,
and a server is tested with its clients, without a network ([syntax.md](syntax.md), *The host of a
test*). `streamlog check` tells every error of the text and of names at once.

## Runs you can check

`streamlog run --record run.rec` records what the parallel runtime did, and `streamlog
replay prog.kl1 run.rec` runs the reference machine along it: the run is shown to be one of
the specification's executions, or the first step where it is not is named. Every program
replays, those with v0.13's ends and groups and those that use the host included. Both
machines name tasks alike (`0.L.s1`), in their reports too. `run --counters` says what a run
did (calls per procedure, messages per channel, how often tasks waited), `run --batches`
how its bulk queries were batched, and `run --inspect <ms>` where every task stands, while
the run goes on.

## A workspace for an assistant

`streamlog mcp` serves the programs of a directory over the Model Context Protocol: check,
show, define and remove definitions (a file is written only if the whole program still
checks), queries and runs that pause at a budget of steps and go on, live runs that wait for
the inputs offered to them and can be inspected task by task between calls, with their
counters when they stop, the reference machine one named transition at a time, every
interleaving, tests, and a transcript you can watch. The Claude Code plugin of this
repository teaches an assistant to use it ([`claude-code.md`](claude-code.md)).
