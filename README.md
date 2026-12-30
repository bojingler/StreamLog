# StreamLog

> "Claude and I have decided to make it. The West must decide what to do about it..."
> — after Feigenbaum and McCorduck, *The Fifth Generation* (1983)

**StreamLog is a small programming language in which rules decide and tasks act.** The rules are logic, as in Prolog and
Datalog: they search, or compute whole relations, and change nothing. The tasks run at the same time, talk over channels, ask the
rules, and act on the answers. An answer can be explained, and a run can be recorded and replayed.

It takes up the line of KL1, the language of Japan's Fifth Generation project ([why](#why)), with a formal specification first and
an implementation that is checked against it.

**Try it** [in the browser](https://bojingler.github.io/StreamLog/), with nothing to install, or on the command line (Rust 1.85 or later):

```
cargo install streamlog --version 1.0.0-beta.16
```

## A taste

Who may use what? The rules know groups within groups; a task takes requests and answers them.

```kl1
:- ext ask : ch(pair(string, string)).
:- ext answer : ch(string).

:- table belongs(-string, -string) = {("alice", "ops"), ("bob", "web"), ("ops", "staff"), ("web", "staff")}.
:- table grant(-string, -string) = {("ops", "database"), ("staff", "wiki")}.

% Rules: who is in a group, directly or through another one, and who may use what.
:- pred in(-string, -string).
in(X, G) :- belongs(X, G).
in(X, G) :- belongs(X, H), in(H, G).

:- pred may(-string, -string).
may(X, Thing) :- in(X, G), grant(G, Thing).

% A task: it takes a request from outside, asks the rules, answers, and goes on.
:- proc serve(+pair(string, string)).
serve(pair(X, Thing)) :-
    if may(X, Thing)
    then answer ! "yes", ask ? Q, serve(Q)
    else answer ! "no", ask ? Q, serve(Q).

main :- ask ? Q, serve(Q).

% Its test, which `streamlog test` runs:
% input: ask?pair("alice","database")
% input: ask?pair("bob","database")
% events: ask?pair("alice","database") answer!"yes" ask?pair("bob","database") answer!"no"
```

`streamlog run access.kl1` serves requests from standard input, one a line. `streamlog explain` says why an answer holds:

```
$ streamlog explain access.kl1 'may("bob", "wiki")'
may("bob", "wiki")                 clause 1 of may, access.kl1:13
├─ in("bob", "staff")              clause 2 of in, access.kl1:10
│  ├─ belongs("bob", "web")        table belongs, access.kl1:4
│  └─ in("web", "staff")           clause 1 of in, access.kl1:9
│     └─ belongs("web", "staff")   table belongs, access.kl1:4
└─ grant("staff", "wiki")          table grant, access.kl1:5
```

There is a second syntax, the notation of the specification; both read into the same program ([`docs/syntax.md`](docs/syntax.md)).

## What it is good for, and what not

**Today it is for study, teaching and experiment:**

- learning or teaching concurrent logic programming, and what became of the ideas of the Fifth Generation;
- language research: a specification, a reference machine, machine-checked proofs and tests of one language, kept together;
- trying out exact decisions that explain themselves, inside a Rust program or behind a pipe: permissions, dependencies, what an
  AI agent may do ([`agent.kl1`](examples/knowledge/agent.kl1), so far with a stand-in for the model).

**It is not for** production, the analysis of large programs, facts that change by the million, clusters, numerical work, constraint
solving, or running Prolog or KL1 programs that exist. For these there is something better:

| You need | Look at |
| --- | --- |
| Datalog over large data | [Soufflé](https://souffle-lang.github.io/), [FlowLog](https://github.com/flowlog-rs/flowlog), or recursive SQL in a database you have |
| Logic programming with libraries and constraints | [SWI-Prolog](https://www.swi-prolog.org/), [SICStus Prolog](https://sicstus.sics.se/) |
| Datalog inside a modern functional language | [Flix](https://flix.dev/) |
| Authorization in production | [Cedar](https://www.cedarpolicy.com/), [OpenFGA](https://openfga.dev/) |
| Concurrent services that must stay up | Erlang or Elixir, Go |

## Is it state of the art?

Not as a whole. Each of these is ahead in its own field; what is unusual here is the combination, and how closely it is checked.

- **The language.** Search closed inside concurrent tasks, promises that are kept exactly once, groups of tasks that report how they
  ended, and Datalog, in one small language: we know of no other that joins these. Flix comes closest, and goes further in places:
  its constraints are values, and it has fixpoints over lattices. StreamLog has no aggregates inside a recursion.
- **Relations.** Very fast on a narrow class. Two standard questions about public graphs of up to 65,536 nodes take 0.04 to 1.2
  seconds on one machine; the GPU engines [GPUlog](https://arxiv.org/abs/2311.02206) and
  [SRDatalog](https://arxiv.org/abs/2604.20073) report one to several seconds for those they share with us, on other hardware. That is the merit of
  bit matrices, which [RecStep](https://arxiv.org/abs/1812.03975) used for the same questions in 2018. On rules with many joins, as
  program analysis has them, those engines are built to be fast, and we have shown nothing comparable.
- **GPUs.** Bulk queries run on Metal, CUDA and OpenCL with the same results as on the processor. They are seldom faster there.
- **Search.** 92 million inferences a second on one core of an M4 Max. SICStus Prolog
  [publishes 303 million](https://sicstus.sics.se/performance.html) for the same classic program on an older Intel processor.
- **Concurrency.** A deadlock is reported with every task and what it waits for, every interleaving of a small program can be explored, and a
  recorded run replays on the reference machine. We have not compared the runtime with Erlang's or Go's, and it runs on one machine only.
- **Proofs.** The theorems of the specification are proved in Lean. **They are about the language, not about the Rust code**, which is
  held to the language by tests: every case of the specification, and generated programs compared with the reference machine.

The measurements, their conditions and what they do not show are in [`docs/speed.md`](docs/speed.md).

## Status

Version `1.0.0-beta.17`, a beta, and young (the last release is `1.0.0-beta.16`): the first commit is of 8 December 2026. We know of no use outside this project yet, and it is
not meant for production.

**The language is closed.** Its [specification](spec/foundation_specification.md), v0.13.12, was closed on 2026-12-24, and a program that this version accepts
is accepted by every later one and keeps its meaning. [What is promised](docs/syntax.md#what-is-normative-and-what-is-promised) is
written down, and a test holds every version to it with the 588 programs of the [compatibility corpus](corpus/README.md). `1.0.0`
follows when a beta has gone through its period without an erratum and without a change of meaning ([`ROADMAP.md`](ROADMAP.md)).

It runs on macOS on Apple silicon, and on Linux and Windows 11 on x86-64. [`docs/status.md`](docs/status.md) says part by part what works and how it was
checked, and [`CHANGELOG.md`](CHANGELOG.md) what changed.

## Why

StreamLog is a concurrent logic language in the tradition of the Fifth Generation Computer Systems project: communicating tasks, logic variables,
encapsulated search, and bulk queries over relations. From 1982 on that project built machines for *reasoning*, for *coordinating* and for *knowing*, and
KL1 was the language of its parallel ones. The machines are gone. The idea is not: programs that decide by rules one can read, and act in parallel. It fits the present, in which
models propose and something exact has to decide.

The project left four things open, and they are what a modern take has to answer:

1. **Search was given up for concurrency.** KL1 never backtracks, so nobody could simply ask a knowledge base. Here rules search, tasks act, and
   `once`, `if` and `all` are the only doors between them.
2. **Little was checked before a program ran.** Here types, the direction of every argument and the single use of every promise are checked, and a deadlock is
   reported with its cause.
3. **The knowledge base lived beside the language.** Here tables and rules are part of it.
4. **The machines were built for the language.** Here the parallel inference machine is the computer you have.

What it does not take over is KL1's shared, partly filled variables: tasks exchange whole values, over channels and futures
([for KL1 programmers](docs/guides/from-kl1.md)).

The names are borrowed with respect. **PSI** was the Personal Sequential Inference machine; here it is the sequential reference
machine. **PIM** was the Parallel Inference Machine; here it is the parallel runtime. **Delta** was the relational database
machine; here it is the engine for bulk queries. And speed is given in LIPS, logical inferences per second, as it was then.
More about the heritage, and what others made of it, is in the [roadmap](ROADMAP.md#where-streamlog-comes-from).

## What the language has

Each in a line; [`docs/features.md`](docs/features.md) describes them in detail:

- **[Two worlds](docs/features.md#two-worlds).** `pred` is pure and backtracks; `proc` is deterministic
  and has effects; `once`, `if` and `all` are the only doors into a search.
- **[Modes and linear promises](docs/features.md#modes-and-linear-promises).** Inputs `+`, outputs `−`;
  the right to bind a future (`φ!`) is used exactly once.
- **[Tasks, channels, futures](docs/features.md#tasks-channels-futures).** `spawn`, bounded channels, and
  futures that a failing task poisons.
- **[Failure and capabilities](docs/features.md#failure-and-capabilities).** Channel ends that close,
  promises sent in messages, groups of tasks that report how their members ended.
- **[Bulk queries](docs/features.md#bulk-queries).** `tabled all` and `@gpu all`: Datalog bottom-up, on
  the cores or a GPU; `@gpu` never changes a result.
- **[Negation, aggregates, relations as values](docs/features.md#negation-aggregates-and-relations-as-values).**
  Stratified `not`, `count`, `sum`, `min`, `max`; knowledge that changes as a set value.
- **[Built-in predicates](docs/features.md#built-in-predicates).** Exact integers, strings, sets, and
  comparison in the canonical order.
- **[Type parameters and the prelude](docs/features.md#type-parameters-and-the-prelude).** `list(α)`,
  `option(α)`, `pair(α, β)`; every instance determined.
- **[Exact rationals](docs/features.md#exact-rationals).** The base type `rat`: `1/2`, and `4/2` is `2`.
- **[Operators and lists](docs/features.md#operators-and-lists).** `x + 1`, `x < y`, `[h | t]`, expanded
  into calls of the built-ins.
- **[Patterns and clause sets](docs/features.md#patterns-and-clause-sets).** Heads that take arguments
  apart, guards, and coverage checked.
- **[Qualified names](docs/features.md#qualified-names).** `geo::area`: a namespace that is spelling only.
- **[Included files and a standard library](docs/features.md#included-files-and-a-standard-library).**
  `listkit`, `mapkit`, `numkit`, `textkit`, and `host` for the clock, timers, files and TCP.
- **[Tables from files, results to files](docs/features.md#tables-from-files-results-to-files).** TSV,
  JSON and JSON Lines, read and written exactly; programs on public data.
- **[Talking to other programs](docs/features.md#talking-to-other-programs).** One event per line, as text
  or JSON; host services granted on the command line.
- **[Queries and explanations](docs/features.md#queries-and-explanations).** `streamlog query`, `explain`
  and `plan`.
- **[Tests in the program file](docs/features.md#tests-in-the-program-file).** Expected traces, rare
  deadlocks found by exploring, and a clock, files and clients of the test's own.
- **[Runs you can check](docs/features.md#runs-you-can-check).** Record and replay on the reference
  machine, counters, batches, and an inspector.
- **[A workspace for an assistant](docs/features.md#a-workspace-for-an-assistant).** `streamlog mcp`, over
  the Model Context Protocol.

## Where to go on

| You want to | Read |
| --- | --- |
| learn the language by writing programs | [First steps](docs/guides/first-steps.md), from a first program to a small server |
| come from another language | the guides for [Prolog](docs/guides/from-prolog.md), [KL1 and GHC](docs/guides/from-kl1.md), [actors](docs/guides/from-actors.md) and [Datalog](docs/guides/from-datalog.md) |
| see programs | [`examples/`](examples/README.md), each with the trace it is tested against |
| run, test and query programs, choose a device, use the browser page | [`docs/running.md`](docs/running.md) |
| run StreamLog inside a program in Rust | the crate [`streamlog-host`](https://docs.rs/streamlog-host) (`streamlog-host = "=1.0.0-beta.16"`) and [*Embedding*](docs/syntax.md#embedding) |
| write StreamLog with Claude Code | [`docs/claude-code.md`](docs/claude-code.md): skills and a workspace server |
| look something up | [`docs/syntax.md`](docs/syntax.md), normative for what the specification leaves open |
| build and test it, or find your way in the source | [`docs/building.md`](docs/building.md), [`docs/layout.md`](docs/layout.md) |
| know what exactly is proved | [`proofs/README.md`](proofs/README.md) |
| know whose ideas it rests on | [`docs/credits.md`](docs/credits.md) |

## How it was made

Little in it is new by itself: [`docs/credits.md`](docs/credits.md) names the work of others that it rests on, and says what was taken from whom.

The specification is its author's. The code, the proofs and the documents were written by Claude, Anthropic's model, on the author's decisions: that is what
the line at the top means. We know of no review by an outside expert yet. So don't take our word for it: the specification, the tests, the proofs and the
[errata](spec/ERRATA.md) are all here, and an outside eye is what this beta needs most.

## Reporting and asking

You need no fix and no analysis to help:

- **A crash, a wrong answer, a mistake in a text**, or something awkward: open an
  [issue](https://github.com/bojingler/StreamLog/issues/new/choose).
- **A question or an idea**: write in the [discussions](https://github.com/bojingler/StreamLog/discussions).
- **A problem that somebody could use against somebody else**: report it in private, as [`SECURITY.md`](SECURITY.md) says.

[`CONTRIBUTING.md`](CONTRIBUTING.md) says what makes a report useful, and what to know before you send code.

## License

MIT. See [`LICENSE`](LICENSE).
