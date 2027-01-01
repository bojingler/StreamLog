# StreamLog

> "Claude and I have decided to make it. The West must decide what to do about it..."
> — after Feigenbaum and McCorduck, *The Fifth Generation* (1983)

**StreamLog is a small programming language in which rules decide and tasks act.** The rules are logic, as in Prolog and
Datalog: they search, or compute whole relations, and change nothing. The tasks run at the same time, talk over channels, ask the
rules, and act on the answers. Why a relation holds can be explained, row by row, and a run can be recorded and replayed.

It takes up the line of KL1, the language of Japan's Fifth Generation project ([why](#why)), with a formal specification first and
an implementation that is checked against it.

**Try it** [in the browser](https://bojingler.github.io/StreamLog/), with nothing to install, or on the command line (Rust 1.85 or later):

```
cargo install streamlog --version 1.0.0-beta.24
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

**What can be explained, and what not.** `explain` is for *relations*: tables, and rules that only combine rows, compare, count or
compute from them, like `in` and `may` above. The checker calls them GPU-eligible, but no GPU is needed. A predicate that takes a list or
another structure apart, or that needs an input value to begin with, is searched from the top down as in Prolog. `streamlog query` gives its answers,
and `explain` refuses it and says which condition it misses ([*Explanations*](docs/reference/queries.md#explanations)).

There is a second syntax, the notation of the specification; both read into the same program ([`docs/language/syntax.md`](docs/language/syntax.md)).

## What it is good for, and what not

**Today it is for study, teaching and experiment:**

- learning or teaching concurrent logic programming, and what became of the ideas of the Fifth Generation;
- language research: a specification, a reference machine, machine-checked proofs and tests of one language, kept together;
- trying out exact decisions by rules over relations, which can be explained, inside a Rust program or behind a pipe: permissions, dependencies, what an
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

- **The language.** Search closed inside concurrent tasks, promises that have exactly one owner and that no clause can forget, groups of tasks that report how they
  ended, and Datalog, in one small language: we know of no other that has all of these. Flix comes closest: it joins Datalog with channels and structured concurrency, and goes further in places, since its constraints are values and it has
  fixpoints over lattices. StreamLog has no aggregates inside a recursion.
- **Relations.** Very fast on a narrow class. Two standard questions about public graphs of up to 65,536 nodes take 0.04 to 1.2 seconds to compute on one machine, and 0.14 to 1.8 from start to answer; the GPU engines [GPUlog](https://arxiv.org/abs/2311.02206) and
  [SRDatalog](https://arxiv.org/abs/2604.20073) report one to several seconds for those they share with us, on other hardware. That is the merit of
  bit matrices, which [RecStep](https://arxiv.org/abs/1812.03975) used for the same questions in 2018, and for some of the graphs of a search for each node by itself. On rules with many joins, as
  program analysis has them, those engines are built to be fast, and we have shown nothing comparable.
- **GPUs.** Bulk queries run on Metal, CUDA and OpenCL with the same results as on the processor. They are seldom faster there.
- **Search.** 92 million inferences a second on one core of an M4 Max. SICStus Prolog
  [publishes 303 million](https://sicstus.sics.se/performance.html) for the same classic program on an older Intel processor.
- **Concurrency.** When no task can move any more, the run ends and says of every task what it waits for; tasks that are stuck while others go on
  are not reported (`run --inspect` shows them). Every interleaving of a program with few states can be explored, and the recording of a small run be replayed on the reference machine. We have not compared the runtime with Erlang's or Go's, and it runs on one machine only.
- **Proofs.** The theorems of the specification are proved in Lean. **They are about the language, not about the Rust code**, which is
  held to the language by tests: every case of the specification, and generated programs compared with the reference machine.

```mermaid
%%{init: {"flowchart": {"wrappingWidth": 420}}}%%
flowchart TB
    spec["Specification"] -- "its theorems proved" --> lean["Lean 4"]
    spec -- "its rules, one by one" --> psi["Reference machine (Rust)"]
    psi -- "tests compare every step" --> pim["Parallel runtime (Rust)"]
    psi -- "tests compare the answers" --> delta["Bulk engine, GPUs (Rust)"]
```

  [How StreamLog is checked](docs/verification/README.md) says what each arrow shows and what it doesn't.

The measurements, their conditions and what they do not show are in [`docs/performance/measurements.md`](docs/performance/measurements.md).

## Status

Version `1.0.0-beta.25`, a beta, and young (the last release is `1.0.0-beta.24`): the first commit is of 8 December 2026. We know of no use outside this project yet, and it is
not meant for production.

**The language is settled.** Its [specification](spec/foundation_specification.md), now v0.13.13, was closed on 2026-12-24 and reopened on 2027-01-01 to
correct an omission in its text. The promise stands: a program that this version accepts is accepted by every later one and keeps its meaning, unless it was
accepted by mistake, against the specification. [What is
promised](docs/reference/compatibility.md) is written down, and a test holds every version to it with the 588 programs of the [compatibility
corpus](corpus/README.md). `1.0.0` follows six months after StreamLog was first used by somebody outside this project, if the last six months brought no
erratum and no change of meaning ([`ROADMAP.md`](ROADMAP.md)). **If you use it for something of your own, however small, please [tell
us](https://github.com/bojingler/StreamLog/discussions/categories/show-and-tell).**

It runs on macOS on Apple silicon, and on Linux and Windows 11 on x86-64. [`docs/README.md`](docs/README.md) says part by part what works and how it was
checked, and [`CHANGELOG.md`](CHANGELOG.md) what changed.

## Why

StreamLog is a concurrent logic language in the tradition of the Fifth Generation Computer Systems project: communicating tasks, logic variables,
encapsulated search, and bulk queries over relations. From 1982 on that project built machines for *reasoning*, for *coordinating* and for *knowing*, and
KL1 was the language of its parallel ones. The machines are gone. The idea is not: programs that decide by rules one can read, and act in parallel. It fits the present, in which
models propose and something exact has to decide.

The project left four things open, and they are what a modern take has to answer:

1. **Search was given up for concurrency.** KL1 never backtracks, so nobody could simply ask a knowledge base. Here rules search, tasks act, and
   `once`, `if` and `all` are the only doors between them.
2. **Little was checked before a program ran.** Here types, the direction of every argument and the single use of every promise are checked, and a run in which nothing
   can move any more ends with a report.
3. **The knowledge base lived beside the language.** Here tables and rules are part of it.
4. **The machines were built for the language.** Here the parallel inference machine is the computer you have.

What it does not take over is KL1's shared, partly filled variables: tasks exchange whole values, over channels and futures
([for KL1 programmers](docs/guides/from-kl1.md)).

The names are borrowed with respect. **PSI** was the Personal Sequential Inference machine; here it is the sequential reference
machine. **PIM** was the Parallel Inference Machine; here it is the parallel runtime. **Delta** was the relational database
machine; here it is the engine for bulk queries. And speed is given in LIPS, logical inferences per second, as it was then.
More about the heritage, and what others made of it, is in the [roadmap](ROADMAP.md#where-streamlog-comes-from).

## What the language has

Each in a line; [`docs/language/README.md`](docs/language/README.md) describes them in detail:

- **[Two worlds](docs/language/search.md).** `pred` is pure and backtracks; `proc` is deterministic
  and has effects; `once`, `if` and `all` are the only doors into a search.
- **[Modes and linear promises](docs/language/modes.md).** Inputs `+`, outputs `−`;
  the right to bind a future (`φ!`) is used exactly once.
- **[Tasks, channels, futures](docs/language/concurrency.md).** `spawn`, bounded channels, and
  futures that a failing task poisons.
- **[Failure and capabilities](docs/language/concurrency.md#what-a-failure-reaches).** Channel ends that close,
  promises sent in messages, groups of tasks that report how their members ended.
- **[Bulk queries](docs/language/relations.md).** `tabled all` and `@gpu all`: Datalog bottom-up, on
  the cores or a GPU; `@gpu` never changes a result.
- **[Negation, aggregates, relations as values](docs/language/relations.md#negation-and-counting).**
  Stratified `not`, `count`, `sum`, `min`, `max`; knowledge that changes as a set value.
- **[Built-in predicates](docs/language/README.md#built-in-predicates).** Exact integers, strings, sets, and
  comparison in the canonical order.
- **[Type parameters and the prelude](docs/language/types.md#data-types).** `list(α)`,
  `option(α)`, `pair(α, β)`; every instance determined.
- **[Exact rationals](docs/language/types.md).** The base type `rat`: `1/2`, and `4/2` is `2`.
- **[Operators and lists](docs/language/README.md#operators-and-lists).** `x + 1`, `x < y`, `[h | t]`, expanded
  into calls of the built-ins.
- **[Patterns and clause sets](docs/language/README.md#patterns-and-clause-sets).** Heads that take arguments
  apart, guards, and coverage checked.
- **[Qualified names](docs/language/README.md#qualified-names).** `geo::area`: a namespace that is spelling only.
- **[Included files and a standard library](docs/language/README.md#included-files-and-a-standard-library).**
  `listkit`, `mapkit`, `numkit`, `textkit`, and `host` for the clock, timers, files and TCP.
- **[Tables from files, results to files](docs/language/README.md#tables-from-files-results-to-files).** TSV,
  JSON and JSON Lines, read and written exactly; programs on public data.
- **[Talking to other programs](docs/language/README.md#talking-to-other-programs).** One event per line, as text
  or JSON; a clock, files and TCP from the host, files and TCP only as far as the command line grants them.
- **[Queries and explanations](docs/language/README.md#queries-and-explanations).** `streamlog query` for every pure predicate, `explain`
  and `plan` for relations.
- **[Tests in the program file](docs/language/README.md#tests-in-the-program-file).** Expected traces, a search for
  rare deadlocks in up to 5,000 states, and a clock, files and clients of the test's own.
- **[Runs you can check](docs/language/README.md#runs-you-can-check).** Record and replay on the reference
  machine, counters, batches, and an inspector.
- **[A workspace for an assistant](docs/language/README.md#a-workspace-for-an-assistant).** `streamlog mcp`, over
  the Model Context Protocol.

## Where to go on

| You want to | Read |
| --- | --- |
| learn the language by writing programs | [First steps](docs/guides/first-steps.md), from a first program to a small server |
| come from another language | the guides for [Prolog](docs/guides/from-prolog.md), [KL1 and GHC](docs/guides/from-kl1.md), [actors](docs/guides/from-actors.md) and [Datalog](docs/guides/from-datalog.md) |
| see programs | [`examples/`](examples/README.md), each with the trace it is tested against |
| run, test and query programs, choose a device | [`docs/guides/running.md`](docs/guides/running.md) |
| write a relation so that it is fast | [`docs/performance/choosing-a-form.md`](docs/performance/choosing-a-form.md) |
| run StreamLog inside a program in Rust | the crate [`streamlog-host`](https://docs.rs/streamlog-host) (`streamlog-host = "=1.0.0-beta.24"`) and [`docs/integrations/rust.md`](docs/integrations/rust.md) |
| try rules that you wrote for Soufflé | [`docs/integrations/souffle.md`](docs/integrations/souffle.md): a translator |
| write StreamLog with Claude Code | [`docs/integrations/claude-code.md`](docs/integrations/claude-code.md): skills and a workspace server |
| look something up | [`docs/README.md`](docs/README.md), all pages by topic; [`docs/language/syntax.md`](docs/language/syntax.md) is the syntax |
| build and test it, or find your way in the source | [`docs/implementation/building.md`](docs/implementation/building.md), [`docs/implementation/layout.md`](docs/implementation/layout.md) |
| know how it is checked | [`docs/verification/README.md`](docs/verification/README.md) |
| understand and judge the whole, as a researcher would | [`docs/white-paper.md`](docs/white-paper.md): design, theorems, implementation, measurements, related work and limits in one paper |
| know what exactly is proved | [`proofs/README.md`](proofs/README.md) |
| know whose ideas it rests on | [`docs/credits.md`](docs/credits.md) |

## How it was made

Little in it is new by itself: [`docs/credits.md`](docs/credits.md) names the work of others that it rests on, and says what was taken from whom.

The specification is its author's; an AI model helped to check it for consistency. Another one, Anthropic's Claude, later wrote the code, the proofs and
the documents on the author's decisions: that is what the line at the top means. Some passages of the specification were taken from its proposals. We know
of no review by an outside expert yet. So don't take our word for it: the specification, the tests, the proofs and the [errata](spec/ERRATA.md) are all
here, and an outside eye is what this beta needs most.

## Reporting and asking

You need no fix and no analysis to help:

- **A crash, a wrong answer, a mistake in a text**, or something awkward: open an
  [issue](https://github.com/bojingler/StreamLog/issues/new/choose).
- **A question or an idea**: write in the [discussions](https://github.com/bojingler/StreamLog/discussions).
- **A problem that somebody could use against somebody else**: report it in private, as [`SECURITY.md`](SECURITY.md) says.

[`CONTRIBUTING.md`](CONTRIBUTING.md) says what makes a report useful, and what to know before you send code.

## License

MIT. See [`LICENSE`](LICENSE).
