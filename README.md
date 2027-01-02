# StreamLog

> "Claude and I have decided to make it. The West must decide what to do about it..."
> — after Feigenbaum and McCorduck, *The Fifth Generation* (1983)

*The line is meant literally: an AI model wrote the code and the proofs, a person the specification and the decisions. [How it was made](#how-it-was-made)*

**StreamLog is a small programming language in which rules decide and tasks act.** The rules are logic, as in Prolog and
Datalog: they search, or compute whole relations, and change nothing. The tasks run at the same time, talk over channels, ask the
rules, and act on the answers. Why a relation holds can be explained, row by row, and a run can be recorded and replayed.

It takes up the line of KL1, the language of Japan's Fifth Generation project ([why](#why)).

**It is also a worked example** of how software can be made with an AI and still be held to something: a formal specification that a person has authorized, proofs, and checks
that are themselves checked. What went wrong on the way is published with the rest.

**Try it** [in the browser](https://bojingler.github.io/StreamLog/), with nothing to install; take a [ready-made program](https://github.com/bojingler/StreamLog/releases/latest) for macOS
(Apple silicon), Linux (x86-64 and ARM64) or Windows (x86-64); or build it with Rust 1.85 or later:

```
cargo install streamlog --version 1.0.0-beta.34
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

% A task: it takes a request from outside, computes what X may use, answers, and goes on.
:- proc serve(+pair(string, string)).
serve(pair(X, Thing)) :-
    Mine = tabled all(T : may(X, T)),
    if member(Thing, Mine)
    then answer ! "yes", ask ? Q, serve(Q)
    else answer ! "no", ask ? Q, serve(Q).

main :- ask ? Q, serve(Q).

% Its test, which `streamlog test` runs:
% input: ask?pair("alice","database")
% input: ask?pair("bob","database")
% events: ask?pair("alice","database") answer!"yes" ask?pair("bob","database") answer!"no"
```

`tabled all` computes what somebody may use as a relation, which also ends if groups contain each other. With `if may(X, Thing)` the rules would be searched one way after another, as in Prolog. In such groups a request that has to be refused
would then never get its answer ([which form when](docs/language/search.md)).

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

**`explain` is for relations**: tables, and rules that only combine rows, compare, count or compute from them, like `in` and `may`. Other predicates, which take a list apart or need an input to begin with, are searched as in Prolog, and
`explain` says which condition they miss ([more](docs/reference/queries.md#explanations)). **`query` always searches as Prolog does.** So a rule that calls itself first, `path(X, Z) :- path(X, Y), edge(Y, Z)`, goes round for ever there;
inside a program `tabled all` computes the whole relation instead, and so does `explain`.

There is a second syntax, the notation of the specification; both read into the same program ([`docs/language/syntax.md`](docs/language/syntax.md)).

## How it was made

The specification is its author's; an AI model helped to check it for consistency. Another one, Anthropic's Claude, wrote the code, the proofs and the documents on the author's
decisions, and some passages of the specification were taken from its proposals. **No person has reviewed the code**, and we know of no review by an outside expert. Nobody has to take our word, then. What stands in its place:

- **The specification decides.** The model may not change it. Where the two disagree, the program is wrong, or there is an [erratum](spec/ERRATA.md): twelve so far, found by the proofs, while implementing and testing, and by AI agents that wrote parts of the implementation anew from the text. None was found by a person from outside yet.
- **Proofs in Lean** of the specification's theorems. **They are about the language, not about the Rust code.** What connects the two is tests: required cases, and generated programs whose runs a simple reference machine follows step by step. Since `1.0.0-beta.27` a checker that is itself proven
  [computes single runs anew](proofs/README.md#what-runs): a run that it accepts is one that the specification allows. Of small programs it names *all* traces, for given inputs too, and in 6,607 different programs the reference machine showed exactly these. That a program is well-typed, as the theorems ask, a type checker decides that is proven as well.
- **Checks of the checks.** Faults are planted to see whether the tests notice. Three agents who had only the specification wrote type checkers of their own, which agree with ours on [almost 26,000 programs](experiments/lowering/RESULTS.md); two without it did not.
  A [table](conformance/coverage/README.md) says for each sentence of the specification what would fail if the program violated it.
- **What got through is on record.** Sixteen faults reached a release, and none was found by a required case; to one a planted fault led, by going unnoticed. [How StreamLog is checked](docs/verification/README.md) says what each check shows, and what it doesn't.

```mermaid
%%{init: {"flowchart": {"wrappingWidth": 420}}}%%
flowchart TB
    spec["Specification"] -- "its theorems proved" --> lean["Lean 4"]
    spec -- "its rules, one by one" --> psi["Reference machine (Rust)"]
    psi -- "tests compare every step" --> pim["Parallel runtime (Rust)"]
    lean -- "a proven checker names all traces of small programs" --> psi
    lean -- "and computes single runs anew" --> pim
    psi -- "tests compare the answers" --> delta["Bulk engine, GPUs (Rust)"]
```

An outside eye is what this needs most. There is a [package](experiments/outside-check/owner/README.md) for a person, or for an AI model of another family, who wants to check StreamLog from the text of its specification alone. One such model, OpenAI's GPT-6-Luna, has written a second reference machine with it: [what came out](experiments/outside-check/LUNA6.md). No difference spoke against StreamLog. No person has done it yet.

Little in the language is new by itself: [whose work it rests on](docs/credits.md).

## What it is good for, and what not

**Today it is for study, teaching and experiment:**

- **a case to study**: what happens when a model writes a language from a specification, with the errors left in the record;
- learning or teaching concurrent logic programming, and what became of the ideas of the Fifth Generation;
- language research: a specification, a reference machine, machine-checked proofs and tests of one language, kept together;
- Datalog of middle size in the memory of one machine, if a new language is not too high a price;
- trying out exact decisions by rules that can be explained. There are two [applications](apps/README.md) of this kind, young and used by nobody yet: a gate that stops AI agents from leaking what they have read, and who may do what, and why, for models of OpenFGA.

**It is not for** production, clusters, numerical work, constraint solving, shortest paths and other aggregates inside a recursion, or programs that exist in Prolog or KL1. For these there is something better:

| You need | Look at |
| --- | --- |
| Datalog over large data | [Soufflé](https://souffle-lang.github.io/), [FlowLog](https://github.com/flowlog-rs/flowlog), or recursive SQL in a database you have |
| Logic programming with libraries and constraints | [SWI-Prolog](https://www.swi-prolog.org/), [SICStus Prolog](https://sicstus.sics.se/) |
| To run programs in KL1 | [KLIC](https://www.uedalab.jp/software.html) |
| Datalog inside a modern functional language | [Flix](https://flix.dev/) |
| Authorization in production, for AI agents too | [Cedar](https://www.cedarpolicy.com/), [OpenFGA](https://openfga.dev/) |
| Concurrent services that must stay up | Erlang or Elixir, Go |

## Is it state of the art?

Not as a whole. Each of these is ahead in its own field; what is unusual here is the combination, and how closely it is checked.

- **The language.** Search closed inside concurrent tasks, promises that no clause can forget, groups of tasks that report how they ended, and Datalog, in one small language: we know of no other that has all of these. The parts are known
  ([linear promises](https://doi.org/10.4230/LIPIcs.ECOOP.2021.13), for one). Flix comes closest, and its constraints over lattices go further; among the concurrent logic languages of today it is [GLP](https://arxiv.org/abs/2510.15747).
- **Relations on the processor: good, on few questions.** On the same machine StreamLog took 1.8 to 2.7 seconds for three program analyses and a medical ontology, where Soufflé 2.5 took 6.6 to 25; of the seven kinds of question in our
  [comparison](public-data/souffle/README.md) it was slower in one, and it took up to 3.6 times the memory. It has no optimizer for the order of joins beyond simple rules. Where nearly every pair is an answer, products of
  bit matrices make it very fast, as [RecStep](https://arxiv.org/abs/1812.03975) did before.
- **Relations on a GPU: behind.** Bulk queries run on Metal, CUDA and OpenCL with the same results as on the processor, and are seldom faster there. [SRDatalog](https://arxiv.org/abs/2604.20073) reports 0.3 to 1 second on one GPU for three of the
  four questions above, without loading the facts.
- **Search: behind.** 92 million inferences a second on one core of an M4 Max. SICStus Prolog [publishes 303 million](https://sicstus.sics.se/performance.html) for the same classic program on an older Intel processor.
- **Concurrency: one machine only.** When no task can move any more, the run ends and says of every task what it waits for; tasks that are stuck while others go on are not reported (`run --inspect` shows them). Every interleaving of a program with few
  states can be explored. We have not compared the runtime with Erlang's or Go's.
- **Verification: more than most young languages have, and less than the best.** [Cedar](https://arxiv.org/abs/2407.01688) tests its program against the very model that its proofs are about. Here the rules in Lean and the reference machine are two
  transcriptions of one text. A proven checker joins them for the runs that it is given, and for all runs of small programs without input; what is missing is on the [roadmap](ROADMAP.md#the-beta-period).

The measurements, their conditions and what they do not show are in [`docs/performance/measurements.md`](docs/performance/measurements.md).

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

- **[Two worlds](docs/language/search.md).** `pred` is pure and backtracks; `proc` has effects; `once`, `if` and `all` are the only doors between them.
- **[Modes and linear promises](docs/language/modes.md).** Inputs `+`, outputs `−`; the right to bind a future (`φ!`) is used exactly once.
- **[Tasks, channels, futures, groups](docs/language/concurrency.md).** Channel ends that close, promises in messages, failures that a group reports.
- **[Bulk queries](docs/language/relations.md).** `tabled all` and `@gpu all`: Datalog with negation and aggregates, on the cores or a GPU.
- **[Types](docs/language/types.md).** Type parameters, exact integers and rationals, strings, sets; [patterns](docs/language/README.md#patterns-and-clause-sets) whose coverage is checked.
- **[Files, clock and TCP](docs/language/README.md#talking-to-other-programs)**, as far as the command line grants them; [tables](docs/language/README.md#tables-from-files-results-to-files) from TSV and JSON; a small [standard library](docs/language/README.md#included-files-and-a-standard-library).
- **[Tools](docs/language/README.md#queries-and-explanations).** `query`, `explain`, `plan`; [tests in the program file](docs/language/README.md#tests-in-the-program-file); [record and replay](docs/language/README.md#runs-you-can-check);
  a [workspace for AI assistants](docs/language/README.md#a-workspace-for-an-assistant) over MCP.

## Status

Version `1.0.0-beta.34`, a beta, and young: the first commit is of 8 December 2026. We know of no use outside this project yet, and it is not meant for production.

**The language is settled**, in [specification](spec/foundation_specification.md) v0.13.16. A program that this version accepts is accepted by every later one and keeps its meaning, unless it was accepted by mistake, against the specification; a test holds every
version to this with 588 recorded programs ([what is promised](docs/reference/compatibility.md)). `1.0.0` follows six months after somebody outside this project first used StreamLog, if the last six months brought no erratum and no change of meaning.
**If you use it for something of your own, however small, please [tell us](https://github.com/bojingler/StreamLog/discussions/categories/show-and-tell).**

It runs on macOS on Apple silicon, and on Linux and Windows 11 on x86-64; [`docs/README.md`](docs/README.md) says part by part what works and how it was checked, and [`CHANGELOG.md`](CHANGELOG.md) what changed.

## Where to go on

| You want to | Read |
| --- | --- |
| learn the language | [First steps](docs/guides/first-steps.md), or the guides for those who know [Prolog](docs/guides/from-prolog.md), [KL1 and GHC](docs/guides/from-kl1.md), [actors](docs/guides/from-actors.md) or [Datalog](docs/guides/from-datalog.md) |
| see programs | [`examples/`](examples/README.md), each with the trace it is tested against |
| run, test and query programs | [`docs/guides/running.md`](docs/guides/running.md), and for speed [choosing a form](docs/performance/choosing-a-form.md) |
| use it with something else | [a program in Rust](docs/integrations/rust.md) (`streamlog-host = "=1.0.0-beta.34"`), [Claude Code](docs/integrations/claude-code.md), [rules written for Soufflé](docs/integrations/souffle.md) |
| look something up | [`docs/README.md`](docs/README.md), all pages by topic; the [syntax](docs/language/syntax.md) |
| build it, or find your way in the source | [building](docs/implementation/building.md), [layout](docs/implementation/layout.md) |
| judge it as a researcher would | the [white paper](docs/white-paper.md), [how it is checked](docs/verification/README.md), [what is proved](proofs/README.md), [whose ideas it rests on](docs/credits.md) |

## Reporting and asking

You need no fix and no analysis to help:

- **A crash, a wrong answer, a mistake in a text**, or something awkward: open an
  [issue](https://github.com/bojingler/StreamLog/issues/new/choose).
- **A question or an idea**: write in the [discussions](https://github.com/bojingler/StreamLog/discussions).
- **A problem that somebody could use against somebody else**: report it in private, as [`SECURITY.md`](SECURITY.md) says.

[`CONTRIBUTING.md`](CONTRIBUTING.md) says what makes a report useful, and what to know before you send code.

## License

MIT. See [`LICENSE`](LICENSE).
