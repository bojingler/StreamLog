# Roadmap

This page says where StreamLog is going: the releases that lead from the first alpha
release to the first beta, and what comes after it. What exists today is in the
status table of [`README.md`](README.md); what has been done, with its results and
measurements, is in [`CHANGELOG.md`](CHANGELOG.md). An item leaves this page when it is
done.

The versions, the order of the releases and the decisions listed under *Decided* are
agreed (2026-12-09 and 2026-12-10). What each release contains is the plan as proposed. The language is
defined by the specification, and the implementation does not edit it: each release names
what a next version of the specification would have to take up, and its text is for its
author to write. Where the implementation disagrees with a verdict of the specification,
the finding goes to `spec/ERRATA.md`.

## Where StreamLog comes from

StreamLog continues the KL1 line of the Fifth Generation project (README, *Lineage*). That
project built three lines of machines, and each stands for something an application does:

| The project's machine | What an application does | In StreamLog |
| --- | --- | --- |
| PSI, the sequential inference machine | **Reasoning**: search and inference over terms | `pred` and the query forms `once`, `if` and `all`; the reference machine |
| PIM, the parallel inference machine, whose operating system PIMOS was written in KL1 | **Coordinating**: many processes that talk over streams | `proc`, tasks, channels and futures; the parallel runtime |
| Delta, the relational database machine, and after it the knowledge base systems Kappa and Quixote | **Knowing**: facts and rules in bulk | `table`, `tabled all` and `@gpu all`; the bulk engine and its devices |

At its end the project showed what the line could do: a theorem prover that settled open
questions about quasigroups (MGTP), the alignment of protein sequences, the routing and the
simulation of circuits, legal reasoning (HELIC-II), a Go player, and parallel parsing of
natural language. The project that followed it brought KL1 to ordinary machines with KLIC,
which compiles it to C.

It left four things open. They are what a modern take has to answer, and later work in the
line pointed the way: modes and linearity for Flat Guarded Horn Clauses, encapsulated
search in AKL and Oz.

1. **Search was given up for concurrency.** KL1 commits to one clause and never backtracks,
   so a knowledge base could not simply be asked: a search had to be rewritten by hand into
   processes. StreamLog keeps both and keeps them apart: `pred` searches, `proc` acts, and
   the query forms are the only doors between them (§0, item 1).
2. **Little was checked before a program ran.** A process could wait for ever on a variable
   that nobody would bind, which the garbage collector of KLIC found and reported while the
   program ran, and two could bind the same one. StreamLog checks types, modes and the
   single use of every promise, reports a deadlock with every task and what it waits for,
   and has its metatheory checked by machine.
3. **The knowledge base lived beside the language**, in systems of its own. Here tables and
   rules are part of the language, and a bulk query is a query form whose placement on a
   device changes no result (Theorem 4), as a pragma of KL1 never changed the correctness
   of a program.
4. **The machines were built for the language.** Here the parallel inference machine is the
   cores and the GPU of an ordinary computer, behind a device contract.

One lesson is about the project and not about the language: it was judged by its
applications, and for most of its life they ran only on its own machines. So this roadmap
is ordered by applications. Every release is defined by programs that must run, and they
are kept in the repository and tested like every other claim.

The goal itself stayed out of reach. The plan of 1981 named the applications the machines
were for: machine translation, consultation systems, an intelligent programming system and
intelligent VLSI design. The speed it asked for, 100 M to 1 G logical inferences per
second, was reached at its lower end: the evaluators of 1992 credit a parallel inference
machine with about 100 M. The applications were not. One of the evaluators wrote that the
announcement had raised expectations which the project could never have satisfied, and
that perhaps too great a part of the effort had gone into hardware and operating systems
and not into the knowledge processing software and the applications at the centre of the
plan. Read from today, two things were missing that no inference machine supplies: the
knowledge, which had to be written down by hand, rule by rule, and a way into language,
speech and images. The programme that followed in 1992, Real World Computing, counted on
neural networks for the second.

Both exist now. A language model reads and writes ordinary language, and it brings
knowledge that nobody wrote down as rules. What it cannot be relied on for is what this
line was always about: an inference that is exact, a decision that can be explained, a run
that can be repeated. The *Outlook* below is the application that follows from this.

## What people will want to do with it

Three kinds of people come to a language: those who try it for an hour, those who challenge
it, against the systems they know and against its own claims, and those who build something
with it. For each of the three roles above: what they will want, what works today, and
what is missing. Everything under *Works today* was run for this page or is tested by the
suites.

### Reasoning

- **Try.** Factorial and Fibonacci; append and reverse; a family tree; map colouring; the
  eight queens; the Towers of Hanoi; the zebra puzzle; sudoku.
- **Challenge.** Naive reverse against a Prolog, in LIPS; all solutions of the queens on
  every core; SEND+MORE=MONEY; a model-generation prover on quasigroup problems, as MGTP
  was; a left-recursive grammar; a predicate run backwards.
- **Build.** Rules that must be exact and must explain themselves: law, tax, eligibility,
  compliance (the line of HELIC-II); type checkers and static analysers; planners,
  schedulers and configurators; symbolic algebra; parsers.
- **Works today.** Search over declared data and tables, for the first answer or for all of
  them, spread over idle workers; unification with the occurs check; symbolic work on
  terms. Map colouring finds its first colouring and all six; naive reverse runs at
  7.95 M LIPS on one worker; the derivative of a polynomial is four clauses. Exact
  integers and rationals, comparisons, lists of any element type, patterns in clause
  heads, a standard library, and queries asked at a prompt (`streamlog query`). Negated
  calls and the aggregates `count`, `sum`, `min` and `max` of specification v0.12, on both
  machines.
- **Missing.** Constraints; a complete search strategy.

### Coordinating

- **Try.** Ping-pong; producer and consumer; the sieve of Eratosthenes as a chain of filter
  tasks, the classic of the line; the dining philosophers; a counter or a bank account as a
  server.
- **Challenge.** A million tasks; a ring of tasks that pass a token; a bounded buffer under
  a slow consumer; "make it deadlock and see what it says"; the idioms of KL1 that need a
  variable to travel, incomplete messages and difference lists; a worker that dies: who
  notices?
- **Build.** Services with a task per request; pipelines and stream processing; workflows
  with timeouts and compensation; discrete-event simulation, as the project's logic
  simulator was; the orchestration of tools and assistants, where every request must be
  answered or fail visibly; small protocols, verified by exploring every interleaving.
- **Works today.** Tasks created while the program runs, a million alive at a time by
  default; bounded mailboxes that hold a sender back; futures whose promise is used exactly
  once; a fair scheduler; the deadlock report; the exit statuses; a line protocol and a
  Rust host. Two dining philosophers deadlock under some schedules, and the report names
  both tasks and the channel each waits on.
- **Missing.** A failure that reaches the receivers of a dead task; a promise sent in a
  message; time, files, sockets, random numbers; structured data at the boundary; every
  interleaving from the command line; groups of tasks with a budget; a run that a signal
  stops and that still reports.

### Knowing

- **Try.** Ancestors; paths in a graph; who reports to whom; same generation.
- **Challenge.** The closure of a graph with millions of edges, against Soufflé and the GPU
  Datalog engines; the points-to analysis of a real program; the closure of an ontology;
  "is `@gpu all` ever different from `tabled all`?", asked on the user's own GPU; an NVIDIA
  card.
- **Build.** Program analysis; authorization (who may do what, over a graph of groups and
  resources, a task per request, evaluated in batches); knowledge graphs; which products a
  vulnerable package reaches; attack graphs; a knowledge base for an assistant.
- **Works today.** Tables written in the source; rules with recursion over them
  (`tabled all`, `@gpu all`), which always terminate; requests collected into batches; the
  devices `cpu`, `cores`, Metal, OpenCL and CUDA, each conforming on real hardware (CUDA
  and OpenCL on an NVIDIA GPU under Linux); a closure of 5.1 M rows in 0.34 s on sixteen
  cores, and in 1.25 s on an RTX 4090, the fastest device of its machine at every size.
  Negation, aggregates, computed values and relations passed as arguments in rules
  (specification v0.12) under `tabled all`, on both machines, and negation under `@gpu
  all` on every device (an anti-join), aggregates and integer arithmetic computed on the
  devices themselves (since 0.2.36), relations as arguments under `@gpu all` (each
  instance computed on the CPU at its first request, and kept while a task holds its
  sets); facts that change while the program runs, as set values a task holds (since
  0.2.37); tables read from files and results written to them; an explanation of each
  answer.
- **Missing.** Rationals computed on the devices (they run on the CPU); the cores of a large
  machine put to full use: on 128 threads `cores` is no faster than on 16 (*After 1.0*,
  *Engines that scale*).

### All three at once

What no ancestor could do in one language, and where StreamLog should be judged in the end:

- an authorization service: a task per request, rules over a relationship graph evaluated
  in batches on a device, exceptions decided by search;
- the exact half of an assistant: a model proposes, rules and facts decide, tasks run the
  tools, and the trace can be replayed. The project called its goal knowledge information
  processing; this is the same goal with the roles divided differently (*Outlook*, below);
- a program analysis that serves an editor: facts change, queries arrive, answers are sets;
- a simulation whose agents consult a rule base.

All four are among the programs of 0.4: they need knowledge that changes (0.3) and a host
(0.4).

### Outlook: an agent with an exact half

The second program of the list above — at its full size — is the application this roadmap
steers by. A model proposes what to do, and since it cannot be relied on to check its own
proposal, the work is divided: the model proposes and a program decides, acts and
keeps the record. That program needs all three roles.

Think of an agent that makes changes to the running systems of a company: it upgrades a
library, rotates a key, grants an access. Many such agents run at a time, each on a request
of its own.

1. **The model proposes.** It sits behind an `Ext` channel, like every tool. What arrives
   from it is a proposal: a tool call with its arguments, a value of a declared type.
   Nothing is done because the model said so.
2. **Facts and rules decide.** The systems are knowledge: who owns what, what runs where,
   what depends on what, who may do what, what must hold before a step. Every proposed call
   is a request to a bulk query: is it allowed, and what does it reach? The requests of all
   agents that wait at that moment are evaluated as one batch, and an exception is decided
   by search. A refusal names its rule, so that the model can propose something else, and
   `streamlog explain` gives the derivation for the record.
3. **Tasks act.** An allowed call is a task that holds the promise of its result. The
   promise cannot be lost (Theorem 3): the task cannot end without resolving it or handing
   it on, and if the task fails, the request fails with it. That is not an answer in time:
   a task may wait for ever. A deadline comes from a timer, and the budget of a whole
   request from the group its tasks run in, whose supervisor hears of a failure and runs
   the compensation.
4. **Knowledge changes.** What the tools report comes back as facts: a new set value, on
   which the next requests are decided.
5. **The record replays.** The run is recorded with its schedule and with every answer of
   the model and of the tools, and is checked to be an execution of the reference machine.
   A review replays it decision by decision, without the model and without the tools.

- **Works today.** A program behind channels, with a host in Rust; rules over tables in the
  source or in files, with order tests, negation and counts, and over facts that change as
  set values a task holds (0.3); requests collected into batches on every device; a refusal
  explained by its derivation (`streamlog explain`); a future
  for each call, whose promise is used exactly once and whose owner the reference machine
  checks after every transition.
- **Runs with a stand-in for the model** since `0.3.24` (`examples/knowledge/agent.kl1`):
  its proposals are decided by a bulk query, refused with their reasons, run as groups,
  rolled back when the tool fails, learned from when they succeed, and its recorded run
  replays on the reference machine. **Missing:** a deadline per call in the same program
  (the workflow shows it with the host's timers), a budget for a group (not in v0.13), and
  sockets (0.4.x); the proof of Theorem 3 for v0.13's process layer is done (`0.3.35`). With a host
  that reaches a real model it is the same program, and through a bridge to the Model
  Context Protocol the tools that assistants already have become its channels.
- **What it asks of speed.** Every call of every agent asks what it reaches, over all the
  systems: a recursive query over millions of facts for each step. How far one machine
  carries this is what *the gigalips* measures (*After 1.0*).
- **What it does not claim.** That the model is right, or the rules: they are typed, moded
  and explained, and as right as their authors. That a call is answered in time without a
  timer.

After 1.0 the same application grows in two directions: replicas of its knowledge that
agree without coordination, and facts that carry who said them (*After 1.0*).

### Outlook: five fields

The same question asked of five fields: what the project did there, what the field wants
today, and what of that StreamLog could reach, with the release whose features each item
needs. This is an outlook. None of these is a program that must run, and no release waits
for one.

Four shapes come back in every field: an exact search or count (0.2), a closure of rules
over many facts (0.3), a system to keep running (0.4), and the agent of the outlook above
with another tool. One limit comes back too: numbers that are not exact, statistics and
learning stay outside the language, behind a channel (*What is not planned*). What is said
here about the project and about the work of others is from the *Sources* at the end of
this page. Of the project's software catalogue twenty entries were read, of a hundred or
more.

#### Economists

- **Then.** No entry of the catalogue that was read is on economics. The nearest are legal
  reasoning (HELIC-II) and a system of agents that allocate tasks.
- **Today.** Law as code: Catala (2021) writes tax law as rules with exceptions, close to
  the text of the statute, and found an error in an existing implementation of French
  family benefits. Who controls a company through the shares of others is the standard
  example of recursive rules with a sum, and the Bank of Italy computes it on real
  ownership data.
- **With 0.2.** A matching market as tasks that propose and accept, with money as exact
  numbers. The outcome of deferred acceptance does not depend on the order of the
  proposals, and `streamlog ref explore` shows that on every interleaving of a small
  market.
- **With 0.3.** Tax and benefit rules over a whole population as one bulk query, each case
  explained by its derivation: the line of HELIC-II at scale.
- **With 0.4.** A market of trader tasks whose run replays exactly.
- **After 1.0.** Company control as a bulk query, which needs a sum inside recursion (*A
  wider bulk engine*).
- **Not here.** Econometrics, estimation, equilibrium models.

#### Biologists

- **Then.** The project's own showcase: the alignment of protein sequences on the parallel
  inference machines, by dynamic programming in three dimensions and by a genetic
  algorithm with one alignment on each processor, and the extraction of motifs. The family
  of languages has modelled cells as well: BioSPI simulates biochemical pathways as
  processes that communicate, on Flat Concurrent Prolog, a close relative of Flat Guarded
  Horn Clauses, the language KL1 was built on.
- **Today.** Knowledge that reasons. The large ontologies of the field, the Gene Ontology
  and SNOMED CT among them, are written for the most part in a profile of OWL in which
  reasoning takes polynomial time, and another profile is defined so that rule engines can
  implement it. What an organism can make from given nutrients is a closure over its
  reactions, and draft networks are repaired with answer set programming (Meneco).
- **With 0.3.** The closure of an ontology with its annotations; the metabolic closure
  with reactions read from files. Its shape runs today (*Chemists*).
- **With 0.4.** A pathway with molecules as tasks, as BioSPI had it, with random numbers
  from the host.
- **After 1.0.** The alignment of sequences as a bulk query, which needs a minimum inside
  recursion (*A wider bulk engine*). The project's own showcase is the item reached last.
- **Not here.** The prediction of structures, statistics on sequencing data, images.

#### Chemists

- **Then.** Chemistry had the first expert system for forming scientific hypotheses:
  DENDRAL, begun in 1965, inferred the structures of molecules from their mass spectra. No
  entry of the catalogue that was read is on chemistry.
- **Today.** The planning of syntheses: since 2018 neural networks guide a tree search
  over symbolic reaction rules. The laboratory that runs itself: in Coscientist (2023) a
  language model plans experiments and carries them out on liquid-handling robots.
- **Works today.** What can be made from what is in stock, as a closure over a table of
  reactions: `avail(P) :- rxn(A, B, P), avail(A), avail(B)`. Run for this page with nine
  compounds and five reactions, it gives the same set on `cpu`, `cores`, Metal and the
  reference machine.
- **With 0.2.** Balancing an equation in exact integers; counting the isomers of a formula
  by search.
- **With 0.4.** The laboratory agent: the agent of the outlook above with a robot as its
  tool. Rules on stock, compatibility and the limits of an instrument decide, and the
  record is the laboratory notebook.
- **After 1.0.** Planning syntheses at scale: applying a reaction rule builds a new
  molecule, which is a constructed term on the device (§6, item 10).
- **Not here.** Quantum chemistry, molecular dynamics, the prediction of properties.

#### Physicists

- **Then.** Engineering rather than physics, in the entries read: the layout and the
  synthesis of circuits, and a design assistant that reasons qualitatively about the
  ranges of the parameters of a circuit (Desq).
- **Today.** Part of the wish is practice. The control software of all four large
  experiments at the LHC is a hierarchy of finite state machines with rules; that of CMS
  has more than 30,000 of them, and was translated into a process algebra to be verified.
  Feynman diagrams are generated by enumeration, each with its exact symmetry factor.
- **With 0.2.** Conservation laws as rules over a table of particles: is this decay
  allowed, and if not, which law forbids it? The diagrams of a small theory, enumerated
  with their factors as exact rationals, as a challenge.
- **With 0.3.** Provenance: the data, the cuts and the calibrations that a result rests
  on.
- **With 0.4.** A detector as a tree of tasks, with commands going down and states coming
  up, and every interleaving of a small subtree explored for deadlocks before it runs. Of
  the items of physics this one fits best.
- **Not here.** Everything numerical. To a physicist StreamLog is the control room and the
  bookkeeper, and never the solver.

#### Mathematicians

- **Then.** The project's best-known result is theirs: MGTP settled questions about the
  existence of quasigroups that had been open, on the parallel inference machines (1993).
  Its constraint languages CAL and GDCC solved polynomial equations with Gröbner bases,
  which B. Buchberger had proposed on a visit in 1987. Size was out of reach: the eighth
  Dedekind number was computed in 1991, and the ninth, of 42 digits, in 2023.
- **Today.** Proofs that a model finds and a machine checks. AlphaGeometry (2024) divides
  the work as the outlook above does: a language model proposes auxiliary points, and a
  symbolic engine, a deductive database with algebraic rules, derives all that follows.
- **With 0.2.** Exact integers and rationals: Bernoulli numbers, the numbers of
  partitions, the small Dedekind numbers. Problems about quasigroups on every core, as
  MGTP searched them.
- **With 0.3.** The deductive database of such a geometry prover: rules without function
  symbols over points, which is what `@gpu all` evaluates, with a proof as the derivation
  of its last fact. How far the plain encoding goes before its relations outgrow the
  limits is to be measured.
- **With 0.4.** The model that proposes the auxiliary point; provers and solvers as tasks
  with a budget.
- **Not here.** A proof assistant; SAT at the size of the large computer proofs.

Mathematicians are nearest: the first release after Alpha serves them, and the heritage is
theirs. Biologists and economists follow with 0.3. Physicists and chemists come with 0.4,
through the control room and the laboratory.

### What is missing, by what it blocks

| Missing | Blocks | Comes with |
| --- | --- | --- |
| A failure that reaches receivers, promises in messages, a host with time, files and sockets | Every program that must stay up | 0.4 |
| A language that no longer changes under a program | Everyone who must keep what they wrote | Beta |
| `cores` that uses every core of a large machine; `xpu` that knows where a GPU pays | Anyone with more than a few dozen cores; bulk queries left to `xpu` | After 1.0 (*Engines that scale*) |
| Answers as a stream, a complete search, several machines, constraints | *After 1.0* says what | After 1.0 |

## Versions

- **Alpha, `0.x.y`.** An alpha release is `0.x.0`; the first is `0.1.0`. Between two
  releases, `y` counts the pushes to the main branch: it names a state of the repository,
  and it is not released. An alpha release promises that what the tools accept is sound as
  far as we know, and that a build can be named. It does not promise that the language
  stays as it is.
- **Beta, `1.0.0-beta.1` or similar.** The language is closed and sound: a program that is
  accepted keeps its meaning from then on. Its meaning is the set of its visible traces,
  outcomes included (§3.7, §4): a later version may produce fewer of them, with a stricter
  scheduler say, but never another one.
- **`1.0.0`**, proposed: a beta that has gone through a stated period, six months say,
  without an erratum and without a change of meaning.

The first alpha release was `0.1.0` (tag `v0.1.0`), the second `0.2.0`, the third `0.3.0`;
each push after it raises the last number until `0.4.0`. The specification has versions of
its own and is at v0.13.2 (2026-12-17, v0.13 of the same day with errata E5 and E6 corrected):
channels that close, promises carried by messages, and groups of tasks that report one
outcome. v0.12.1 (2026-12-16, v0.12 of 2026-12-15 with
three errata corrected) brought negated calls and aggregates in pure clauses,
stratification, and a wider fragment for `tabled all` and `@gpu all`, with relations as
arguments and values computed outside recursion. `0.3.0` implements all of v0.12.1, on both
machines and every device; `0.3.7` reads and checks v0.13, and 0.4 runs it. The path below
would take the specification through more versions to a closed one; how they are cut is its
author's decision. No release has a date, and Beta takes the time that its claim takes.

## How a feature lands

The specification puts two things before any further language feature: an executable
semantics, and checked proofs of the static substitution layer (§6, *Priority*). Both
exist: the reference machine checks configuration typing after every transition, and the
static layer is proved in Lean (README, *Status*). So by the specification's own rule the
language may now grow. It grows under the rules that made the foundation trustworthy:

1. **The specification first.** A feature has its syntax, its typing and its rules there,
   and conformance cases with verdicts and traces derived by hand, as §2.6 and §5 have for
   the language of today.
2. **The reference machine first**, then the parallel runtime, then the devices. Every new
   rule is validated after every transition, and every new test is shown to catch an
   injected fault.
3. **A layer is proved before it is extended**, as §6, item 8, asks of the static layer.
   The proofs of a release are about the layer that the release changes, first as it is and
   then as changed. From 0.2 on, Theorem 1 holds for the whole language of every release,
   and what is proved never shrinks.
4. **Notation is not semantics.** What can be written as a translation into the core
   (operators, list notation, patterns, clause sets) is defined in `docs/syntax.md`, as the
   KL1-flavoured syntax is today, and needs no rule.
5. **Programs that must run.** Each release names its programs. They are kept in a
   directory `examples/` with their traces and run in the tests on both machines, and on
   every device where they have bulk queries.
6. **Documents and skills in the same change** (*Standing work*).

In each release below, only the part headed *For the specification* waits for a new version
of it. The notation, the tools, the engines and the proofs of a layer as it is can start at
once.

## 0.2 — First programs, released as `0.2.0`

*Opened:* the first hour of all three roles, and the classics of the line.

Released on 2026-12-13 (CHANGELOG, `0.2.0`). Built-in predicates with exact integers, set
values and order tests (specification v0.9); type parameters with a prelude, and rationals
(v0.10, v0.10.1); qualified names (v0.11). Operator and list notation, patterns and clause
sets, included files and a standard library (`docs/syntax.md`). `streamlog test`, `query`,
`ref explore` and the workspace server `streamlog mcp`; guides for people who come from KL1,
Prolog, actors and Datalog, grammars for editors, binaries per release and the checker and
reference machine in the browser. The fourteen classics in `examples/`, held to their traces
on both machines, four of them timed on the Linux machine. The proofs of the search layer and of the
type parameters: every fact, lemma and theorem of §4 in the scope of the proof track. The
first evaluation of the skills is in `docs/evaluations/0.2.md`.

What 0.2 leaves:

- **In the specification** (§6 of v0.11), not yet placed in a release: what type parameters
  leave out (item 13: nested data types and polymorphic recursion, parameters on tables and
  GPU-eligible predicates, further prelude types in reserved namespaces, namespaces as
  scopes, a way from a list to a set other than a fold with `set::insert`) and what
  rationals leave out (item 14: conversion between `rat` and `string`, other rounding modes
  and powers, decimal literals). Before Beta each is in the language or declared a
  conservative extension (0.5). Arithmetic in GPU-eligible predicates (item 12) came with
  0.3.
- **Notation and tools.** Modules that hide their helpers (export lists) need scopes; a
  library of the host side (files, a clock) is 0.4's; a grammar for tree-sitter. Listing
  the editor extension in a marketplace is a publication, still to decide; the browser
  page is on the web since 2026-12-17 (<https://bojingler.github.io/StreamLog/>).
- **Engines** (README, *Speed*), moved after 1.0 with those of 0.3 by the owner's decision
  at the 0.3.0 round (*After 1.0*, *Engines that scale*). The hand-over of parts: the
  queens of twelve run 11.5 times as fast on sixteen workers as on one and 26 times on 128,
  with the CPU time growing 4.6
  times, and one `all` of `streamlog bench` gains up to 32 workers and no further. The tree
  of a million tasks gains up to eight workers and loses beyond; it is one of the benchmarks
  of the engines after 1.0. A search
  keeps every frame until it ends: the reversal of 4,000 elements holds 1.7 GB. Reading the
  store took 21 % of the latest profile of sixteen workers. On Windows, on the same processor
  as the Linux machine, one worker takes 1.6 times as long for the queens (timed with
  `0.2.1`), though the naive reverse runs as fast, and batches of requests take two to six
  times as long with the same code (`0.2.2` timed on both): the allocator is the first
  suspect, as it was under Linux before `0.1.2`. The 16 cores of the M4 Max compute a large
  closure three to five times as fast as the 64 of the Threadripper (README, *Speed*).
  Two GPUs give nothing to one closure, and `xpu` still sends its work to `cores` where
  CUDA would be faster.

## 0.3 — Knowledge at scale, released as `0.3.0`

*Opened:* program analysis, authorization, knowledge graphs, graph analytics, chart parsing,
and knowledge that changes while the program runs.

Released on 2026-12-17 (CHANGELOG, `0.3.0`). Specification v0.12 and v0.12.1: negated calls
and the aggregates `count`, `sum`, `min` and `max` in pure clauses, stratification, and a
wider fragment for `tabled all` and `@gpu all`, with relations passed as arguments and values
computed outside recursion, on the reference machine, the parallel runtime and every device.
On the devices a negated call is an anti-join, and aggregates and integer arithmetic are
computed on the device itself (*Decided*, item 34). Knowledge that changes is a set value
that a task holds, and what is computed for a set is released once no task holds it. Tables
read from files and sets written to them, `streamlog explain`, `streamlog plan` and `run
--bulk-report` (*Decided*, item 33). The seven programs of the release in
`examples/knowledge/`, and three of them on public data as well: the RDFS closure of FOAF
(committed beside them) and of schema.org, the points-to analysis on the facts Doop generates
from antlr, and RustSec's advisories against ripgrep's `Cargo.lock` (`public-data/`). The proofs of the bulk layer: Lemma 7,
Theorem 4 (`@gpu` changes no result) and Theorem 5 (the pure fragment is sound and
complete), first for positive rules over tables and then restated for v0.12 on the perfect
model (`proofs/README.md`). The evaluation of the skills is in `docs/evaluations/0.3.md`.

What 0.3 leaves:

- **In the specification.** Recursion through an aggregate (shortest paths, company control)
  comes after 1.0 (*A wider bulk engine*). A finer criterion for arithmetic in recursive
  eligible rules, a well-founded semantics for negation that is not stratified, and the
  variables of an aggregated atom projected away are each to be in the language or declared
  a conservative extension before Beta (0.5). Row types beyond flat records come with GPU
  unification of constructed terms (*After 1.0*).
- **Tools.** XML for tables and written values, the RDF formats, CSV, and standard streams
  in an encoding other than UTF-8 (`--io-encoding`): none is placed in a release.
- **Engines and devices.** The engine optimizations and the measurements that this section
  named — merging instead of sorting again, the limit of 2²⁶ rows, `xpu`'s cost model,
  `cores` on a large machine, where a GPU pays, and the gigalips — moved after 1.0 by the
  owner's decision at the release round (*After 1.0*, *Engines that scale*). Rationals,
  strings and sets that rules make under `@gpu all` are computed on the CPU and read by the
  device as a table; a value column beside each code column would carry them, if analytics
  need rationals on the device. One lock guards all kept extensions, so a second instance
  waits for the first. Linux on arm64 and a device that is not C (Vulkan or WebGPU, say)
  wait for the hardware: `streamlog device check`, `streamlog conform --device` and the
  device tests are the whole procedure, and the device table of `docs/device-abi.md`
  records the machine, the system and the date.
- **Proofs.** Lemma 7(a), the finiteness of `ext(p)`, stays outside Lean, as for v0.11, and
  that the checker's eligibility implies the eligibility of the clauses is a stated
  hypothesis, accepted by the owner for the time being.

## 0.4 — Systems that stay up

*Opens:* services, pipelines, workflows, simulations, the orchestration of tools and
assistants.

**For the specification: failure and capabilities, issued as v0.13 on 2026-12-17**, upon
the implementation's proposal. A v0.12 program keeps its meaning. Its syntax and checker
are in `0.3.7`, the reference machine in `0.3.8`, groups in the parallel runtime in
`0.3.10`, its ends and capabilities in messages in `0.3.11`; the proofs of the process
layer follow.

- **Closing channels** (§6, item 2). A channel has a send end and a receive end. It closes
  when no task can reach a send end any more: its receivers then see the end of the stream,
  or fail if a holder of a send end failed, instead of waiting. A sender to a channel that
  no one can receive from fails. This is the rule of the line: a stream of KL1 ended with
  `[]`, and its merger closed the output when all the inputs were closed. A channel used
  through its one name, as before v0.13, never closes while someone waits on it. Links and
  monitors between single tasks can follow as an extension.
- **Promises in messages** (§6, item 7): a queued message owns the capabilities it
  carries, and the queue of a channel that no one can receive from poisons them.
- **Groups of tasks that report one outcome.** In KL1 a failure did not travel along a
  stream. It was an exception of the *shoen*, the group of goals that was the unit of
  execution control, of exception handling and of resource control. A supervisor needs
  just that: a way to learn of a failure without failing itself. A group resolves a future
  with its outcome, `std::done` or `std::failed(e)`, when its last member has gone; its
  members are removed one by one after the first failure, which is caught and does not
  count as an error of the run.
- **Not in v0.13:** a budget for groups (counted in steps it would make internal steps
  observable), and deadlock-freedom as a check one asks for (§6, item 1a), which is to be
  designed on the channels of v0.13 in a version of its own.

**The host**, as the owner decided it on 2026-12-17 (*Decided*, item 36).

- A host library in Rust that uses the standard library only. Each service is a
  documented protocol on `Ext` channels, as the devices of PIMOS were streams: a request
  channel and a reply channel, the requests numbered by the program, and a library
  server task per service that routes each reply into the future of the task that asked.
  The language does not change.
- The services of 0.4: files, a clock and timers, random numbers, arguments and
  environment variables. TCP follows in 0.4.x: it brings connection lifetimes, partial
  reads and eager inputs all at once. Since `0.3.14` the library module `host` gives the
  clock, timers, random numbers, arguments and environment variables, and since `0.3.15`
  files; its replies are recorded as inputs and replayed since `0.3.24`.
- Access is denied by default and granted on the command line: `--allow-read`,
  `--allow-write`, `--allow-env` (environment variables can leak secrets), and for TCP
  `--allow-net`.
- Values as JSON at the boundary, beside the line protocol, with rationals tagged
  (`{"rat": "1/3"}`) so that a rational never looks like a string: `--io json`, since
  `0.3.13`, with the mapping of `--write`, whose JSON tags rationals the same way. Inputs offered whenever
  a task is receiving, and not only when the run is quiescent, as an option of the line
  protocol and not the default, so that runs stay reproducible unless asked:
  `--inputs eager`, since `0.3.13`.
- Later, once the Rust host library has settled: a C interface, the hardest thing here to
  change afterwards; and the bridge to the Model Context Protocol, which needs JSON and
  eager inputs in use first.

**Tools.**
- **Record and replay:** a run of the parallel runtime recorded as text, with its
  schedule and every input. Timer replies, clock readings and random numbers from the
  system count as inputs. The record is checked to be an execution of the reference
  machine, as the tests check every generated program today. `run --record` and
  `streamlog replay` since `0.3.19`; since `0.3.24` for every program, those with v0.13's
  ends and groups and so those that use `host` included: the replay searches for an order
  of the steps that drop names (C39).
- **An inspector** of tasks and mailboxes: the workspace server's tool `inspect` for live
  runs, since `0.3.20`; on the command line `run --inspect <ms>`, since `0.3.22`.
- **Counters**, and with them a view of the batches on the command line: which request
  went into which batch, on which device: `run --counters` and `run --batches`, since
  `0.3.17`; through the MCP server's live runs, in the reply of `stop`, since `0.3.20`.
- **`streamlog fmt` keeps comments**, so that a file converted between the syntaxes
  keeps its `% events:` lines: since `0.3.16`.

**Engines.** The memory of ended tasks, unreachable channels and resolved futures over long
runs, measured first. Measured on 2026-12-18 with the release binary of `0.3.28`: tail calls
and ended tasks stay flat, but every future and channel was kept, and a loop that makes one
of each per round reached the limit of 8 GiB in about 25 s. Since `0.3.36` the parallel
runtime collects them at safe points (*Decided*, item 39), with their numbers from a free
list, keeps the labels of a run only when asked, and makes a task wait at an output while
the command line has 65,536 unprinted: the same loops stay between 7 and 53 MB. The run of
several days that `0.4.0` waited for is done: 72 hours to 2026-12-21 on an M3 Ultra, 473
million rounds, the memory rising from 47 to 68 MiB in the first three hours and flat in the
69 after (CHANGELOG, `0.3.39`). Beside it, an application kept the GPU and the Neural Engine
at work (*Decided*, item 40). Still to come for `0.4.0`: a run that SIGTERM or Ctrl-C stops
says where it stood and still gives its counters and its record.

Dense relations as bit matrices, a first take (the owner's decision of 2026-12-17). When a
linear recursion runs over a binary relation whose constants are few enough for a matrix,
a round of `ext(p)` is a Boolean matrix product: a pair is new if some middle constant
links it, and a recursion through `p` twice takes two products a round, so that the
evaluation stays semi-naive. The joins of the row engine produce billions of intermediate
rows there: a round over a few thousand nodes at half density joins that many pairs. The
product is exact on any engine, even one that computes in 16-bit floats:
the inputs are 0 and 1, and a sum of terms that are not negative stays positive however it
is rounded. The scheduler places the round on the cores as bit sets, on a GPU, or on the
Apple Neural Engine where one is present (macOS 14.4 or later). The engine is reached
through Core ML, which says beforehand where it will run each step, and is used only where
that plan names it. A test slice on the M4 Max found every result exact on all three; how
they compare waits for a timed run, with `cores` and the row engine as baselines. As for
every device, each result equals what `cpu` returns. **Built so far** (`0.3.25`): the device
primitive `product` on every device (`cpu`, `host`, `cores`, and the kernel `sl_product` on
Metal, OpenCL and CUDA), and the dense plan of `ext(p)` for the three recursions, with the
rows, rounds and inferences of the joins; `streamlog plan` names it. Since `0.3.26`: the
Neural Engine through Core ML (the device `ane`), the placement of the products on `xpu`
(a GPU, then the Neural Engine where Core ML plans that size there, then `cores`), the case
at 16,384 constants (`device check --dense-max`) and a contract case with a dense closure
(C14). Timed on the M4 Max with `0.3.27` (`streamlog bench --dense`; CHANGELOG): the dense
plan's rounds are 22 to 31 times faster than the joins at 1,024 and 2,048 constants, the
joins cannot hold larger dense closures, and the fixed order of `xpu` holds from 4,096
constants on but not below 2,048, where `cores` beats the GPUs. Timed with CUDA on the Linux
machine with `0.3.28`: there the GPU pays from about 1,024 constants on, so where it starts
to pay depends on the machine; placement by measured cost stays after 1.0 (*Engines that
scale*). Since `0.3.37` a relation value's extension is computed on the device a run names
(`--device`), so its closure takes the dense plan as well, and the plan takes columns of
numbers as well as ranks: what a program asks of a changing set now runs on the GPU or the
Neural Engine, not only what it asks of the tables at load.

**Proofs.** The process layer, first for the calculus as it is, so that the proof shows
what failure and capabilities in transit change: Theorem 2 and Theorem 3 are proved since
`0.3.5` and `0.3.6`, Corollary 1.1 (ground outputs on normal return) since `0.3.12`, and
since `0.3.29` for every execution, by the lifting (L1)–(L3) that gives each one its
tracking. Next, all of them with failure and capabilities in transit, before `0.4.0`
(*Decided*, item 38), in five parts: the syntax and typing of v0.13 with every static
lemma (`0.3.30`); the dynamics of v0.13 with Lemma 11 (`0.3.31`); its configuration
typing with Theorem 1 (`0.3.32`), from which Lemma 11's hypotheses follow (`0.3.33`);
Theorem 2 (`0.3.34`); Theorem 3 (`0.3.35`). That completes §6, item 8: **done**.
Theorem 3 is what the *Outlook* rests on: a request whose answer is a future is never
lost. It promises an owner and not an answer, so a deadline still needs a timer.

**Programs that must run.** A key-value server on TCP under a supervisor, with workers
killed by fault injection; a publish and subscribe hub (`examples/hub.kl1`, since
`0.3.20`); a pipeline whose slow consumer
holds its producer back (`examples/pipeline.kl1`, since `0.3.20`); a workflow with a
timeout and a compensation (`examples/workflow.kl1`, since `0.3.20`, with cancellable
timers of the host; a deadline on a group is a question for v0.14). And the four of
*All three at once*: the authorization service, with relationships that change while
requests are answered (`examples/knowledge/authz-service.kl1`, since `0.3.20`); the agent of the *Outlook* with a stand-in for the model, which
proposes tool calls: rules and facts decide on them, tasks run the tools under a deadline
and a budget, a tool that fails is compensated, and the recorded trace replays
(`examples/knowledge/agent.kl1`, since `0.3.24`, without the deadline and the budget: the
first is the workflow's, with the host; the second is not in v0.13); a program
analysis that serves an editor over a socket; a discrete-event simulation of a logic
circuit whose gates consult tables and rules (`examples/circuit.kl1`, a full adder,
since `0.3.20`).

## 0.5 — Closing the language

No new form. What cannot be changed after Beta is decided and written down.

- **Every open issue of §6 is in the language, or is declared a later *conservative*
  extension**: one under which every program accepted before is still accepted and keeps
  its meaning.

  | Issue (§6) | Would it change programs accepted before? | Proposal |
  | --- | --- | --- |
  | 2. Channel failure semantics | No, as v0.13 has it: only channels whose ends are handed out close | In v0.13, implemented in 0.4; links and monitors later, as an extension |
  | 7. Capability transfer over channels | No: new forms; with item 2, Theorem 3(c) keeps its strength | In v0.13, implemented in 0.4 |
  | 5. Negation and aggregation | No: new forms | 0.3, for the applications |
  | 6. A fair, complete search strategy | Yes, if `all`, `once` or `if` changed: programs that diverge would answer | Depth-first is fixed as the meaning of the three forms for good; a complete strategy comes after 1.0 as a new form |
  | 1a. Deadlock-freedom by typing | Yes, if it became a condition of acceptance | A version after v0.13, as a check one asks for; a certified fragment after 1.0 |
  | 1b. Starvation-freedom | No: it removes executions and adds none | After 1.0 |
  | 3. Richer modes | No, if the extension is conservative | After 1.0 |
  | 4. Mutable fact store | No: bulk queries accept more predicates | 0.3, as relations passed as values and not as a store |
  | 9. Names across the environment boundary; 11. a streaming query form | No: new forms | After 1.0, with their words reserved in 0.5 |
  | 10. Cost model, GPU unification for constructed terms, distribution | Not questions of the meaning of a program | After 1.0 |

- **The concrete syntax and the host contract frozen.** The specification has no concrete
  syntax, so `docs/syntax.md` becomes normative: both grammars, the operators and their
  precedence, patterns and clause sets, type parameters, included files, the implicit
  variables of KL1 and their inferred types, the namespace of built-ins, the reserved
  words, those of later forms included; the line protocol, the exit statuses, the limits;
  and the interface of the standard library.
- **A compatibility corpus**, recorded at Beta: the conformance suite, the programs of the
  three releases above, the programs of the skills, and a fixed sample of accepted fuzz
  edits, each with its verdict and its traces.
- **A guide** that leads from the first program to the programs of each release.

## Beta 1.0.0-beta.1

Beta is declared when all of this holds:

1. **The specification is closed** (0.5), and no erratum is open: every disagreement
   between the implementation and the specification is resolved in the specification.
2. **The programs of 0.2, 0.3 and 0.4 run.** Beta promises that a program keeps its
   meaning. That is worth most when the programs people want to keep can be written.
3. **Sound, by proof.** Theorems 1 to 3 are proved for the closed language on the standing
   assumptions of §4 alone; Theorems 4 and 5 are proved, or listed as tested with the
   reason why not. The proofs are about the rules of the specification. That the checker
   and the machines implement those rules stays a matter of tests: the conformance suite,
   validation after every transition, runs compared with the reference machine, fuzzing.
4. **Meaning kept, by test.** Every later version must accept each program of the corpus
   and run it only to traces that its record admits. With it, a written policy: after Beta
   only conservative extensions; a fix that refuses a program accepted before is made only
   for soundness, and is announced as such.
5. **Platforms.** macOS on Apple silicon, Linux and Windows verified. Each GPU device is
   either conforming on named hardware or called unverified.

**1.0.0** follows when a beta has gone through its stated period without an erratum and
without a change of meaning. The interface for hosts in Rust is frozen then, and not
before.

## After 1.0

Conservative extensions, each for the applications it opens. Their order is decided by what
the users of 1.0 build.

| Theme | Opens | Needs |
| --- | --- | --- |
| **Knowledge that is large and changes fast** | Authorization and analysis over millions of facts that change every second | No change to the language: `ext(p)` kept up to date from one set to its successor instead of computed again; evaluation driven by the requests of a batch instead of the whole relation; relations kept on disk |
| **Engines that scale** | Bulk queries over public graphs of hundreds of millions of rows; every core of a large machine; the gigalips, measured | No change to the language. Moved here from 0.2 and 0.3 by the owner's decision at the 0.3.0 round. Merging the new rows into the sorted relation instead of sorting it again every round; relations beyond 2²⁶ rows, and the codes of millions of constants built faster at load; `xpu` with a cost model per member fitted at two sizes (today it times its members on one small batch, where a GPU's fixed costs decide, and so loses to CUDA alone on the Linux machine), and buffers shared without copies where CPU and GPU share memory; `cores` that is faster on 128 threads than on 16 (the allocator is the first suspect: every step takes its results fresh from it), and batches that are faster on `cores` than on `cpu` under Linux and Windows; the hand-over of parts beyond 32 workers; a search that does not keep every frame until it ends; two GPUs on one closure; dense relations as bit matrices (0.4) beyond the largest matrix an engine takes, and their rounds placed by measured cost; a tune-in at startup (*Decided*, item 37) that sets the scheduler's basic routing parameters from what each machine has and measures. The tree of tasks of `examples/` is one of the benchmarks they are measured by, by the owner's decision of 2026-12-17: on the Linux machine it ran fastest on eight workers and took 355 s of CPU time on 128 for 3.2 s (`0.1.30`, README, *Speed*), and it has not been profiled. Fair work stealing, moved here from 0.4 by the owner's decision of 2026-12-17, to be tried when it can be tested: only if a profile shows the shared run queue as a limit again, and only in a form that keeps the scheduler fair. Then the measurements: where a GPU pays, from timed runs on public graphs and fact sets published beside the numbers of the engines people know, and *the gigalips* (below). Every primitive still returns what `cpu` returns |
| **Links and monitors** | Supervision of single tasks, where a group is too coarse | An extension of closing channels (§6, item 2) |
| **Answers as a stream, and a complete search** | Provers and planners; enumerations that are slow or without end; predicates run in several directions; the idioms of KL1 that need a variable to travel | A streaming query form (§6, item 11); a complete strategy as a new form, iterative deepening or tabling for every pure predicate (§6, item 6), which makes Theorem 5(c) unconditional; richer modes with partial structures (§6, item 3) |
| **Many machines** | Clusters; several GPUs; a service that survives a machine; replicas of a knowledge base that agree without coordination | Names across the environment boundary (§6, item 9) and the distributed extension (§6, item 10). Placement as an annotation that, like `@gpu`, changes no result: what the processor pragma was in KL1. A check that a bulk predicate is monotone in the sets it is given: under such rules, replicas of knowledge that only grows hold the same answers once they hold the same facts, in whatever order the facts arrived, and no answer is ever taken back (the CALM theorem) |
| **Constraints** | Scheduling, timetabling, configuration | Finite domains inside encapsulated search, in the line of GDCC, the project's constraint language |
| **Guarantees** | Coordination that must not deadlock; bounded resources; a checker that need not be taken on trust | Deadlock-freedom for a typed fragment (§6, item 1a); starvation-freedom (item 1b); the cost model (item 10); the checker tested against an executable form of the Lean definitions |
| **A wider bulk engine** | Shortest paths; dataflow analyses; who controls a company through the shares of others; the alignment of sequences, which the project did for proteins; answers with their reasons, their counts and their costs; rewriting modulo equations | Aggregates inside recursion, over a lattice. Facts with a tag that the rules combine (provenance semirings): the facts an answer rests on, the number of its derivations, its least cost, with weights as exact rationals. GPU unification for constructed terms (§6, item 10) |
| **A compiler** | Speed; a language that builds itself | An abstract machine and native code, as KLIC compiled KL1 to C; the checker written in StreamLog, as PIMOS was written in KL1 |
| **Predicates as values** | Libraries with map and fold | Pure predicates as arguments, typed and moded |

**The gigalips.** The plan of 1981 asked for 100 M to 1 G logical inferences per second,
and its evaluators credit a parallel inference machine with about 100 M. Here sixteen cores
measure 94 M top-down and 23 M bottom-up, and a machine of 128 threads 347 M top-down, each
task alone on a worker (README, *Speed*). Whether one machine reaches 1 G bottom-up is a
named measurement: `ext(p)` of recursive predicates over public graphs, on the largest
NVIDIA GPU at hand and on the cores beside it, with an inference counted as the README
counts it, a head row that a rule derives before the rows already known are removed. The
number is published whatever it is, and with what it is not: a row derived bottom-up is not
a call in a top-down search, which is what the 1980s counted. It waits for *Engines that
scale*, since it says little before them.

## What is not planned

- **Running existing KL1, Guarded Horn Clauses or Prolog source code.** StreamLog continues
  the ideas of these languages, not their programs: source code written in them does not
  run on StreamLog and has to be rewritten. The KL1-flavoured syntax (`.kl1`) borrows only
  the look of KL1, and what it reads are StreamLog programs. StreamLog has no committed
  choice that suspends on unbound variables, no cut, no assert and no untyped term. The
  guides show how each idiom is written here.
- **Floating point in the language.** Every device must agree bit for bit, and the
  canonical order must be total; NaN and −0 break both. A host computes with floating point
  behind an `Ext` channel.
- **Numeric arrays on the GPU.** The devices are relational engines.
- **A fact store shared by all tasks**, as §6, item 4, first put it. It would be the first
  state that tasks share and change. Knowledge that changes is a set value that tasks hold
  and pass on (0.3).
- **What §0 excludes**: effects inside a search, variables shared between tasks, an
  implementation that chooses between depth-first and bottom-up evaluation.
- **Dependencies of the tools outside the workspace.** TLS, HTTP and databases belong to a
  host that brings its own libraries.

## Decided

On 2026-12-09, by the owner of the repository and author of the specification:

1. The foundation that §6 puts first exists, so the language may grow from 0.2 on (*How a
   feature lands*).
2. Integers have any size. An implementation may represent them as its platform suits, and
   documents what that costs.
3. Type parameters belong to the specification, defined by their instances (0.2). Its
   author tended to this and the implementation recommends it; the text of the next version
   confirms it.
4. Failure semantics starts with closing channels. Links and monitors may follow as an
   extension.
5. Knowledge comes before systems: 0.3, then 0.4.
6. Beta waits for the programs of all three releases, and takes the time that its claim
   takes.
7. Knowledge that changes is passed to bulk queries as set values, with 0.3, and there is
   no store shared by all tasks. The author left this one to the implementation to decide.

On 2026-12-10, the questions of the proposal for built-in predicates, answered as
recommended and taken into specification v0.9:

8. Built-ins are spelled `ns::name` (`int::add`), and the class of such names is reserved;
   `member` keeps its name.
9. Integer division is floored: the remainder has the sign of the divisor.
10. A built-in without a completion fails its branch of the search, as a table without a
    matching row does. There is no new error.
11. Sets may be written in programs, as values only.
12. Order tests are allowed in GPU-eligible predicates now; arithmetic there waits for 0.3.
13. What large integers cost is not the specification's business: the implementation
    measures it and says so.

The author changed the proposal in four places: a built-in means the same at every type
instance (condition B4); there is no built-in sum of a set, which waits for lists; sets
written in a program are normalized; and strings are not Unicode-normalized, while
`string::to_int` accepts leading zeros and `-0`.

On 2026-12-10, the remaining language items of 0.2, answered by specification v0.10, where
its author went beyond or against the proposal:

14. The restricted kind of type parameter is called *name-free* and written `⋄α`; the mark
    is part of the spelling.
15. No polymorphic recursion is stated over the strongly connected components of the
    dependency graph, and a use may permute the user's parameters.
16. Tables, `Ext`, the initial process and GPU-eligible predicates take no parameters.
17. The integers are among the rationals as values: `2` and `4/2` are one value, of either
    type, and the types stay apart in the rules.
18. Integer literals are read at `int` wherever they can be. It is the one convention
    besides "nothing is defaulted"; an open element type is an error, repaired by an
    ascription.
19. The names of the prelude are reserved; fixtures use the prelude's `pair`, and the
    control predicate `none` of §5.3 is now `absent`.
20. Predicates that a notation generates get no reserved namespace: they are ordinary
    `pred`s with names the program does not use.
21. The theorems carry over to programs with parameters through Lemma 10 and a reading rule
    for §4, not through a literal expansion into instances.
22. Operator notation, 2026-12-10. Comparisons are `<  =<  >  >=  ==  \==`, with `≤ ≥ ≠`
    in the formal syntax, told apart from the ASCII send `c<t>` by position alone. `div`
    and `mod` are infix words that are not reserved, and `/` is for `rat` only. A sign
    before a numeral is part of the literal, so `- 3` stays `-3`. The condition of an
    `if`, the query of a `once` and the query of an all form may be sequences of atoms.
    Input lines accept list notation, and traces keep `cons(…)`. `streamlog fmt --expand`
    prints the expansion. Not now: operators on strings and sets, powers, and operators
    that a program declares. Implemented in `0.1.10`.

On 2026-12-11, the proposal for patterns, clause sets and included files, answered by the
user and, where it reached the language, by specification v0.11:

23. **Qualified names now.** v0.11 lets a program declare `ns::name` in every namespace but
    the twelve reserved ones (`int`, `rat`, `string`, `ord`, `set`, `list`, `option`,
    `pair`, `ch`, `fut`, `prom`, `std`). A namespace is spelling only: it opens no scope and
    is not related to a file. Implemented in `0.1.12`.
24. **Patterns in pure heads** (Q1). Allowed at every position. The equations stand at the
    front of the body, those of `+` positions first; an output pattern whose variables all
    occur in input patterns is then ground at its first equation and is not repeated. Only
    an output pattern with variables not ground at that point is written once more at the
    end of the body, for the mode analysis, which tracks no aliasing. The repetition is
    invisible in the answers, not in the cost: a naive machine compares the whole output
    again at every level. Implemented in `0.1.13`.
25. **The guard bar** (Q2). `|` in both syntaxes. At the start of a procedure body
    `x < y | …` and the send `x<y> . …` begin the same way, so the parser first scans the
    clause for a `|` at bracket depth zero: deterministic, not a bounded look-ahead, and
    with a test case of its own (O31-bar). Implemented in `0.1.13`; a body with a `|` of its
    own is read as a body, so that the checker refuses it under §1.6 as before.
26. **No clause applies** (Q3). Not a run-time failure, which v0.11 shows impossible
    (N42): a failing branch would have to use every promise parameter and ground every
    output, which cannot be done at a parameter of type `α`. The chain of `if`s has no
    final branch, the last clause becomes plain actions or a `once`, and a clause set is
    rejected unless it is exhaustive by its patterns and every clause can apply.
    Reachability compares values, not spellings: at `rat`, `2/2` after `1` never applies.
    Implemented in `0.1.13` (O33, O34).
27. **Procedures** take patterns at `+` value parameters only (Q4). Implemented in
    `0.1.13` (O35).
28. **Included files** (Q5). Every symbol is declared once, in one file; the clauses of a
    predicate or procedure and the rows of a table stand with its declaration; the initial
    process stands in the root file. `fmt --expand` prints the files in a fixed order, so
    that its output is reproducible, and `docs/syntax.md` says what happens to a name that
    one syntax cannot spell in the other. Implemented in `0.1.14` (O38, O39).
29. **The names of the library** (Q6). One namespace and plain names in 0.2. A loader may
    rename a module's private predicates apart, since their names occur in no trace
    (Appendix C), so only the documented names can clash; constructors cannot be renamed.
    The names are to be even across the modules, where the proposal gave `maps` a prefix
    and `lists` and `numbers` common names such as `sum`, `min` and `max`. Settled by the
    user on 2026-12-11, after v0.11 opened qualified names: the modules use them, and a
    module is not named close to a built-in namespace, so `listkit`, not `lists` beside
    `list::`. The modules are `listkit`, `mapkit` and `numkit`, and every name a module
    declares is in its namespace, helpers included, so nothing is renamed and nothing is
    hidden: `listkit::append`, `mapkit::get`, `numkit::gcd`. A name for integers is plain,
    its version for rationals begins with `rat_`. Implemented in `0.1.14` (O40).
30. **The modules** (Q7): `lists`, `maps` and `numbers`, with these pinned down first:
    `zip` on lists of unequal length; `map_get` when a set holds two pairs for one key;
    `pow(0, 0)`, `gcd(0, 0)` and the argument order of `divides`; `abs` beside `rat_abs`
    and `sum` at `int` only, which are inconsistent. The documentation says which
    predicates enumerate. Implemented in `0.1.14` as `listkit`, `mapkit` and `numkit`
    (item 29): `zip` fails on unequal lengths; `get` gives every value of a key, the least
    first; `pow(0, 0)` is 1, a negative exponent fails; `gcd(0, 0)` is 0; `divides(d, n)`
    says that `d` divides `n`; `sum` and `rat_sum`, `abs` and `rat_abs` (docs/syntax.md,
    *The standard library*).
31. **`_` is anonymous** everywhere, in both syntaxes (Q8), and a named variable that occurs
    only once gets a warning: in the formal syntax a misspelt constant in a pure head would
    otherwise match everything silently, and exhaustiveness catches that only for
    procedures. Implemented in `0.1.13`; `streamlog check` prints the warnings.
32. **`streamlog mcp`**, decided by the user on 2026-12-11 from a proposal outside the
    repository, with its nine questions answered (a) and three rounds of corrections. The
    server works on the files of one directory, which stay the source; every evaluation is
    bounded by a budget of steps, so its result is reproducible, with a backstop of time
    marked as not reproducible; a run has five states (halted, waiting, stopped from outside,
    resource stop, and paused, which never carries an exit status). `define` and `remove`
    write a file only when the whole program from a given root checks with the change, and
    these writes bypass the client's own permissions and change tracking. The tools that
    change nothing are marked read-only; reads and writes stay inside the root after symbolic
    links are resolved; the transcript is a file, capped, one write per entry, and no network
    connection is opened. The protocol is MCP 2026-07-28 together with the handshake of
    earlier versions. The exploration of every interleaving reports as never ending only fair
    runs (§3.7), compares states up to renaming, and says when it is incomplete: a correction
    of `streamlog ref explore` itself, made in `0.1.16`. The server comes in two steps: its
    nine tools (`check`, `definitions`, `define`, `remove`, `query`, `run`, `explore`, `test`,
    `next`), then live runs and the reference machine one transition at a time.

33. **Files of data** (0.3 tools), decided by the owner on 2026-12-15 from a proposal
    outside the repository: a table reads rows from a file named in its declaration,
    `from "edges.tsv"`, relative to the declaring file, read when the program is loaded by
    every command; its rows and the written ones are one set. `streamlog run --write
    channel=file` writes the sets sent on a channel to a file (the last set replaces it,
    `--append` keeps every set, `-` writes to standard output); without it every channel
    keeps its `c!v` lines. `streamlog explain` shows one derivation of a row, the same on
    every run: of least stage, then the first clause, then the least rows. `streamlog plan`
    and `run --bulk-report` show the plan and the rows per round, for GPU-eligible
    predicates. The formats are tab-separated, JSON and JSON Lines, chosen by the file's
    extension or `format "…"`; XML can come later, and so can CSV. A file read is decoded
    by its byte order mark, else by the declaration's `encoding "…"`, else as UTF-8, and
    never by guessing; bytes that are no character are an error. Files are written in UTF-8
    unless an encoding is chosen; UTF-16 and UTF-32 are the others. There are no legacy
    encodings. A program source that starts with a byte order mark is read in its
    encoding; the standard streams stay UTF-8. A decimal in a file (`12.50`, `1.5e3`) is
    read exactly as the rational it denotes; a rational is written as its decimal when
    that is finite, else as `n/d`, and `--decimals channel=n` writes a fixed number of
    places, rounded half to even, only when asked. Tables from files are implemented in
    `0.2.9`, sources in UTF-16 and UTF-32 in `0.2.10`, decimals read in `0.2.11`, sets
    written to files in `0.2.12`, `streamlog explain` in `0.2.13`, `streamlog plan` and
    `--bulk-report` in `0.2.14`.
34. **Values on the device** (W5, slice 4), decided by the owner on 2026-12-16 from a
    design note outside the repository. A device code stays the rank of a constant in a
    dictionary fixed before the evaluation. Relation arguments get a dictionary per
    instance, with no change to the device contract (`0.2.32`). The values that counts,
    sums and arithmetic make get typed columns: a column of type `int` holds the number
    itself, in an order-preserving 32-bit form, and a value outside 32 bits sends the
    evaluation to the CPU with a diagnostic. Typed columns come first and alone, with no
    new primitive, so that their risk is isolated; then a primitive `reduce` (count, sum,
    least, greatest per group; `min` and `max` over codes are fine, since codes are ranks)
    and a primitive `arith` (a row whose result overflows or divides by zero is dropped,
    as a built-in without a completion has none). Of the alternatives, a value column
    beside each code column is the only one that would also cover `rat`: it stays open in
    case rationals matter for analytics, and is not where the work starts.
35. **Dense relations as bit matrices, with the Apple Neural Engine where present**,
    decided by the owner on 2026-12-17 after a test slice: a first take in 0.4 (*0.4*,
    *Engines*), and the work of making it fast after 1.0 (*Engines that scale*). The
    scheduler uses the Neural Engine for what it does exactly, the Boolean matrix
    product, and only where it is present and Core ML's plan puts the product on it;
    counts and sums, which its 16-bit numbers cannot hold, stay with the other engines.
    The slice reached the engine through Core ML alone, with the model written by the
    program itself, so no dependency is added. The design note was answered the same day:
    a primitive `product` on every device, with `cpu` as its oracle; the linear recursion
    and the non-linear one, the latter with two products a round so that it stays
    semi-naive; at most 16 384 constants, the plan fixed per component when it is chosen;
    Core ML only (macOS 14.4 or later); a timed run with `cores` and the row engine as
    baselines before anything is said about speed.

36. **The host and the tools of 0.4**, decided by the owner on 2026-12-17 from a
    proposal outside the repository. Services are request/reply pairs of `Ext` channels
    with numbered requests; names cannot cross the boundary, so the promises in messages
    of v0.13 cannot replace the numbers. Files, clock and timers, random numbers,
    arguments and environment variables come in 0.4, TCP in 0.4.x. Access is denied by
    default, `--allow-env` included. JSON tags rationals. Eager inputs are an option and
    not the default. The C interface waits until the Rust host library has settled, and
    the bridge to the Model Context Protocol comes later. Records are text and count
    timer replies, clock readings and random numbers from the system as inputs. `fmt`
    keeps comments and the batches are shown on the command line in 0.4. Every
    derivation from `explain` stays unplaced.
37. **A tune-in at startup for the scheduler's routing**, decided by the owner on
    2026-12-18 after the timed runs of the dense plan (`0.3.27`, `0.3.28`): where a GPU
    starts to pay depends on the machine (from about 4,096 constants on the M4 Max, from
    about 1,024 on the Linux machine with an RTX 4090), so no fixed size limit is set. Until
    1.0 `xpu` keeps its fixed order for dense rounds, the GPU first. After 1.0 (*Engines
    that scale*), the number of CPUs, GPUs and NPUs (the Neural Engine) varies from machine
    to machine, so the runtime tunes in at startup: it measures the engines it finds and
    decides the basic routing parameters of the scheduler from that, such as the size from
    which dense rounds go to a GPU and which members of `xpu` take which batches.
38. **All proofs before 0.4.0**, decided by the owner on 2026-12-18: the release `0.4.0`
    waits until the process layer is proved for v0.13 as well. First Corollary 1.1 for
    every execution (the lifting, `0.3.29`); then Lemma 11 and Theorems 1 to 3 with ends,
    capabilities in messages and groups, and Theorem 3(c) with clause (iii) of fairness,
    each part pushed on its own; then the release round.
39. **Memory over long runs** (W5), decided by the owner on 2026-12-18 from the design
    note `plans/0.4-w5-memory.md`, after measurements of the release binary of `0.3.28`
    showed a loop of futures and channels reaching the limit of 8 GiB in about 25 s. The
    parallel runtime collects at safe points: when its table of futures and channels has
    doubled since the last collection, the workers end their turns, and one of them frees
    what no task, mailbox or future can reach. The numbers of freed resources are given to
    new ones from a free list, so they never pass the largest live count. And `0.4.0`
    waits for a run of several days in which the memory stays flat. The run ended on
    2026-12-21, and the owner accepted it on 2026-12-22: it had missed the criterion of 10 %
    in its first three hours and was flat for the 69 after, and what the program held never
    grew. A later run is to be judged by the heap and the runtime's own counts, since the
    resident size also measures the allocator and the machine's other work.
40. **Applications on the GPU and the Neural Engine in the run of several days**, decided by
    the owner on 2026-12-18, who saw the memory run leave both idle: beside it, an
    application that keeps them at work as an application would, not the device checks in
    a loop. For it, `0.3.37` computes a relation instance under `@gpu all` on the device a
    run names, with the dense plan where its shape fits: the follow-up that the design note
    of 2026-12-16 left open (*Decided*, item 34). Without `--device` the CPU computes it, as
    before. The application is a network exposure service whose policy changes all the
    time (`examples/knowledge/exposure.kl1`), one copy on the GPU and one on the Neural
    Engine. They ended with the memory run, after 69 and 33 hours, without a trend in memory
    that can be told from zero.

## Standing work

At every change: README, CHANGELOG and the documents in `docs/` move with the code. The
Claude Code skills for application developers (`.claude/skills/`) follow the language, the
command line, the devices and the host interface, and their test keeps every program in
them honest. From 0.2 on, each release adds an evaluation of the skills: an assistant that
has only the skills must write the programs of that release (`docs/evaluations/`; 0.2's is
the first). Speeds are published only from
timed runs, with the machine and the date.

## Sources

For what this page says about the Fifth Generation project and about the work of others.
The evaluations, the catalogue entries, the manual of KLIC and the design paper of KL1 were
read in their text, the others in their abstracts or in excerpts. A claim that has no
source here is the page's own.

**The project.**

- The plan: T. Moto-oka,
  [Overview to the Fifth Generation Computer System Project](https://dl.acm.org/doi/pdf/10.1145/1067651.801682)
  (1983).
- Its evaluation in 1992, in the ICOT archive of AIST:
  [D. H. D. Warren](https://www.airc.aist.go.jp/aitec-icot/ICOT/Museum/FinalEval/finaleval147.html),
  [S.-Å. Tärnlund](https://www.airc.aist.go.jp/aitec-icot/ICOT/Museum/FinalEval/finaleval128.html).
- KL1 and the *shoen*: K. Ueda and T. Chikayama,
  [Design of the Kernel Language for the Parallel Inference Machine](https://www.uedalab.jp/AITEC_ICOT_ARCHIVES/ICOT/Museum/TRTM/TR/tr0589.html)
  (ICOT TR-589, 1990). KLIC: its
  [manual](https://raw.githubusercontent.com/GunterMueller/KLIC/master/klic/documents/klic.tex)
  and the
  [KL1 tutorial](https://www.airc.aist.go.jp/aitec-icot/ICOT/ifs/symbolic-proc/unix/klic/tutorial/KL1TUT.info).
- Its software, from the catalogue of ICOT Free Software: the alignment of sequences
  ([by dynamic programming](https://www.airc.aist.go.jp/aitec-icot/ICOT/Museum/IFS/abst/055.html),
  [by a genetic algorithm](https://www.airc.aist.go.jp/aitec-icot/ICOT/Museum/IFS/abst/094.html)),
  [motifs](https://www.airc.aist.go.jp/aitec-icot/ICOT/Museum/IFS/abst/068.html),
  [Desq](https://www.airc.aist.go.jp/aitec-icot/ICOT/Museum/IFS/abst/064.html),
  [layout](https://www.airc.aist.go.jp/aitec-icot/ICOT/Museum/IFS/abst/065.html) and
  [synthesis](https://www.airc.aist.go.jp/aitec-icot/ICOT/Museum/IFS/abst/070.html) of
  circuits,
  [task allocation](https://www.airc.aist.go.jp/aitec-icot/ICOT/Museum/IFS/abst/060.html),
  [GDCC](https://www.airc.aist.go.jp/aitec-icot/ICOT/Museum/IFS/abst/088.html),
  [MGTP](https://www.airc.aist.go.jp/aitec-icot/ICOT/Museum/IFS/abst/090.html),
  [HELIC-II](https://www.airc.aist.go.jp/aitec-icot/ICOT/Museum/IFS/abst/100.html).
- MGTP and the quasigroups: M. Fujita, J. Slaney and F. Bennett,
  [Automatic Generation of Some Results in Finite Algebra](https://ijcai.org/proceedings/1993/8)
  (IJCAI 1993). Gröbner bases:
  [Buchberger's visit](https://www.airc.aist.go.jp/aitec-icot/ICOT/Museum/FUNDING/97/plan04.html),
  [CAL and GDCC](https://math.unm.edu/~aca/ACA/1996/v3/Aiba.html).
- What followed:
  [Toward Flexible Intelligence: MITI's New Program of Real World Computing](https://ijcai.org/proceedings/1993/110)
  (IJCAI 1993). [BioSPI](https://www.wisdom.weizmann.ac.il/~biospi/psi.htm), on Flat
  Concurrent Prolog.

**The work of others today.**

- Models and what checks them: S. Kambhampati and others,
  [LLMs Can't Plan, But Can Help Planning in LLM-Modulo Frameworks](https://arxiv.org/abs/2402.01817)
  (2024). Replicas: J. Hellerstein and P. Alvaro,
  [Keeping CALM: When Distributed Consistency Is Easy](https://arxiv.org/abs/1901.01930)
  (2019). Facts with tags: Z. Li, J. Huang and M. Naik,
  [Scallop: A Language for Neurosymbolic Programming](https://arxiv.org/abs/2304.04812)
  (2023).
- Economics: D. Merigoux, N. Chataing and J. Protzenko,
  [Catala: A Programming Language for the Law](https://arxiv.org/abs/2103.03198) (2021);
  L. Bellomarini, E. Sallinger and G. Gottlob,
  [The Vadalog System: Datalog-based Reasoning for Knowledge Graphs](https://arxiv.org/abs/1807.08709)
  (2018), and company control at the Bank of Italy
  ([ICDE 2023](https://re.public.polimi.it/bitstream/11311/1258550/2/ICDE2023-BellomariniCeriMagnanimiMartinenghi.pdf));
  D. G. McVitie and L. B. Wilson, The stable marriage problem, Communications of the ACM
  14 (1971), for proposals made one at a time in any order, as
  [later work](https://media.economics.uconn.edu/working/2007-15.pdf) reports it.
- Biology: the [profiles of OWL 2](https://www.w3.org/2007/OWL/wiki/Profiles) (W3C);
  J. Balhoff and C. Mungall,
  [Whelk: An OWL EL+RL Reasoner Enabling New Use Cases](https://drops.dagstuhl.de/entities/document/10.4230/TGDK.2.2.7)
  (2024), for the ontologies written in them; S. Prigent and others,
  [Meneco, a Topology-Based Gap-Filling Tool Applicable to Degraded Genome-Wide Metabolic Networks](https://pmc.ncbi.nlm.nih.gov/articles/PMC5302834)
  (2017).
- Chemistry: [Dendral](https://en.wikipedia.org/wiki/Dendral) (Wikipedia); M. Segler,
  M. Preuss and M. Waller,
  [Planning chemical syntheses with deep neural networks and symbolic AI](https://www.nature.com/articles/nature25978)
  (2018); D. Boiko, R. MacKnight, B. Kline and G. Gomes,
  [Autonomous chemical research with large language models](https://pmc.ncbi.nlm.nih.gov/articles/PMC10733136)
  (2023).
- Physics: Y.-L. Hwong, V. Kusters and T. Willemse,
  [Analysing the Control Software of the Compact Muon Solenoid Experiment at the Large Hadron Collider](https://arxiv.org/abs/1101.5324)
  (2011); the generation of Feynman graphs by P. Nogueira (1993), as described in
  [Automatic Computation of Feynman Diagrams](https://arxiv.org/abs/hep-ph/9812357).
- Mathematics: AlphaGeometry,
  [Solving olympiad geometry without human demonstrations](https://pmc.ncbi.nlm.nih.gov/articles/PMC10794143)
  (2024); C. Jäkel,
  [A computation of the ninth Dedekind Number](https://arxiv.org/abs/2304.00895) (2023),
  and the
  [second computation](https://arxiv.org/abs/2405.20904), which names the year of the
  eighth.
