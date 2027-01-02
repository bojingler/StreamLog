# Roadmap

This page says where StreamLog is going: from the first beta to `1.0.0`, and what comes after
it. It also says what the alpha releases opened and what they leave. What exists today is in the
status table of [`docs/README.md`](docs/README.md); what has been done, with its results and
measurements, is in [`CHANGELOG.md`](CHANGELOG.md). An item leaves this page when it is
done.

The versions, the order of the releases and the decisions listed under *Decided* are
agreed. The language is defined by the specification, which its author closed at v0.13.12 on
2026-12-24 and reopened on 2027-01-01 for corrections; v0.13.16 is in force. The implementation does not edit it: what comes after 1.0 names what a later version of
the specification would have to take up, and its text is for its author to write. Where the implementation disagrees with a verdict of the specification,
the finding goes to `spec/ERRATA.md`.

## Where StreamLog comes from

StreamLog continues the KL1 line of the Fifth Generation project (README, *Why*). That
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
   so a knowledge base could not simply be asked: a search had to be turned into processes, by hand or by
   a program transformation (K. Ueda, [*Making Exhaustive Search Programs Deterministic*](https://doi.org/10.1007/bf03037456), 1987). StreamLog keeps both and keeps them apart: `pred` searches, `proc` acts, and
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
  92 M LIPS on one core of an M4 Max; the derivative of a polynomial is four clauses. Exact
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
  both tasks and the channel each waits on. Every interleaving of a small program from the
  command line (`ref explore`). Since 0.4 a failure reaches the receivers of a dead task and
  the group it belongs to, a promise travels in a message, programs have time, files, random
  numbers and JSON at the boundary, a run is recorded, replayed, inspected and stopped with
  its reports, and its memory stays bounded; since `0.4.4` programs serve and call over TCP.
- **Missing.** A group of tasks with a budget or a deadline of its own; today a deadline is a timer.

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
  and OpenCL on an NVIDIA GPU under Linux); a closure of 99 M rows in 0.11 s on the
  sixteen cores of an M4 Max and in 0.08 s on the 64 of a Threadripper.
  Negation, aggregates, computed values and relations passed as arguments in rules
  (specification v0.12) under `tabled all`, on both machines, and negation under `@gpu
  all` on every device (an anti-join), aggregates and integer arithmetic computed on the
  devices themselves (since 0.2.36), relations as arguments under `@gpu all` (each
  instance computed at its first request, on the device the run names since 0.3.37, and kept
  while a task holds its sets); facts that change while the program runs, as set values a task holds (since
  0.2.37); tables read from files and results written to them; an explanation of each
  answer.
- **Missing.** Rationals computed on the devices (they run on the CPU); the cores of a large
  machine put to full use: on 128 threads `cores` is no faster than on 16 (*Beta*, *Engines that scale*).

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
  (the workflow shows it with the host's timers), a budget for a group (not in the language), and
  an encrypted connection (TCP is there since `0.4.4`). With a host
  that reaches a real model it is the same program, and through a bridge to the Model
  Context Protocol the tools that assistants already have become its channels.
- **What it asks of speed.** Every call of every agent asks what it reaches, over all the
  systems: a recursive query over millions of facts for each step. How far one machine
  carries this is what *the gigalips* measures (*Beta*, *Engines that scale*).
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

Mathematicians were nearest: the first release after `0.1.0` served them, and the heritage is
theirs. Biologists and economists followed with 0.3, physicists and chemists with 0.4,
through the control room and the laboratory.

### What is missing, by what it blocks

| Missing | Blocks | Comes with |
| --- | --- | --- |
| Answers as a stream, a complete search, several machines, constraints | *After 1.0* says what | After 1.0 |

## Versions

- **Beta, `1.0.0-beta.N`**, since 2026-12-24. The language is settled and sound: a program that is
  accepted keeps its meaning from then on. Its meaning is the set of its visible traces,
  outcomes included (§3.7, §4): a later version may produce fewer of them, with a stricter
  scheduler say, but never another one. `docs/reference/compatibility.md` (*What is normative, and what is promised*) says what else stays. `N` counts the pushes to the main branch; those that are
  released say so.
- **`1.0.0`**: six months after StreamLog was first used by somebody outside the project, if the last six
  months brought no erratum and no change of meaning (*Decided*, items 44 and 50). So it has no date yet. The last erratum is E10, of 2027-01-01.
- **Alpha, `0.x.y`**, until then. An alpha release was `0.x.0`, and between two releases `y` counted
  the pushes. It promised that what the tools accept is sound as far as we know and that a build
  can be named, and not that the language stays as it is.

The alpha releases were `0.1.0`, `0.2.0`, `0.3.0` and `0.4.0`, and within the last series `0.4.7`, 0.4
with TCP, `0.4.10`, the same with a crash repaired, and `0.4.22`, a correction release. A `0.5.0` was
planned for closing the language; its work went into the pushes `0.4.11` to `0.4.23`.

The specification has versions of its own and stands at v0.13.16 (2027-01-02: what readers of the text had found open is decided, after errata E11 and E12 in v0.13.14 and E10 in v0.13.13, both of 2027-01-01, all corrected in v0.13.12 of 2026-12-24, which was v0.13 of 2026-12-17
with errata E5 to E9 corrected, depth-first search fixed as the meaning of the forms that search, a
rule for what a later version may take from a program, one for library modules and their open types,
and one written form for every value). v0.13 brought channels that close, promises carried by
messages, and groups of tasks that report one outcome; v0.12 and v0.12.1 negated calls and aggregates
in pure clauses, stratification, and a wider fragment for `tabled all` and `@gpu all`; v0.10 and
v0.11 type parameters, rationals and qualified names; v0.9 the built-in predicates.

## How a feature lands

The specification puts two things before any further language feature: an executable
semantics, and checked proofs of the static substitution layer (§6, *Priority*). Both
exist: the reference machine checks configuration typing after every transition, and the
static layer is proved in Lean ([`docs/README.md`](docs/README.md)). So by the specification's own rule the
language may grow. Since Beta it grows by **conservative extensions** only: every program accepted
before is still accepted and keeps its meaning, and a new form begins where the text is no program
today (§1.1, *What a later version may take*). The rules that made the foundation trustworthy stay:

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
   (operators, list notation, patterns, clause sets) is defined in `docs/language/syntax.md`, as the
   KL1-flavoured syntax is today, and needs no rule.
5. **Programs that must run.** Each release names its programs. They are kept in a
   directory `examples/` with their traces and run in the tests on both machines, and on
   every device where they have bulk queries.
6. **Documents and skills in the same change** (*Standing work*).

Only what changes the language waits for a new version of the specification. Tools, engines and
proofs of a layer as it is do not.

## 0.2 — First programs, released as `0.2.0`

*Opened:* the first hour of all three roles, and the classics of the line.

Released on 2026-12-13 (CHANGELOG, `0.2.0`). Built-in predicates with exact integers, set
values and order tests (specification v0.9); type parameters with a prelude, and rationals
(v0.10, v0.10.1); qualified names (v0.11). Operator and list notation, patterns and clause
sets, included files and a standard library (`docs/language/syntax.md`). `streamlog test`, `query`,
`ref explore` and the workspace server `streamlog mcp`; guides for people who come from KL1,
Prolog, actors and Datalog, grammars for editors, binaries per release and the checker and
reference machine in the browser. The fourteen classics in `examples/`, held to their traces
on both machines, four of them timed on the Linux machine. The proofs of the search layer and of the
type parameters: every fact, lemma and theorem of §4 in the scope of the proof track. The
first evaluation of the skills is in `docs/verification/evaluations/0.2.md`.

What 0.2 leaves:

- **In the specification** (§6): what type parameters
  leave out (item 13: nested data types and polymorphic recursion, parameters on tables and
  GPU-eligible predicates, further prelude types in reserved namespaces, namespaces as
  scopes, a way from a list to a set other than a fold with `set::insert`) and what
  rationals leave out (item 14: conversion between `rat` and `string`, other rounding modes
  and powers, decimal literals). Each can come after 1.0 as a conservative extension (*Decided*,
  item 42). Arithmetic in GPU-eligible predicates (item 12) came with 0.3.
- **Notation and tools.** Modules that hide their helpers by an export list, after 1.0; a grammar for
  tree-sitter. Listing
  the editor extension in a marketplace is a publication, still to decide; the browser
  page is on the web since 2026-12-17 (<https://bojingler.github.io/StreamLog/>).
- **Engines** ([`docs/performance/measurements.md`](docs/performance/measurements.md)), moved with those of 0.3 by the owner's decision
  at the 0.3.0 round into the beta period (*Beta*, *Engines that scale*), and built there: the hand-over of parts
  on many workers, a tree of a million tasks that hardly loses beyond eight workers any more, a naive reverse as fast under
  Windows as under Linux, and closures on all threads of a large machine (CHANGELOG, `1.0.0-beta.3` and `1.0.0-beta.5`).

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
model (`proofs/README.md`). The evaluation of the skills is in `docs/verification/evaluations/0.3.md`.

What 0.3 leaves:

- **In the specification.** Recursion through an aggregate (shortest paths, company control)
  comes after 1.0 (*A wider bulk engine*). A finer criterion for arithmetic in recursive
  eligible rules, a well-founded semantics for negation that is not stratified, and the
  variables of an aggregated atom projected away can each come after 1.0 as a conservative extension
  (*Decided*, item 42). Row types beyond flat records come with GPU
  unification of constructed terms (*After 1.0*).
- **Tools.** XML for tables and written values, the RDF formats, CSV, and standard streams
  in an encoding other than UTF-8 (`--io-encoding`): none is placed in a release.
- **Engines and devices.** The engine optimizations and the measurements that this section
  named — merging instead of sorting again, the limit of 2²⁶ rows, `xpu`'s cost model,
  `cores` on a large machine, where a GPU pays, and the gigalips — moved by the owner's
  decision at the release round, now into the beta period (*Beta*, *Engines that scale*). Rationals,
  strings and sets that rules make under `@gpu all` are computed on the CPU and read by the
  device as a table; a value column beside each code column would carry them, if analytics
  need rationals on the device. One lock guards all kept extensions, so a second instance
  waits for the first. Linux on arm64 and a device that is not C (Vulkan or WebGPU, say)
  wait for the hardware: `streamlog device check`, `streamlog conform --device` and the
  device tests are the whole procedure, and the device table of `docs/implementation/device-contract.md`
  records the machine, the system and the date.
- **Proofs.** Lemma 7(a), the finiteness of `ext(p)`, stayed outside Lean, as for v0.11 (it is proved
  since 2026-12-24), and
  that the checker's eligibility implies the eligibility of the clauses is a stated
  hypothesis, accepted by the owner for the time being.

## 0.4 — Systems that stay up, released as `0.4.0`, `0.4.7`, `0.4.10` and `0.4.22`

*Opened:* services, pipelines, workflows, simulations, the orchestration of tools and
assistants.

Released on 2026-12-22 (CHANGELOG, `0.4.0`). Specification v0.13 to v0.13.2, upon the
implementation's proposal: channels with a send end and a receive end, which close when no
task can send any more and fail a sender when no one can receive; promises carried by
messages; and groups of tasks that report one outcome, KL1's *shoen* as the unit of
failure. The host as the owner decided it (*Decided*, item 36): JSON at the boundary, eager
inputs, and the library module `host` with the clock, timers, random numbers, arguments,
environment variables and files, each denied unless granted. Runs that are recorded and
replayed on the reference machine, inspected, counted, and stopped by a signal with their
reports. Memory that stays bounded, shown by a run of 72 hours (item 39), with an application
beside it that kept a GPU and the Neural Engine at work (item 40). Dense relations as bit
matrices, a first take, on the cores, the GPUs and the Apple Neural Engine (items 35 and 37),
and the instances of relation arguments computed on the device. The proofs of the process
layer, for v0.12 and again for v0.13: Lemma 11, Theorems 1 to 3, and Corollary 1.1 for v0.12
(item 38; `proofs/README.md`), which completes §6, item 8. Theorem 3 is what the *Outlook*
rests on: a request whose answer is a future is never lost. It promises an owner and not an
answer, so a deadline still needs a timer. The programs of the release are in `examples/`: the
pipeline, the workflow, the hub, the circuit, the authorization service, the agent of the
*Outlook*, the soak and the exposure service. The evaluation of the skills is in
`docs/verification/evaluations/0.4.md`. `0.4.7` (CHANGELOG) added TCP to the module `host` and the two programs
that waited for it, a key-value server under a supervisor and a program analysis that serves an
editor. With them every program that 0.4 names runs. `0.4.10` repairs a crash of every program with
a predicate that takes a set of lists or trees, and values that hold one part many times. `0.4.22` repairs a false
deadlock in programs with groups, refuses what a closed language should not have, and brings the guide for
newcomers and the compatibility corpus (*Decided*, item 42).

What 0.4 leaves:

- **In the specification.** A budget for groups, which counted in steps would make internal
  steps observable; freedom from deadlock as a check one asks for (§6, item 1a); and a deadline
  on a group. All three come after 1.0 (*Decided*, item 42). Today a deadline is a timer of the
  host: a member of the group waits for it and fails.
- **The host.** TCP carries text (*Decided*, item 41): bytes that are no text cannot be sent
  or received yet. A C interface, the hardest thing here
  to change afterwards, and the bridge to the Model Context Protocol come once the host
  library has settled.
- **Tools.** The replay copies and validates the whole state at every step, so it is slow for
  programs with many live tasks.
- **Engines.** What 0.4 left here is built in the beta period (*Engines that scale*): kernels that are
  handed to a GPU together, relation instances that share what they compute, and an index for the CPU's
  evaluator of them.

## Beta — The language is closed, `1.0.0-beta.1`

*Opens:* the language to everyone who must keep what they wrote.

The owner closed the specification at v0.13.12 on 2026-12-24 (*Decided*, items 42 and 43). What
could not be changed afterwards was decided and written down before. On 2027-01-01 the specification was reopened to correct an omission, and Beta's promise to programs did not
change (item 51). Beta rests on five things:

1. **The specification is settled.** No erratum is open: E1 to E10 are corrected in it
   (`spec/ERRATA.md`). `docs/language/syntax.md` is normative for what the specification leaves open: both
   grammars, the notation, the library, the host interface, the exit statuses and the limits.
2. **The programs of 0.2, 0.3 and 0.4 run.** The promise that a program keeps its meaning is worth
   most when the programs people want to keep can be written.
3. **Sound, by proof.** For the calculus of v0.13, Theorems 1, 2 and 3 are proved in Lean under the
   standing hypotheses of §4 and the definitions these refer to, and nothing else: a step keeps a state
   well-typed, a task that runs has a next step, and a future is bound at most once, by its one owner
   (`proofs/README.md`, `Program.Standing13`). Lemma 7(a), that the extension of an eligible predicate is
   finite, is among them, and so are Theorems 4 and 5 and Corollary 1.1 (since `1.0.0-beta.2`), with the
   extension reached after finitely many rounds. Not mechanized: that `ext(p)` is computable. The proofs
   are about the rules of the specification. That the checker and the machines implement those rules is a matter of tests: the conformance suite,
   validation after every transition, runs compared with the reference machine, fuzzing.
4. **Meaning kept, by test.** Every later version must accept each program of the corpus and run it
   only to traces that its record admits (`corpus/README.md`); programs may be added to the corpus,
   and none is taken away. A fix that refuses a program accepted before is made only for soundness,
   and is announced as such.
5. **Platforms.** macOS on Apple silicon, Linux and Windows are verified. Each GPU device is either
   conforming on named hardware or called unverified (`docs/implementation/device-contract.md`).

**What can still come**, since it changes no program that is accepted today:

| Issue (§6) | Why it can wait |
| --- | --- |
| 1a. Freedom from deadlock | A check one asks for, not a condition of acceptance. Its annotations are designed, and nothing in the syntax has to be reserved for them |
| 1b. Freedom from starvation | It removes executions and adds none |
| 2. A send that does not fail, reading past a failure, closing by hand; links and monitors | New forms |
| 3. Richer modes | More programs are accepted |
| 4, 5, 12, 13. More bulk predicates, recursion through aggregates, negation that is not stratified, nested data types | More programs are accepted |
| 6. A complete search strategy | A new form; `all`, `once`, `if`, negated calls and aggregates stay depth-first for good |
| 7. A budget or a deadline for a group, stopping it from outside | New forms |
| 9. Names across the environment boundary; 11. a stream of answers | New forms |
| 10. A cost model, constructed terms on the GPU, distribution | Not about the meaning of a program |
| 13, 14. More of the library, export lists, conversions, decimal literals | New names in reserved places, and texts that are refused today |

**`1.0.0`** follows six months after StreamLog was first used by somebody outside the project, if the last
six months brought no erratum and no change of meaning (*Decided*, items 44 and 50). There is no hurry, and no date.

### The beta period

None of this changes the language. In this order:

1. **What programmers met first** (`1.0.0-beta.2`): text in the library (`textkit`), every error of a
   file at once, rare deadlocks found by `streamlog test`, tests for programs that use the clock, files or
   the network, and the proofs of Theorems 4 and 5 without extra hypotheses.
2. **Timed measurements on each machine**: Apple silicon, Linux and Windows, each alone with its
   work. They say what the optimizations gain, and which of them are worth doing. Done on 2026-12-25 for the
   first of them ([`docs/performance/measurements.md`](docs/performance/measurements.md)); each further one is timed when it is built.
3. **Engines that scale**, the optimizations for each platform, below; most are in `1.0.0-beta.7`.
4. **The interface for hosts in Rust**, the crate `streamlog-host`: built in `1.0.0-beta.8` (*Decided*, item 45). It may still change
   with what its first users find, and is frozen with `1.0.0`. Since `1.0.0-beta.9` the command line runs programs through it. It is on crates.io since `1.0.0-beta.11` (*Decided*, item 46).

5. **Conformance, sentence by sentence.** It comes before the next two items, which rest on it (*Decided*, item 54). How much of the specification our checks reach had never been measured. A first count on
   1 January 2027: of 49 rules of execution the required cases use 48, and all tests together 49. Of 102 places at which the type checker refuses a program the required cases reach 27, all tests 47, and the
   programs of the experiment ten more. 27 forbidden programs, written by hand mostly for the places that nothing reaches, were all refused. So no fault is known there, and a later one might go unnoticed.
   - *A table.* The normative sections are cut into 1,179 numbered units, one for each sentence, rule and row of a table ([`conformance/coverage`](conformance/coverage/units.py)). Two readers who do not
     know the code say for each, apart from each other, which check would fail if an implementation violated it, or that none would.
   - *A test of the table.* For a sample of units the program is broken on purpose, so that it violates them. The check that the table names has to fail.
   - *Enforced.* Each unit has a fingerprint: when its text changes, its entry is open again. A rule or a refusal that nothing reaches any more fails the build.
   - *The gaps are closed*, by cases of our own, and by proposals to the author where a case should be required.
   - *By another model.* A package for somebody from outside, of another family of models or a person ([`experiments/outside-check`](experiments/outside-check)): a checker and a machine from the text alone,
     tests for its sentences, and the definitions in Lean held against it, with errors planted in them to see how much a reader notices. **The machine has been done once**, on 2 January 2027 by OpenAI's GPT-6-Luna ([results](experiments/outside-check/LUNA6.md)): no difference speaks against
     StreamLog, and two weaknesses of the package came out. The checker, the tests and the comparison with Lean are still to be done by somebody else.
   - *Against the checks themselves.* So far whoever plants the faults has also written the tests. Another model plants them: faults that contradict the specification and that all our checks let pass. Each one that it finds is a gap. Faults are planted in the
     definitions in Lean, too, where each has to break a proof or a comparison. And it names sentences that can be read in two ways, each with a program for which the readings differ; the author decides.
   - *Rules before results.* The rules of an experiment are published before its first run, so that others can see the order. In the first three it can only be read from our own clock.
6. **Readers who do not know the program.** The specification was lowered a second, third and fourth time: three agents wrote type checkers from its text
   alone, and agreed with ours on almost 26,000 different programs, while two controls without the text did not ([results](experiments/lowering/RESULTS.md),
   *Decided*, item 52). It is the best means that we have found against errors that code and tests share, and it found an erratum besides. What follows from it:
   - *The same for the machines.* **Done once**: a reference machine written from the text alone allows exactly the same traces as ours for 435 small programs, over every order of steps
     ([trial](experiments/outside-check/TRIAL.md)). There a shared misreading would weigh most: the runtime, the devices and the corpus are all held to this one machine. Still to do: larger programs, and the second machine as a standing judge beside ours.
   - *The same for a part of the bulk layer*, §3.6: an evaluator of eligible predicates from the text alone, on numbers and sets of every size, since the longest-lived fault of a
     release was there.
   - *By others.* A model of another family (begun, item 5), and best of all people. Nothing that one family of models writes can show what it takes for granted.
   - *Always with a control* that does not get the text. Without one, agreement says little.
   - *The three checkers stay*, as further judges of generated programs before a release that changes the checker or the specification.
   - *The step before a lemma.* E10 hid where the proof takes something as given. The list of what the development takes as data ([`proofs/README.md`](proofs/README.md)) is to be read once for this alone,
     and the graph of Lemma 10(c) to be made from a program in Lean.
   - *Four questions to the author*, whether the text means to allow what only our concrete syntax refuses, such as a data type without constructors. **Answered** in v0.13.15 and v0.13.16: it does not.
7. **Something proven that runs.** Until `1.0.0-beta.26` no theorem reached a program that takes the steps of a run: the proofs were about the rules, and the Rust programs were held to the rules by tests, all of them in the end by
   one reference machine that is itself only tested. This changes in five steps (*Decided*, items 53 and 56), each of use by itself, and in an order in which nothing is made twice. All five are done, the last one for small programs, and a sixth that was not planned:
   - *The values.* **Done**: the order `≺`, unification, and the complete table of the built-ins of §1.8 are functions in Lean, with the proof that they are what the specification defines and that the table meets the conditions (B1) to (B4), which had been
     assumed of it as a whole. The Rust code agrees with them in every one of 216,000 random cases ([what runs](proofs/README.md#what-runs)). To come: the unification of the parallel runtime, which is code of its own.
   - *The search* (§3.4). **Done**: a function takes the next step of a traversal, and with a limit on its steps it follows a query to its end, negated calls and aggregates by traversals of the levels below. Its answers are proven to be those of the specification, in the same order
     (`search_correct`), and it says so if the steps were not enough. The Rust reference machine gives the same answers in 5,630 searches of programs that are read into Lean from the neutral form. To come: the searches of the parallel runtime, held against it directly.
   - *A checker of runs.* **Done.** The parallel runtime can record a run, `streamlog replay` finds the steps between what was recorded, and a checker in Lean computes each of them anew. **If it accepts a trace, the specification allows it** (`trace_checked`), for every well-typed program,
     whoever found the steps. It accepted every one of 5,132 runs of programs that are proven to be well-typed, 2,464 of them of the parallel runtime, and noticed all planted faults that can be seen ([what runs](proofs/README.md#what-runs)). To come: larger programs, for which the literal reference machine is too slow; and a command for users that needs less than a clone of the repository. Runs that
     wait for input are checked, too, since `1.0.0-beta.31`.
   - *Bulk answers* (§3.6). **Done**, and without the certificates that were planned for them: a function computes `ext(p)(V̄)` by rounds, level by level, and is proven to find the extension of the specification, no row too many and none missing (`extF_iff`). The bulk engine is held against it in the runs that the checker
     goes through. To come: the relations of millions of rows that the engine is made for, which Lean does not compute; there a certificate would help after all.
   - *The whole machine.* **Done for small programs.** Whoever explores a program hands over the states and where each step leads; a function computes them anew and accepts only if no step is missing. The traces that it then names are exactly those that the specification allows, for the inputs that it is given (`traces_exact`, and `fed_exact` for the line protocol). The explorer of the Rust reference
     machine finds the same ones ([what runs](proofs/README.md#what-runs)). The same is there for a program of one's own, in a clone of the repository (`lowering whole`). Negated calls and aggregates may get channels
     of the run, too, since their outcomes do not depend on names (`outcomes_blind`). To come: larger programs.
   - *The type checker.* **Done.** The theorems on runs speak of well-typed programs, and a function in Lean says now whether a program is one, and is proven right (`Written.checked`). So they have no assumption on a program that it accepts. It says yes to all of 18,648 different programs that the Rust checker accepts. Writing it showed that
     two assumptions of the theorem on all traces had contradicted each other for most programs, in `1.0.0-beta.30` and `1.0.0-beta.31`. To come: that it accepts every well-typed program whose types are all written down.

   Programs come in through the neutral form of the [experiment](experiments/lowering/FORMAT.md), read by a small program that is not proven.

   **What it will not prove**: that the rules in Lean are those of the text, for which there are the regression cases and the readers of item 6; that a record shows everything that a run did outside; that every run of the runtime is right, since only those that are checked are,
   or that a run goes on when it should; the program that reads the neutral form; and Lean's own compiler and everything below it. The Rust code is tested against a better judge and not proven.
8. **Applications of its own.** Built, and part of `1.0.0-beta.29`: a gate for the tool calls of AI agents, and authorization models of OpenFGA with reasons ([`apps/`](apps/README.md)). To come, in this order: a trial of the gate in real work; conditions, which 14 of the 18 sample stores need that are
   refused today, and modules; the gate beside an OpenFGA server and beside Cedar, over the Authorization API that both speak; and the gate before the servers of the Model Context Protocol, for agents other than Claude Code.
9. **What an assessment suggested.** On 1 January 2027 an AI agent that had been told nothing of the project judged the repository, as another had before `1.0.0-beta.14` (*Decided*, item 55). Its corrections to the
   README, the measurements and the [credits](docs/credits.md) are made. These suggestions of it are taken into the plan, in the order of their value as we see it:
   - *`streamlog query` for relations.* It searches as Prolog does, so a rule that calls itself first goes round for ever, also where `tabled all` and `explain` answer at once. It should say so, or compute the relation when asked to.
   - *Tasks that are stuck while others go on* are to be reported without `--inspect`.
   - *Comparisons that others would accept*: FlowLog, Ascent and SRDatalog run by ourselves on one machine, with the program analyses that they use, also where StreamLog will be behind.
   - *What a query can use, and no more, for every relation.* A predicate without relation parameters is computed whole when the program is loaded, also if a query names one node of a graph with millions. Since v0.13.15 the specification leaves it to us when and how much of an extension is computed (§5), so the means that we have for relations as arguments may serve these, too.
   - *The order of joins* by an optimizer, and then joins that are optimal in the worst case. More work on GPUs waits for this.
   - *Aggregates inside a recursion*, for shortest paths and the like, which Flix and Soufflé have. It is a change of the language, so its text comes first, and it may come after 1.0.
   - *Fewer versions*, which somebody outside can follow. And later an interface for C or Python, and a language server.

**Engines that scale** opens bulk queries over public graphs of hundreds of millions of rows, and every
core of a large machine. Every primitive still returns what `cpu` returns. The work was moved here
from 0.2, 0.3 and 0.4 by the owner's decisions:

- *The extension of a predicate.* Built and timed: new rows are merged into the sorted
  relation, a relation may have as many rows as 32-bit numbers can place, and large tables are read, sorted and
  coded on several threads.
- *`xpu`.* Built and timed: what a round or a batch costs on each member by its
  rows, corrected by the program's own times, and components that move between their rounds. (Buffers shared
  without copies do not pay on Apple silicon: the copy is about one part in a hundred.) Several GPUs
  on one closure: they share the products of bit matrices; joins stay on one GPU.
- *Rounds on a GPU.* Built: a round of joins waits only for the numbers that the host needs, and buffers are used again. To be timed
  before it is published. A loop that never comes back to the host would hardly gain more.
- *`cores`.* Built and timed: buffers whose memory is used again, large pages on Linux, and steps cut by their work, on as many threads as they are worth.
- *Batches.* Built and timed: the extensions of the load and the answers of a batch stay in codes until the
  task that asked reads them, and an answer that ascends already is not sorted.
- *Dense relations as bit matrices.* Built and timed: products that go from bit to bit and
  end when a row is full, and that `xpu` places by what they took so far; and a closure that begins with
  joins and goes over to matrices of up to 65,536 constants between two rounds, also where the atoms of its
  rules have constants, tests or more columns, and for the same generation; and rounds computed row by row
  where the relations multiplied have few pairs; and predicates that call each other, as in a points-to analysis, row by row without a
  join (`1.0.0-beta.17`). Still to do: rows with many of all pairs as bits there, too.
- *The memory of large relations.* Built (`1.0.0-beta.23`): tables read from files are kept by columns, only what a query can read stays after the load, and nothing is held
  longer than it is needed when a recursion leaves the joins; and a large round of joins is not made where a sample says that it finds most rows many times (`1.0.0-beta.24`). Still to do: the indices; and the column of zeros
  with which every table of the engine begins, a third of a relation with two columns.
- *When to leave the joins.* Built (`1.0.0-beta.24`): a sample of the next round tells how many pairs lead to a new row, and the lists for the evaluation row by row are made by all threads. The rule that looks at the time of each
  round is still weighed with what these lists took before.
- *Recursions that keep an argument.* Built and timed (`1.0.0-beta.5`): such a component is evaluated for each value of the
  argument by itself, without sorting or merging, with any number of constants. Still to do: predicates with more columns, which go
  by indices now, without a join (`1.0.0-beta.18`).
- *Only what is asked for.* Built: a query on a relation that depends on a set, and that names a constant, computes the
  rows with this constant only, where the recursion has one of the usual forms (`1.0.0-beta.13`); so does a query on a predicate that calls the recursive
  one, for the values that its rules read, and what was asked about the last sets is expected of the next (`1.0.0-beta.14`); and all values are
  one search if nobody asks which one it was (`1.0.0-beta.16`). Still to
  do: `tabled all`, and the general case, in which the constants asked for grow with the recursion. What is computed at load stays whole
  (*Decided*, item 48).
- *From one set to the next.* Built (`1.0.0-beta.14`): the relations over a set that changes a little are corrected instead of computed again, with
  recursion, negation and aggregates, and since `1.0.0-beta.16` large answers follow them. It is done on the CPU by one thread. Still to do: changes that touch a large part of a dense graph, which are computed anew.
- *The parallel runtime.* Built and timed: the hand-over of parts on up to 128 workers, a
  search that gives back the frames it cannot reach, and tasks that are worked off branch by branch without
  shared counts; and on one worker, calls that enter the only clause that can match directly, and patterns taken
  apart without a check for their new variables. Since `1.0.0-beta.6` the search is a machine with registers, and since
  `1.0.0-beta.7` it waits less for its data: on one worker 2.7 to 5.5 times as fast. Since `1.0.0-beta.14` a set that nobody reads
  again becomes the next one, without a copy, and since `1.0.0-beta.15` a large set shares its pieces with those made from it, whoever holds them.
- *The tune-in* (*Decided*, item 37). Built and timed: `xpu` measures the devices of a machine when it first has enough work for them, and
  learns from its own work after that. Nothing else is measured, since timed runs found no gain in it.

Then the measurements that are published: where a GPU pays, from timed runs on public graphs and fact sets
beside the numbers of the engines people know, and the gigalips.

**The gigalips.** The plan of 1981 asked for 100 M to 1 G logical inferences per second,
and its evaluators credit a parallel inference machine with about 100 M. The question named here was whether one
machine reaches 1 G bottom-up: `ext(p)` of recursive predicates over public graphs, with an inference counted
as the README counts it, a head row that a rule derives before the rows already known are removed. **It does, since
`1.0.0-beta.5`** (2026-12-25): reachability in the Gnutella network of August 2002 takes 2.1 billion inferences, each made by
itself, at 6.1 G a second on the 128 threads of a Threadripper under Linux and 4.5 G under Windows; and in a mesh the 16
threads of an M4 Max make 3.5 G ([`docs/performance/measurements.md`](docs/performance/measurements.md)). It was the cores and not the largest NVIDIA GPU: joins of tables on an
RTX 5090 come to 533 M. Top-down, where an inference is
a call in a search, which is what the 1980s counted, one machine passes the billion too, since `1.0.0-beta.7`: 3.6 G on the 128
threads of the Threadripper under Windows, 3.4 G under Linux, and 1.0 G on the sixteen cores of the M4 Max, each task alone on a worker. Products of bit matrices count the inferences of the joins they
replace and do not make them one by one, so their number is given apart and answers neither question.

## After 1.0

Conservative extensions, each for the applications it opens. Their order is decided by what
the users of 1.0 build.

| Theme | Opens | Needs |
| --- | --- | --- |
| **Knowledge that is large and changes fast** | Authorization and analysis over millions of facts that change every second | No change to the language: `ext(p)` kept up to date from one set to its successor instead of computed again; what a query asks for passed on through the rules above a recursion and into recursions of any form (*Engines that scale*); relations kept on disk |
| **Links and monitors** | Supervision of single tasks, where a group is too coarse | An extension of closing channels (§6, item 2) |
| **Answers as a stream, and a complete search** | Provers and planners; enumerations that are slow or without end; predicates run in several directions; the idioms of KL1 that need a variable to travel | A streaming query form (§6, item 11); a complete strategy as a new form, iterative deepening or tabling for every pure predicate (§6, item 6), under which every answer is reached after finitely many steps; richer modes with partial structures (§6, item 3) |
| **Many machines** | Clusters; several GPUs; a service that survives a machine; replicas of a knowledge base that agree without coordination | Names across the environment boundary (§6, item 9) and the distributed extension (§6, item 10). Placement as an annotation that, like `@gpu`, changes no result: what the processor pragma was in KL1. A check that a bulk predicate is monotone in the sets it is given: under such rules, replicas of knowledge that only grows hold the same answers once they hold the same facts, in whatever order the facts arrived, and no answer is ever taken back (the CALM theorem) |
| **Constraints** | Scheduling, timetabling, configuration | Finite domains inside encapsulated search, in the line of GDCC, the project's constraint language |
| **Guarantees** | Coordination that must not deadlock; bounded resources; a checker that need not be taken on trust | Deadlock-freedom for a typed fragment (§6, item 1a); starvation-freedom (item 1b); the cost model (item 10); the checker tested against an executable form of the Lean definitions |
| **A wider bulk engine** | Shortest paths; dataflow analyses; who controls a company through the shares of others; the alignment of sequences, which the project did for proteins; answers with their reasons, their counts and their costs; rewriting modulo equations | Aggregates inside recursion, over a lattice. Facts with a tag that the rules combine (provenance semirings): the facts an answer rests on, the number of its derivations, its least cost, with weights as exact rationals. GPU unification for constructed terms (§6, item 10) |
| **A compiler** | Speed; a language that builds itself | An abstract machine and native code, as KLIC compiled KL1 to C; the checker written in StreamLog, as PIMOS was written in KL1 |
| **Predicates as values** | Libraries with map and fold | Pure predicates as arguments, typed and moded |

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
    that its output is reproducible, and `docs/language/syntax.md` says what happens to a name that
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
    says that `d` divides `n`; `sum` and `rat_sum`, `abs` and `rat_abs` (docs/reference/standard-library.md,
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
    *Engines*), and the work of making it fast later (*Engines that scale*, item 44). The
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
    about 1,024 on the Linux machine with an RTX 4090), so no fixed size limit is set. `xpu`
    kept its fixed order for dense rounds, the GPU first, until the optimizations of the beta period; now it
    learns the place from the products themselves. The number of
    CPUs, GPUs and NPUs (the Neural Engine) varies from machine to machine, so the runtime
    was to tune in at startup: to measure the engines it finds and to decide the basic routing
    parameters of the scheduler from that. **Closed by the owner on 2026-12-26 with what was built**, which
    differs from that in three points. `xpu` measures when it first has a large piece of work, not at startup,
    since that takes 0.1 to 0.5 s and a small program a hundredth of a second; the result is not kept
    between runs. Only `xpu` measures: the default, `cores`, has nothing to choose. And some numbers stay fixed for all machines: the
    size up to which `xpu` leaves a relation to the cores, the size and the wait of a batch, the costs by which a recursion is evaluated by
    matrices or for each value, and at most 32 threads for loading and for the steps beside the products of matrices. The last was timed on
    the Linux machine with 8 to 128 threads: 32 is within a tenth of the best everywhere, once uneven steps are cut
    into small parts (`1.0.0-beta.10`). The bandwidth of the memory is not measured either: four threads come close to it there.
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

41. **TCP as a service of the host**, decided by the owner on 2026-12-22 from a design note
    outside the repository. A listener and a connection are send ends that the host closes
    when no task holds them any more; there is no `close`, so a worker that is removed with
    its group closes its connection without a line of code. Grants name addresses,
    `--allow-listen <address:port>` and `--allow-connect <host:port>`, in place of the one
    `--allow-net` of item 36. Every request that can wait has a time limit, 0 for none. The
    data is text; bytes wait until a program needs them. The program that serves an editor
    speaks plain lines of its own: the Language Server Protocol would be a project of its
    own.

42. **What Beta closes**, decided by the owner on 2026-12-23. After Beta the
    language does not change, so whatever could not be added later without changing the
    meaning of an accepted program is fixed before it. *Search*: `all`, `once`, `if`, negated
    calls and aggregates mean the depth-first traversal of §3.4 for good (v0.13.4, §0); a
    complete strategy can come only as a form of its own. *Groups*: the strict rule stays, no
    member takes a step of its own after the first failure (v0.13.5, §5 and §6, item 7); a failure that a
    group caught does not count for the exit status, and one in no group does (7(d)).
    *Channels*: a channel used through one name never closes (2(d)); both receive forms raise
    at the end of a stream whose sender failed, and a mark is never removed (2(b)).
    *`std::error` and `std::outcome`* never get another case. *Names* (v0.13.5, §1.1): no later
    version reserves a word or takes an unqualified name; a later form begins where the text is
    no program today, and the names of the built-in types are reserved as names of data types
    only. *Numbers* (v0.13.6 and v0.13.9, §1.1): `1.0` is refused, so that decimal literals can come
    later (§6, item 14), and so is a number directly followed by a letter (`1e5`) or, by our syntax,
    by `_` (`1_000`); a numeral has no leading zero, in a program and in an environment input
    (v0.13.11, §1.2). *Values* have one written form, in traces and wherever else one is shown: a value of
    a data type is its constructor term, lists included, `cons(1,cons(2,nil))` (v0.13.12, §1.2). *Forms read by accident* (0.4.17) are refused: `rows` with no row, `c((x))` as a
    receive, a data type named like a type parameter, a JSON object with a member twice. *The library* (v0.13.7, §1.1): a program uses only the public names of a module it
    includes and declares nothing in its namespace; a module promises the sequence of answers of each
    public predicate and that its search ends; a public name is never taken back; modules that hide
    their helpers by an export list can come after 1.0. *Published data types*: new cases only at the end of an
    open one, such as `host::reply`, for which a clause set needs a last clause that takes every value;
    `host::link`, `std::error` and `std::outcome` are closed. *What Beta promises*: both grammars of
    `docs/language/syntax.md`, which becomes normative; what is accepted, and which traces a program may show; the
    line protocol, JSON and TSV as written and read; the exit statuses; limits that only rise; the
    published names and answers of the library. Not promised: the wording of messages, warnings and
    reports; the options of the commands other than `run <file>` with `--trace`, the layout of `query`, all that
    `explain` and `plan` print, the workspace server's protocol and the test equipment of §5.1; which of
    several admissible traces a run shows; speed, memory use and the device that computes
    a query; the interface for hosts in Rust, which is frozen with 1.0.0; the helpers of the library. *The
    specification*: Beta closes on the last version issued before it. After 1.0 come the check for
    deadlocks (it answers "free of deadlock" or "unknown" with a reason; it covers futures, channels used
    through their ends, groups and the channels of `Ext`, also when tasks fail, and answers "unknown" for a
    channel used through its one name; it infers what it needs, and an annotation on a signature is a
    promise that it checks; it trusts the module `host` and says so in its answer), a deadline as a way to
    stop a group from outside with an outcome type of its own (7(c)), a receive form that hands over the
    failure as a value, and the rest of §6.

43. **The specification is closed at v0.13.12**, declared by the owner on 2026-12-24, and Beta stands on
    it.
44. **The beta period**, decided by the owner on 2026-12-24. It lasts six months, and `1.0.0` follows if
    there was no erratum and no change of meaning in them. (Item 50 adds a condition and takes away the date.) The versions are `1.0.0-beta.N`, one number
    for each push to the main branch. JSON is an encoding of its own beside the written form of
    values: a list stays an array there. When the rest of the plan after the first beta is done, the
    optimizations for each platform follow within the period; they were placed after 1.0 before.
45. **The interface for hosts in Rust**, decided by the owner on 2026-12-25. One crate, `streamlog-host`, has a promise, by semantic versioning
    from `1.0.0` on; the others are the inside. `Program`, `Options`, `Run` and `Answers` carry it. A value is closed, with
    doors: Rust's own types, text, JSON, and a look inside. Events, stops, views and errors may get further cases, and the outcomes
    may not, since the specification closes them. A host waits with `next(timeout)`, or is called (`on_event`); no library for
    asynchronous programs is chosen. The services of the module `host` belong to the crate and are denied until they are granted by
    name. A file lists the whole interface, and a test holds the crate to it. After 1.0 come the C interface and bindings
    for other languages on top of it, built-ins defined in Rust, and programs that share one set of tables.
46. **StreamLog on crates.io**, asked for by the owner on 2026-12-26, from `1.0.0-beta.11` on: `streamlog-host` for hosts in Rust and `streamlog`, the
    command line. The ten crates they are built from are published with them, since crates.io takes no crate without its parts, and say on their
    page that they are the inside. All twelve carry one version and ask for exactly that version of each other, so that an optimization may
    go on changing the inside.
47. **Reports and contributions**, decided by the owner on 2026-12-26. Reports are public issues, except for what somebody could use against
    somebody else: memory safety, a program that gets more than it was granted, a limit that does not hold, a crash that a stranger can cause. Those
    come in private (`SECURITY.md`). A small correction is welcome as a pull request right away, anything larger starts as an issue, and
    extensions of the language wait until after `1.0.0` (`CONTRIBUTING.md`).
48. **Computed only as far as asked for**, decided by the owner on 2026-12-27, for predicates with relation arguments alone. Their extensions are
    computed when a query asks (specification §5, *Extensions*), and which part of one is computed cannot be observed. For all others the
    specification says that they are computed at load, and so they are, whole.
49. **The memory limit is that of the machine**, asked for by the owner on 2026-12-27: four fifths of what the machine or the container has, instead of
    8 GiB everywhere, and `--max-memory` for another number. It is a part of all memory and not of what is free, so that a program meets the same limit on
    every run. `streamlog mcp`, which an assistant starts without being asked, keeps to 2 GiB.
50. **`1.0.0` waits for others**, decided by the owner on 2026-12-31: it comes no earlier than six months after StreamLog was first used by somebody
    outside the project. A quiet period proves little while nobody else looks, and being checked from outside is worth more than a date. *Used* means
    that somebody who has no part in the project wrote a program of their own with it, or built it into one, and that this can be seen: in an issue,
    in a discussion, in a repository. Downloads do not count, since machines make them, too, and StreamLog itself reports nothing to anybody.
    The day of the first use will be written down here. So far we know of none.
51. **The specification is reopened**, by its author on 2027-01-01, for corrections. v0.13.13 corrects erratum E10, and v0.13.14 errata E11 and E12, in the sense that the implementation suggested: the call of a
    group counts as a use of the procedure (§1.9). No rule and no required trace changed, and no program that was accepted is refused, since the checker had always counted it. What Beta
    promises to programs stands. The six quiet months that `1.0.0` asks for begin anew with this day. It **stays open for some days** (the owner, the same evening), so that what the check by another
    model and the next proofs find can go into one version together. The six quiet months before `1.0.0` begin when it is closed again. On 2027-01-02 v0.13.15 and v0.13.16 decided all that had been
    collected: table rows take no ascriptions, a data type has a case, the eight reserved words name nothing, strings and sets have one written form, a doomed task takes no rule but two, and when an extension is computed is free. Each time it is the reading that the checker had, so nothing is refused
    that was accepted. The server of §3.10 with ends became the required case B47.
52. **What the experiment with independent type checkers showed goes into the plan and the documents**, asked for by the owner on 2027-01-01 (*The beta period*, item 6).
53. **The reference machine is to be proven**, decided by the owner on 2027-01-01 (*The beta period*, item 7). The occasion was a comparison with Axon, a compiler written in Lean by an agent (M. Rinard,
    [Testing, Credible Compilation, and Verification in the Axon Verified Compiler](https://arxiv.org/abs/2605.01660), 2026): its theorem is about a program that runs, ours are about rules. Neither reaches
    the processor.
54. **Conformance to the specification is measured, and comes first**, decided by the owner on 2027-01-01 on their own question whether the checks cover it (*The beta period*, item 5), together with a package by
    which another model can check StreamLog.
55. **The README follows an independent assessment, and the credits stand in three groups**, *built on*, *inspired by* and *earlier work*, for the release after `1.0.0-beta.25`; the owner left it to the implementer on 2027-01-01 whether to keep this (*The beta period*, item 9), and it is kept for the errors that it found.
56. **A checker of recorded runs, proven in Lean, comes before the whole proven machine.** The owner proposed it on 2027-01-01 and left the order to the implementer, so that it is reasonable and avoids additional work (*The beta period*, item 7).

## Standing work

At every change: README, CHANGELOG and the documents in `docs/` move with the code. The
Claude Code skills for application developers (`.claude/skills/`) follow the language, the
command line, the devices and the host interface, and their test keeps every program in
them honest. From 0.2 on, each release adds an evaluation of the skills: an assistant that
has only the skills must write the programs of that release (`docs/verification/evaluations/`; 0.2's is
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
