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
with it. For each of the three roles above: what they will want, what works in 0.1, and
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
  heads, a standard library, and queries asked at a prompt (`streamlog query`).
- **Missing.** Negation; constraints; a complete search strategy.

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
  interleaving from the command line; groups of tasks with a budget; memory over long runs,
  which is unmeasured.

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
- **Missing.** Facts from files and results to files; comparison, negation and aggregates
  in rules; facts that change while the program runs; an explanation of an answer; the GPU
  devices on Windows; the cores of a large machine put to full use: on 128 threads
  `cores` is no faster than on 16 (0.3, below).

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

- **Works today.** A program behind channels, with a host in Rust; rules over tables that
  are fixed in the source, with requests collected into batches on every device; a future
  for each call, whose promise is used exactly once and whose owner the reference machine
  checks after every transition.
- **Missing.** Numbers and order in the rules (0.2); negation, aggregates, facts that
  arrive and change, explanations (0.3); the host with timers and sockets, groups of tasks,
  record and replay, and the proof of Theorem 3 (0.4). 0.4 runs it with a stand-in for the
  model. With a host that reaches a real one it is the same program, and through a bridge
  to the Model Context Protocol the tools that assistants already have become its channels.
- **What it asks of speed.** Every call of every agent asks what it reaches, over all the
  systems: a recursive query over millions of facts for each step. How far one machine
  carries this is what *The gigalips* measures (0.3).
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
| Patterns, clause sets, a library, an interactive query (all four there since `0.1.15`) | Writing more than a page | 0.2 |
| Facts from files; comparison, negation and aggregates in rules; facts that change; explanations | Every knowledge base beyond reachability over fixed facts | 0.3 |
| The GPU devices on Windows; `cores` that uses every core of a large machine; `xpu` that knows where a GPU pays | People with an NVIDIA GPU under Windows; anyone with more than a few dozen cores; bulk queries left to `xpu` | 0.3; continuous integration on Linux, macOS and Windows runs since `0.1.3` |
| A failure that reaches receivers, promises in messages, a host with time, files and sockets | Every program that must stay up | 0.4 |
| A language that no longer changes under a program | Everyone who must keep what they wrote | Beta |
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

The first alpha release was `0.1.0` (tag `v0.1.0`); the version is now `0.1.35`, and each
push raises the last number until `0.2.0`. The specification has versions of its own and is
at v0.11: qualified names that a program declares, the orders that carry meaning stated, and
the corrections of v0.10.1 folded in. The
path below would take it through more versions to a closed one; how they are cut is
its author's decision. No release has a date, and Beta takes the time that its claim
takes.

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

## 0.2 — First programs

*Opens:* the first hour of all three roles, and the classics of the line.

**For the specification.** Built-in predicates as one schema with `member` as its first
instance, exact integers of any size, set values written in programs, and order tests in
GPU-eligible predicates are in specification v0.9 and implemented since `0.1.6`. Type
parameters for data types, predicates and procedures, with the prelude `list(α)`,
`option(α)`, `pair(α, β)` and the built-in `set::to_list`; the rule that every instance is
determined, with the ascription `(t : τ)`; and the base type `rat` with nine built-ins are in
specification v0.10 and implemented since `0.1.7`. Qualified names `ns::name` that a program
declares, in every namespace but the twelve reserved ones, are in specification v0.11 and
implemented since `0.1.12`. What v0.11 leaves open is in its §6:

- **Type parameters, what is left out** (item 13): nested data types and polymorphic
  recursion, parameters on tables and GPU-eligible predicates (the two belong together,
  since both give up or use the finite set of instances), further prelude types under
  qualified names in reserved namespaces, whether a namespace should mean more than a
  spelling (scopes, export lists), and a way from a list to a set other than a fold with
  `set::insert`.
- **Rationals, what is left out** (item 14): conversion between `rat` and `string`, other
  rounding modes and powers, decimal literals.
- Arithmetic in GPU-eligible predicates needs a criterion under which `ext(p)` stays finite
  (item 12), and waits for 0.3.

**In the concrete syntax** (`docs/syntax.md`; each is a translation into the core).

- Operator and list notation is implemented since `0.1.10` (*Decided*, item 22;
  `docs/syntax.md`, *Operators and lists*). Since `0.1.19` the generators write it, with
  patterns and clause sets: each generated program with notation is held, under every
  interleaving, to its meaning written out by the generator without the elaboration, and
  the differential tests and the theorems as properties run such programs on both
  machines. Since `0.1.24` the generated expressions include rationals, and each program
  with notation is also printed in the KL1-flavoured syntax, read back by that front end and
  held to the same meaning.
- Patterns in the heads of pure clauses, clause sets with patterns and guards for
  procedures (a chain of `if`s in textual order, proved exhaustive and without unreachable
  clauses), `_` and the warning for a variable used once are implemented since `0.1.13`
  (*Decided*, items 24 to 27 and 31; `docs/syntax.md`, *Patterns and clause sets*). This
  gives KL1 its notation back without its suspension: an input is ground when a procedure
  is called, so a match never waits, and waiting stays where it is written, at a receive or
  a `wait`.
- Included files and the standard library, `listkit`, `mapkit` and `numkit`, written in
  StreamLog over the prelude and built into the binary, are implemented since `0.1.14`
  (*Decided*, items 28 to 30; `docs/syntax.md`, *Included files*, *The standard
  library*). Left of it: modules that hide their helpers (export lists), which would need
  scopes; a library of the host side (files, a clock), which is 0.4's.

**Tools.**

- `streamlog query`, a pure query asked of a program from the command line or at a prompt
  with its answers one at a time, exists since `0.1.15` (`docs/syntax.md`, *Queries*). The
  query is the clause of a generated predicate, so it is checked as a clause is; the
  answers come from the pure engine in the order of the reference traversal. The tool
  drives the search; the language gets no new form.
- `streamlog test` and `streamlog ref explore` exist since `0.1.11`
  (`docs/syntax.md`, *Tests* and *Every interleaving*). `test` holds programs to the
  `% events:` lines written in them, on both machines, and replaced the shell script of the
  skills; `ref explore` gives the traces of every interleaving of a small program, a
  shortest schedule for each deadlock, and whether some run never ends.
- `streamlog mcp`: StreamLog as a live environment for an assistant, after Smalltalk's
  Workspace and Transcript, served over the Model Context Protocol on standard input and
  output. The files stay the source: a definition is written into its file only when the
  whole program checks with it. Every evaluation (check, run, a query with its answers one
  at a time, explore, a step-by-step run on the reference machine) works on a snapshot of
  the files, and its events go to a transcript that a person can watch while the assistant
  works. The plugin `streamlog` declares the server. Decided on 2026-12-11 (*Decided*, item
  32); it comes in three rounds: `0.1.16`, the correction of `ref explore` that its
  `explore` tool needs (fair runs, states up to renaming, incomplete results), done;
  `0.1.17`, the server with its first nine tools, a budget and pause for the parallel
  runtime, and the ends of items from the parser, done (docs/syntax.md, *The workspace
  server*); `0.1.18`, live runs (`start`, `offer`, `events`, `stop`) and the reference
  machine one transition at a time (`ref_start`, `ref_step` with the value of an input for
  R-IN, `ref_state` with the validator's verdict, the search invariant checked by the
  traversal witness), and the cancellation of `explore` and `test`, done. A cancelled first
  `query`, `run` or `start` is dropped, since its client never learns a handle.
- Diagnostics show the line of the source since `0.1.15`, and since `0.1.23` a message of
  the checker about an action or atom stands at its line and column (`docs/syntax.md`,
  *Diagnostics*): the lowering records where each node of a body was written, and the
  checker says which node a message is about. A message about the end of a body, or about
  a declaration, stands where the clause or declaration begins.
- A grammar for editors, and guides for people who come from KL1, from Prolog, from
  actors and from Datalog, each idiom with its StreamLog form or the reason why it has
  none, exist since `0.1.20` (`editors/vscode/`, `docs/guides/`). Every program in the
  guides is held to its trace on both machines; the grammars are tested to know every
  keyword and reserved namespace. Left of it: a grammar for tree-sitter, and the extension
  in a marketplace, which is a publication.
- Continuous integration on GitHub's runners for Linux, macOS and Windows runs since
  `0.1.3` (README, *Building and testing*), and since `0.1.5` a push to `main` lands only
  when it has passed. The runners have no GPU, so the device checks stay on machines that
  have one. Since `0.1.26` a workflow builds a binary per release for Linux (x86-64, ARM),
  macOS (Apple silicon) and Windows (x86-64), when a version is tagged or by hand, and keeps
  the packages for the person who publishes the release (README, *Building and testing*).
  Since `0.1.27` the checker and the reference machine are built for the browser as well
  (`web/`, README, *In the browser*): a page checks, runs and explores a program with
  nothing installed, in a worker, with the texts and exit statuses of the command line.
  The reference machine is sequential and uses no device, so nothing is lost but speed
  and nesting deeper than a browser's stack. Left of it: putting the page on the web
  (GitHub Pages, say), which is a publication.

**Engines.** The classics are timed since `0.1.30` on the Linux machine, given to
StreamLog alone: the queens on one to 128 workers, the ring and the tree of tasks, and naive
reverse (README, *Speed*, *The classics*). Timing them found a cost and ended it: a list
built by a clause with an output pattern cost a square of its length, the naive reverse a
cube (CHANGELOG, *Fixed*). What they show is left:

- The queens of twelve run 11.5 times as fast on sixteen workers as on one and 26 times on
  128, with the CPU time growing 4.6 times: the hand-over of parts. Since `0.1.11` a large
  part is paid for by the steps of the search that hands it over, which ended a cost that
  grew with the square of a long search; a wide tree is as fast as before it. One `all` of
  `streamlog bench` still gains up to 32 workers and no further.
- The tree of a million tasks gains up to eight workers and loses beyond: on 128 workers
  its CPU time is about 120 times its time on one worker (0.4, *Engines*).
- A search keeps every frame until it ends: the reversal of 4,000 elements holds 1.7 GB.
- Reading the store took 21 % of the latest profile of sixteen workers.
- On Windows, on the same processor as the Linux machine, one worker took 1.6 times as
  long for the queens of eleven (single untimed runs): the allocator is the first suspect,
  as it was under Linux before `0.1.2`.

Integers are kept in a machine word while the value fits and in as many words as it needs
beyond (since `0.1.6`). What that costs is measured since `0.1.31` (`streamlog bench`,
README, *Speed*, *Arithmetic*): leaving the machine word costs about a sixth of the rate of
a sum, numbers of 52 words are added at 0.72 of the rate of machine words, and their
squares at 0.31. On a device an integer is a code like every other constant, so its size
costs nothing there. Or-parallel search on the M4 Max, measured again in a timed run
with `0.1.31`, is as fast as before the change of `0.1.11` to the hand-over.

**Proofs.** Typing is invariant under renaming since `0.1.21` (`proofs/`, `Rename` and
`RenameTask`): "a variant of a well-typed clause is well-typed" is a lemma, so Theorem 1
holds under hypotheses on the clauses as written, and renaming a task, its search status
included, keeps it typed, so the theorem speaks about the identified tasks of the
specification. Two facts about the program as a parameter remain hypotheses there: a
renaming of a list of variants is a list of variants (proved for the variants of §1.7 as
a relation), and the built-ins' interpretations consist of values. Since `0.1.22` fresh
variants are proved to exist for the variants of §1.7, so Lemma 5(b) needs no hypothesis
for them. Lemma 6, search determinism up to variant equivalence, is proved since `0.1.25`
in its parts (a) and the step-for-step (b), with mgus unique up to renaming. Since `0.1.28`
the ordered search tree is in the model, with Lemma 8 (I2) and (I3) (every configuration of
the traversal a prefix of the tree, its answers those of the success leaves to the left, in
order) and Lemma 6(c) for the traversal (the answer sequence, the first answer and
exhaustion are functions of the query). Since `0.1.32` Lemma 8 and Lemma 6 are complete:
a finite subtree is traversed with the answers of its success leaves in order and an
infinite one is never left, so a traversal is exhausted exactly when its tree is finite;
what an `all` collects and whether its destination matches are functions of the query, the
template and the destination. Since `0.1.35` the search layer is complete with the schema
for built-ins, which the development has since `0.1.6`: Lemma 5(e2) at its final instances
and (e3), the latter as the soundness of a successful path (a ground proof tree from the
selected clause variants). For the type parameters of v0.10, which the
development has since `0.1.7` with Lemma 10(a) and (b): Lemma 10(c) (finitely many
instances) and R28 are proved since `0.1.34`, for the dependency graph of the declarations
given as data. Lemma 10(d) holds since `0.1.33` for every rule of §3.3–§3.6 as for the pure search: the
executions and traces of a program do not depend on the instances chosen in typing it.

**Programs that must run** (in `examples/` since `0.1.11`, each held to its trace on both
machines by `streamlog test`, and run at larger sizes on the parallel runtime by the tests).
The sieve of Eratosthenes as a chain of filter tasks; Hamming's
problem (the numbers 2ⁱ3ʲ5ᵏ in order, from three streams); quicksort; the queens, all
solutions (92 for eight); the Towers of Hanoi; naive reverse; SEND+MORE=MONEY; the zebra
puzzle; sudoku; a derivative with simplification; the convex hull of integer points; a bank
account as a server; a ring of tasks, and a tree of a million tasks that sums its leaves.

With them, elementary mathematics stands like this: algebra is symbolic, as it is today;
arithmetic is exact on integers; the theory of finite sets is complete; geometry is exact
on integer points, and on rational points once there are rationals.

## 0.3 — Knowledge at scale

*Opens:* program analysis, authorization, knowledge graphs, graph analytics, chart parsing,
and knowledge that changes while the program runs.

**For the specification.**

- **Negation and aggregation** (§6, item 5). Negation of a goal in pure predicates: the
  modes make the goal ground, which is the condition under which negation as failure is
  sound. Stratified negation in GPU-eligible predicates. Aggregates (count, sum, least,
  greatest) over a lower stratum. Arithmetic in GPU-eligible rules as far as `ext(p)`
  provably stays finite.
- **Relations as values**, in place of the mutable fact store of §6, item 4. A GPU-eligible
  predicate may take sets as inputs and read them with `member`, and `ext(p)` is then
  defined for the sets it is given. Knowledge that changes is a set value: a task holds it,
  changes it with the set operations of 0.2, and hands it to the tasks it spawns, and a
  bulk query runs on the set it was given. A value is its own snapshot. So the state gets
  no store, a query stays a function of its arguments, and tasks still share nothing that
  changes (§0, item 2). Facts arrive at run time this way already: a set is a legal input
  on an `Ext` channel today, and a pure predicate searches it on the CPU with `member`.

**Tools.**

- Tables read from files and sets written to files, tab-separated. The specification
  allows it as it is: `Tab` is a set of rows of constants, and the order in which they
  "were written or loaded" carries no meaning (§1.6).
- `streamlog explain`: why a row is in `ext(p)`, as one derivation.
- The plan and the row counts of a bulk query.

**Engines and devices.**

- `ext(p)` on a device sorts the whole relation again after every round, where merging the
  new rows into the sorted table would do (`datalog.rs`). The limit of 2²⁶ rows per
  relation. Building the codes of millions of constants at load.
- `ext(p)` for sets that arrive while the program runs: computed when the first query asks
  for it and kept while the sets are alive, with the codes built for each evaluation (a set
  is already in canonical order, so that is a merge) and each set uploaded once. Until
  `ext(p)` is kept up to date from one set to its successor (*After 1.0*), every changed
  set costs a full evaluation; a table of the program stays the fastest place for facts
  that do not change.
- **The GPU devices on Windows**: OpenCL and CUDA loaded through the Windows loader
  (`LoadLibraryW` and `GetProcAddress`, still without a dependency), then verified on an
  NVIDIA GPU there as they were under Linux. Linux on arm64. A device that is not C (Vulkan
  or WebGPU, say), if wanted: the contract allows one that ports the kernels by hand and
  passes the same tests. Whoever has the hardware can verify a device: `streamlog device
  check`, `streamlog conform --device` and the device tests are the whole procedure, and
  the device table of `docs/device-abi.md` records the machine, the system and the date.
- `xpu` with a cost model per member, fitted at two sizes, and buffers shared without
  copies where CPU and GPU share memory. Today it times its members on one small batch,
  where a GPU's fixed costs decide: on the Linux machine that put CUDA at 0.13 of the speed
  of `cores`, while CUDA computed the closures 1.4 to 1.8 times as fast as `cores`, and
  so `xpu` lost to CUDA alone (README, *Speed*).
- **`cores` on a large machine.** Since `0.1.3` its steps run on a pool of threads started
  once (290 thread starts in a benchmark run that started 82,668 before), and a large
  result is turned back into terms in parts. On the Linux machine that took the closure of
  5.1 M rows from 2.1 s to 1.3 s, but it is no faster on 128 threads than on 16 (1.2 s),
  while the sixteen cores of the M4 Max take 0.34 s. So what is left there is not the
  threads. Suspected, and to be measured first: every step takes its results fresh from
  the system's allocator and faults their pages in (glibc's `malloc` and `free` took more
  than half of the user time of a benchmark run of `cpu` there, in a profile), which buffers that are reused would avoid, or
  results kept as codes where the next step reads codes. Also open: batches of requests
  are no faster on `cores` than on `cpu` there; and the decoding in parts costs `cpu`
  about 0.1 s at 0.8 M rows on Linux, not on the M4 Max. Every primitive still returns
  what `cpu` returns.
- **Where a GPU pays.** On the development machine the sixteen cores beat its GPU at every
  size measured, by 6.9 times at 5.1 M rows. On the Linux machine (128 threads, an RTX
  4090) CUDA is the fastest device at 0.8, 5.1 and 20 million rows, 6 to 7 times as fast
  as `cpu` and 1.4 to 1.8 times as fast as `cores`, though partly because `cores` there is
  held back as just said (README, *Speed*). Larger relations,
  and the answer once `cores` scales, come from timed runs on public graphs and fact sets,
  published beside the numbers of the engines people know.
- **The gigalips.** The plan of 1981 asked for 100 M to 1 G logical inferences per second,
  and its evaluators credit a parallel inference machine with about 100 M. Here sixteen
  cores measure 94 M top-down and 23 M bottom-up, and a machine of 128 threads 347 M
  top-down, each task alone on a worker (README, *Speed*). Whether one machine
  reaches 1 G bottom-up is a named measurement of this release: `ext(p)` of recursive
  predicates over public graphs, on the largest NVIDIA GPU at hand and on the cores beside
  it, with an inference counted as the README counts it, a head row that a rule derives
  before the rows already known are removed. The number is published whatever it is, and
  with what it is not: a row derived bottom-up is not a call in a top-down search, which is
  what the 1980s counted.

**Proofs.** The bulk layer: Lemma 7 (`ext(p)` is the least model), Theorem 4 (`@gpu`
changes no result) and Theorem 5 (the pure fragment is sound and complete), first for
positive rules over tables, then restated for stratified rules and for sets given as
arguments.

**Programs that must run.** A points-to analysis on a published set of facts; an
authorization check over groups and resources, with rules that deny, answering requests in
batches; the RDFS closure of a public ontology; which products a vulnerable package
reaches; the triangles of a graph, counted; a chart parser for a left-recursive grammar by
`tabled all`; a reachability service whose facts arrive and change as inputs while its
queries are answered.

## 0.4 — Systems that stay up

*Opens:* services, pipelines, workflows, simulations, the orchestration of tools and
assistants.

**For the specification: failure and capabilities.**

- **Closing channels** (§6, item 2). A channel closes when it can have no sender any more.
  Its receivers then see the end of the stream, or fail, if a sender failed, instead of
  waiting. This is the rule of the line: a stream of KL1 ended with `[]`, and its merger
  closed the output when all the inputs were closed. Links and monitors between single
  tasks can follow as an extension. Closing is the one planned change to the meaning of
  programs that are accepted today.
- **Promises in messages** (§6, item 7), with the mailbox as the owner of a capability in
  transit; together with item 2, as §6 asks.
- **Groups of tasks with a budget and a report channel.** In KL1 a failure did not travel
  along a stream. It was an exception of the *shoen*, the group of goals that was the unit
  of execution control, of exception handling and of resource control. A supervisor needs
  just that, a way to learn of a failure without failing itself: today a task that waits
  for a poisoned future fails with it (R-WAIT-ERR), and closing alone makes receivers fail
  too.
- **Deadlock-freedom** (§6, item 1a) as a check one can ask for. It never changes what is
  accepted.

**The host.**

- A host library in Rust that uses the standard library only: files, TCP, a clock and
  timers, random numbers, arguments. Each is a documented protocol on `Ext` channels, as
  the devices of PIMOS were streams.
- Values as JSON at the boundary, beside the line protocol. Inputs offered whenever a task
  is receiving, and not only when the run is quiescent, as a mode of the line protocol.
- A C interface, so that a host need not be written in Rust. If wanted, a bridge to the
  Model Context Protocol: the `Ext` channels of a program as the tools of an assistant, and
  the tools of an assistant as channels of a program.

**Tools.** Record and replay: a run of the parallel runtime recorded with its schedule and
checked to be an execution of the reference machine, as the tests check every generated
program today. An inspector of tasks and mailboxes. Counters.

**Engines.** The memory of ended tasks, unreachable channels and resolved futures over long
runs, measured first. A run of several days. Fair work stealing, only if a profile shows
the shared run queue as a limit again. The tree of tasks of `examples/` is the first
candidate: on the Linux machine it ran fastest on eight workers and took 355 s of CPU time
on 128 for 3.2 s (`0.1.30`, README, *Speed*); it has not been profiled.

**Proofs.** The process layer: Corollary 1.1, Theorem 2 (progress) and Theorem 3 (single
assignment, no orphaned promise), first for the calculus of v0.9, so that the proof shows
what failure and capabilities in transit change, then with them. That completes §6, item 8.
Theorem 3 is what the *Outlook* rests on: a request whose answer is a future is never
lost. It promises an owner and not an answer, so a deadline still needs a timer.

**Programs that must run.** A key-value server on TCP under a supervisor, with workers
killed by fault injection; a publish and subscribe hub; a pipeline whose slow consumer
holds its producer back; a workflow with a timeout and a compensation. And the four of
*All three at once*: the authorization service, with relationships that change while
requests are answered; the agent of the *Outlook* with a stand-in for the model, which
proposes tool calls: rules and facts decide on them, tasks run the tools under a deadline
and a budget, a tool that fails is compensated, and the recorded trace replays; a program
analysis that serves an editor over a socket; a discrete-event simulation of a logic
circuit whose gates consult tables and rules.

## 0.5 — Closing the language

No new form. What cannot be changed after Beta is decided and written down.

- **Every open issue of §6 is in the language, or is declared a later *conservative*
  extension**: one under which every program accepted before is still accepted and keeps
  its meaning.

  | Issue (§6) | Would it change programs accepted before? | Proposal |
  | --- | --- | --- |
  | 2. Channel failure semantics | Yes: a task that receives from a sender that failed is never served, and the run ends deadlocked; with failure semantics it fails | 0.4, by closing channels; links and monitors later, as an extension |
  | 7. Capability transfer over channels | It weakens Theorem 3(c) unless item 2 comes with it | 0.4, with item 2 |
  | 5. Negation and aggregation | No: new forms | 0.3, for the applications |
  | 6. A fair, complete search strategy | Yes, if `all`, `once` or `if` changed: programs that diverge would answer | Depth-first is fixed as the meaning of the three forms for good; a complete strategy comes after 1.0 as a new form |
  | 1a. Deadlock-freedom by typing | Yes, if it became a condition of acceptance | 0.4, as a check one asks for; a certified fragment after 1.0 |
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
| **Links and monitors** | Supervision of single tasks, where a group is too coarse | An extension of closing channels (§6, item 2) |
| **Answers as a stream, and a complete search** | Provers and planners; enumerations that are slow or without end; predicates run in several directions; the idioms of KL1 that need a variable to travel | A streaming query form (§6, item 11); a complete strategy as a new form, iterative deepening or tabling for every pure predicate (§6, item 6), which makes Theorem 5(c) unconditional; richer modes with partial structures (§6, item 3) |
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

## Standing work

At every change: README, CHANGELOG and the documents in `docs/` move with the code. The
Claude Code skills for application developers (`.claude/skills/`) follow the language, the
command line, the devices and the host interface, and their test keeps every program in
them honest. From 0.2 on, each release adds an evaluation of the skills: an assistant that
has only the skills must write the programs of that release. Speeds are published only from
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
