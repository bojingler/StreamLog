# StreamLog: search, tasks and relations in one checked language

**A technical white paper**

The StreamLog Authors · 2 January 2027 · version 1.0.0-beta.34, specification v0.13.16

*The specification is its author's; an AI model helped to check it for consistency. Another one, Anthropic's Claude, later wrote the code, the proofs and the documents, this paper included, on the author's decisions, and some passages of the specification were taken from its proposals. Section 9 says what follows from that.*

## Abstract

StreamLog is a small concurrent logic language in the line of KL1. Pure predicates search by backtracking, or are computed bottom-up as relations. Procedures run as tasks, talk over
bounded channels, and ask the predicates through a few query forms. The type system checks modes and the linear use of *promises*, the rights to resolve a future. Groups of tasks
contain failures and report how they ended.

The language has a written specification with an operational semantics, five theorems and required test cases. The theorems are proved in Lean 4, for a formalization of the
specification and under hypotheses that we name. **The proofs are about the language, not about its implementation.** The implementation, in Rust, consists of a checker, a reference
machine that follows the rules one by one, a parallel runtime, and a bulk engine for processors and GPUs. Tests connect it with the language.

This paper describes the design, the theorems with their assumptions, the implementation, the ways in which it is held to the language, and the measurements that exist, including those
in which a GPU does not pay. The system is a beta, its first commit is a little over three weeks old, and we know of no users outside the project. Of other engines only Soufflé was run on one of our machines, on seven questions ([results](../public-data/souffle/README.md)).

## 1. Introduction

Some programs must do three things at once. They *decide* by rules that people can read. They *act*: they serve requests, wait, and fail. And they *know*: they hold facts, which change.
Today these parts are mostly written in different systems, say a service in one language that calls a rule engine and a database, and the guarantees of each end at its border.

The Fifth Generation Computer Systems project in Japan [1] set out to cover all three with logic programming. Its kernel language KL1 [3], based on Guarded Horn Clauses [2], ran on its
parallel inference machines and later, compiled to C, on ordinary ones [4]. Later work in the same line added what KL1 lacked. Modes make the flow of data through a concurrent
logic program checkable [5], and AKL and Oz brought search back into concurrent programs by enclosing it [7, 8].

StreamLog takes up this line. From our point of view the project left four things open:

1. KL1 commits to one clause and never backtracks. A search had to be turned into processes, by hand or by a program transformation [55].
2. Little was checked before a program ran. A process could wait for ever for a variable that nobody would bind.
3. The knowledge base was a system beside the language.
4. The machines were built for the language, and not the other way round.

**Contributions.** Little in StreamLog is new by itself, and [credits.md](credits.md) names the work that it rests on. We offer:

- **A language design** that combines encapsulated search, concurrent tasks, linear promises that can travel in messages, groups that report failure as a value, and Datalog with stratified
  negation and aggregates. Each of these exists elsewhere, and some languages join several: Flix has Datalog, channels and structured concurrency [40, 58], and the Verse calculus has the first and all
  answers of a search as expressions [57]. We know of none that has them all.
- **A specification**, v0.13.16, with typing rules, an operational semantics, theorems with proof sketches, and test cases whose verdicts were derived by hand.
- **A mechanization in Lean 4** of the specification's theorems, with a list of what each result assumes and how each rule was read (Section 4). The proofs, the checker and the machines found nine errors
  in the specification, and independent readers a tenth.
- **An implementation** with a reference machine that is slow and literal, and a parallel runtime and a bulk engine that are neither (Section 5).
- **A chain of tests** that holds the second kind to the first (Section 6), with what each link does not show.
- **Measurements** on three machines, with conditions (Section 7).

What the combination is for is the *borders*. A search inside a task leaks nothing but its answers (rule (all), Section 3.1), no other task can influence it (Theorem 5(e)), and an answer that is owed to somebody has an owner wherever it travels, in a task, a message or a group
(Theorem 3(b)). Between separate systems no such statement can be made.

**What this paper does not claim.** The Rust code is not verified. The only comparison on common hardware is with one engine, Soufflé, on seven questions ([results](../public-data/souffle/README.md)). The specification, code, proofs and tests are young, and no outside
expert has reviewed them as far as we know. Section 9 has the full list.

```mermaid
%%{init: {"flowchart": {"wrappingWidth": 420}}}%%
flowchart TB
    spec["<b>Specification</b><br/>rules, theorems, required cases"]
    lean["<b>Lean 4</b><br/>the rules as definitions,<br/>the theorems proved"]
    check["<b>Checker</b> (Rust)"]
    psi["<b>Reference machine</b> (Rust)<br/>one step for each rule"]
    pim["<b>Parallel runtime</b> (Rust)"]
    delta["<b>Bulk engine, devices</b> (Rust)"]
    spec -- "written down again by hand" --> lean
    spec -- "written down again by hand" --> psi
    spec -- "written down again by hand" --> check
    psi -- "runs followed step by step: tests" --> pim
    psi -- "the same answers: tests" --> delta
    lean -. "no proof about the code" .- psi
```

*Figure 1. The parts, and what connects them. No arrow into the code is a proof.*

## 2. The language by example

StreamLog has two concrete syntaxes for one language: a formal one, used in the specification, and one that looks like KL1 and Prolog, used here. Variables begin with a capital letter.

### 2.1 One program

A shop wants to know whether a component may be released. It may not if something that it uses, directly or not, is known to be faulty. One task answers such questions, and another one asks.

```kl1
% events: says!pair("shop",hold({"bignum"})) says!pair("blog",ship) ✓
:- data verdict = ship | hold(set(string)).
:- ext says : ch(pair(string, verdict)).

:- table needs(-string, -string) =
     {("shop", "http"), ("http", "tls"), ("tls", "bignum"), ("blog", "markup")}.
:- table faulty(-string) = {("bignum")}.

% Rules: what a component uses, directly or not, and why it must not ship.
:- pred uses(-string, -string).
uses(X, Y) :- needs(X, Y).
uses(X, Z) :- uses(X, Y), needs(Y, Z).
:- pred reason(-string, -string).
reason(X, F) :- uses(X, F), faulty(F).

% Tasks: a question travels with the promise of its answer.
:- proc desk(+rcv(string ; prom(verdict))).
desk(In) :- on In ? (X ; Answer) then judge(X, Answer), desk(In) else true.
:- proc judge(+string, prom(verdict)).
judge(X, Answer) :-
    Why = @gpu all(F : reason(X, F)),
    if Why == {} then Answer := ship else Answer := hold(Why).
:- proc ask(+snd(string ; prom(verdict))).
ask(Q) :-
    new A : fut(verdict), new B : fut(verdict),
    Q ! ("shop" ; A!), Q ! ("blog" ; B!),
    wait(A, X), says ! pair("shop", X), wait(B, Y), says ! pair("blog", Y).

main :- new Q : ch(string ; prom(verdict), 4), spawn desk(Q⁻), ask(Q⁺).
```

`:- ext` declares a channel to the outside world. In the type `ch(string ; prom(verdict))` the part after the semicolon is a promise that travels with each message.

The first line is a comment that states the expected *trace*: the visible events of a run, here two outputs, and its outcome. `✓` means that every task has ended. `δ` would mean a
deadlock: tasks are left, and none of them can ever move.

**Rules.** `needs` and `faulty` are tables of facts. `uses` and `reason` are *pure predicates* (`pred`). They have no effects, and a search through them can backtrack. A *procedure* (`proc`)
is different: it is deterministic, it acts, and it has no way back.

**Doors between the two.** A procedure reaches a predicate only through a query form. `once p(…)` takes the first answer and fails if there is none. `if p(…) then … else …` tests for one. `S = all(T : p(…))` collects
the set of all answers. The answers are the only thing that leaves a search. This is *encapsulated search*.

**Modes.** Every parameter has a direction. An input (`+`) is a complete value when the call is made. An output (`-`) is complete when the call has succeeded. The checker enforces both.
So a message never contains an unbound variable, and two tasks never share one. This is the largest departure from KL1, where processes communicate through shared variables that are filled bit by bit.

**Tasks, channels, futures.** `spawn` starts a task. `new Q : ch(…, 4)` makes a channel with room for four messages; a sender waits if it is full. A channel has a send end `Q⁺` and a receive end `Q⁻`.
`new A : fut(verdict)` makes a *future*, a place for one later value, together with one *promise* `A!`, the right to provide it.

### 2.2 Promises

A promise is *linear*: on every path on which its holder ends normally, it is used exactly once, by binding the future or by giving the promise away. In the program above it changes hands on the way:

```mermaid
sequenceDiagram
    participant A as ask
    participant Q as mailbox of Q
    participant D as desk
    Note over A: new A<br/>holds A!
    A->>Q: "shop" with A!
    Note over Q: the message holds A!
    Q->>D: "shop" with A!
    Note over D: holds A!, and hands it<br/>to its call of judge
    D-->>A: A! := the verdict
```

*Figure 2. The promise `A!` has one holder at every moment.*

A desk that forgets a case is refused before it runs:

```kl1
% expect-error: every promise is used exactly once on each path
:- ext says : ch(int).
:- proc judge(+int, prom(int)).
judge(X, Answer) :- if X > 0 then Answer := X else true.
main :- new A : fut(int), spawn judge(1, A!), wait(A, V), says ! V.
```

This does not guarantee an answer. A holder may wait or compute for ever. The guarantee is weaker and exact: an unresolved future always has exactly one owner, and if the owner fails, the future is
*poisoned*, so that whoever waits fails too instead of waiting for nobody (Theorem 3).

**Ends of streams.** Nobody closes a channel by hand. It is *closed* when no task can reach a send end any more, and *abandoned* when no task can reach a receive end. In the program, `ask` ends and
with it the last send end; then `on In ? … then … else` takes its `else`, and the desk ends as well. A send to an abandoned channel fails. A promise in a message that nobody will read is poisoned.

### 2.3 Failure and groups

A task fails when a step has no way on, for example when `once` finds no answer. Outside a group that is an error of the run, `err(e)`. A *group* contains it:

```kl1
% events: caught(fail) log!retried(0) log!result(50) ✓
:- data line = result(int) | retried(int).
:- ext log : ch(line).

:- proc work(+int, prom(int)).
work(N, Result) :- Result := 100 div N.

:- proc supervise(+int).
supervise(N) :-
    new R : fut(int), new W : fut(std::outcome),
    group W! work(N, R!),
    wait(W, How), settle(How, N, R).

:- proc settle(+std::outcome, +int, +fut(int)).
settle(std::done, _, R) :- wait(R, V), log ! result(V).
settle(std::failed(_), N, _) :- log ! retried(N), supervise(N + 2).

main :- supervise(0).
```

`group W! work(…)` runs the call, and every task that it creates, as members of a new group. If a member fails, the others are removed, and their promises are poisoned. When the last member has gone, `W` receives
`std::done` or `std::failed(e)`. Failure is then a value, and the supervisor decides what to do. The idea is that of the *shoen* in KL1 [3] and of supervisors in Erlang [18], without the means to stop a group from outside or to give it
a budget.

### 2.4 Two ways to collect all answers

`uses` above calls itself first. A depth-first search for `uses("shop", Y)` finds three answers and then runs for ever, as in Prolog. This is not a fault of the implementation: depth-first search in the order of the
clauses is the *meaning* of `all`, `once` and `if`.

`tabled all` means something else: the least set of rows that satisfies the rules, computed from the facts up. It always ends. It is defined for *relational* predicates only, which the specification calls
*GPU-eligible*. Their outputs are columns of constants; their only inputs are sets of rows. Their clauses combine rows, compare, negate, count, sum and compute, but create no new value inside a recursion. A predicate that takes a list
apart is not relational. If one is used with `tabled all`, the checker refuses the program and names the condition that is missed.

`@gpu all` means exactly the same as `tabled all`. The word only says that the query may be sent to a device, in a batch with others. No GPU is needed, and without a device named on the command line the processor
does the work.

Negation (`not p(X)`) and the aggregates `count`, `sum`, `min` and `max` must be *stratified*: no predicate may depend on itself through them. So a shortest path cannot be written as a minimum
inside a recursion.

### 2.5 Knowledge that changes

Tasks share no store of facts. A relation that changes is a set value. A task holds it, replaces it, and passes it to its queries:

```kl1
% events: ans!{"bignum"} ans!{} ✓
:- ext ans : ch(set(string)).
:- pred link(+set(pair(string, string)), -string, -string).
link(E, X, Y) :- member(pair(X, Y), E).
:- pred reach(+set(pair(string, string)), -string, -string).
reach(E, X, Y) :- link(E, X, Y).
reach(E, X, Z) :- reach(E, X, Y), link(E, Y, Z).
main :-
    E = {pair("http", "bignum")},
    A = @gpu all(Y : reach(E, "http", Y)), ans ! A,
    once set::diff(E, {pair("http", "bignum")}, F),
    B = @gpu all(Y : reach(F, "http", Y)), ans ! B.
```

An answer always belongs to the set that was asked about, so no question of snapshots or isolation arises. The price is that the engine must notice by itself when two sets differ little (Section 5.3).

### 2.6 Asking why

`streamlog explain` shows why a row holds. For the first program:

```text
$ streamlog explain desk.kl1 'reason("shop", F)'
F = "bignum"
reason("shop", "bignum")            clause 1 of reason, desk.kl1:14
├─ uses("shop", "bignum")           clause 2 of uses, desk.kl1:12
│  ├─ uses("shop", "tls")           clause 2 of uses, desk.kl1:12
│  │  ├─ uses("shop", "http")       clause 1 of uses, desk.kl1:11
│  │  │  └─ needs("shop", "http")   table needs, desk.kl1:5
│  │  └─ needs("http", "tls")       table needs, desk.kl1:5
│  └─ needs("tls", "bignum")        table needs, desk.kl1:5
└─ faulty("bignum")                 table faulty, desk.kl1:7
```

The derivation is one of least depth; another one may have fewer atoms. `explain` works for relational predicates and comparisons only, and needs no GPU. For a predicate over lists it says why it cannot answer.

## 3. Semantics in outline

This section gives the shape of the [specification](../spec/foundation_specification.md). A sign such as §3.4 refers to it.

### 3.1 Typing

Four contexts carry the design. `Γ` gives each variable a type and says whether it is known to be ground (`τᵍ`) or not (`τᵘ`). `Δ` types channels and futures. `Π` is the linear context of promises. `O` is the set
of outputs that still have to become ground. There is a judgment for queries, `Γ;Δ ⊢q p(ū) ⇒ Γ₁`, where `Γ₁` is what is known if the query succeeds, one for pure goals, and one for processes, `O;Γ;Δ;Π ⊢ P`. In the rules, `0` is a process that has ended, and
`A . P` does `A` and goes on as `P`. `gr_Γ(t)` says that every variable of `t` is ground in `Γ`, and `Γ ⊕ g(d)` marks the variables of `d` as ground. Three of the rules for processes (§2.5):

```text
O ⊆ {x | Γ(x) = τᵍ}            Γ;Δ ⊢ t : τ    gr_Γ(t)    O;Γ;Δ;Π ⊢ P
─────────────────── (end)      ────────────────────────────────────── (bind)
O;Γ;Δ;∅ ⊢ 0                    O;Γ;Δ;Π, w:prom(τ) ⊢ (w := t) . P

Γ;Δ ⊢q p(ū) ⇒ Γ₁    Γ₁;Δ ⊢ t : τ    gr_Γ₁(t)    Γ;Δ ⊢ d : set(τ)    O;Γ ⊕ g(d);Δ;Π ⊢ P
──────────────────────────────────────────────────────────────────────────────────────── (all)
O;Γ;Δ;Π ⊢ (d = all(t : p(ū))) . P
```

(end) says that a process may stop only when it holds no promise and all its outputs are ground. (bind) uses a promise up. The comma in `Π, w` is a disjoint union, so a promise cannot be copied. No rule drops one, and (end) wants `Π` empty, so it cannot be
forgotten either.
(all) encloses the search: the template `t` is typed with what an answer knows (`Γ₁`), but the continuation `P` only with what was known before, plus the collected set `d`.

### 3.2 States and steps

A state `⟨Φ, M, T⟩` consists of a store of futures, the mailboxes, and a finite set of tasks, together with the groups. A task is a process with a status: running, searching, or suspended on a future or a channel. A search
status holds the stack of open branches, so a search is a sequence of small steps of its task, and other tasks go on meanwhile. Negation and aggregates are an exception in this picture: their rules (S-NOT, S-AGG, §3.4) speak of
the *whole* search for another query. If that one never ends, the rule steps to the same stack again, for ever. So a negation that cannot be decided makes its search run without result, and never gives a wrong answer. A handful of rules carries the design:

- **R-QUERY, R-SEARCH** start and advance a search. These steps change nothing but the status of the task.
- **R-TAB-ALL, R-GPU-ALL** answer a bulk query in one step from `ext(p)`, the least fixpoint of the rules of `p` (§3.6). The two rules are identical but for the keyword.
- **R-SEND, R-RECV** move a message, and the promises in it, into and out of a mailbox.
- **R-ERROR** removes a failed task, poisons the futures that it owns, and marks the channels on which it could have sent. A reader gets the messages that were sent before, and the error at the end of the stream.
- **R-WAKE** resumes a suspended task when its condition holds, or when it can never hold any more.
- **R-KILL** removes a member of a failed group.

After every rule the state *settles*: groups without members end, and messages that nobody can read are dropped, their promises poisoned. Whether a channel is closed or abandoned is read off the names that tasks can reach. A
state in which nothing can move halts with the label `✓` or `δ`. A state in which only an input is possible *waits*; that is no outcome.

*Fairness* (§3.7) asks that a task that can run is run at some time, and that a suspended one whose condition holds again and again is woken at some time. It does not promise that a woken receiver gets a message, since a competitor may
take it first.

### 3.3 The theorems

A state is *well-typed*, `Δ ⊢ S`, if its stores and tasks are, if every search status is one that the reference traversal reaches, if the promises held by tasks, messages and groups are exactly those of the unresolved futures, each held once, and
if the state is settled (§4.1). Table 1 states the results informally. All are about well-formed, well-typed programs. The *reference traversal* of a query is its depth-first search, taken by itself. A *trace* is the sequence of what can be seen from outside: inputs, outputs, errors, and the end. Two programs are
*weakly bisimilar* if an observer who sees only that cannot tell them apart, whatever they do step by step.

| Result | It says | It does not say |
| --- | --- | --- |
| **Theorem 1**, preservation | A step of a well-typed state leads to a well-typed state, or halts | |
| **Corollary 1.1** | If a procedure call returns, its outputs are complete values of their types | that a call returns |
| **Theorem 2**, progress | In a well-typed state, a task that is running or searching has a step. So in a deadlock every task is suspended | that the step makes progress: a search held up by a negation whose own search never ends steps to itself. Nor that the environment sends the input that a task waits for, or that the program is free of deadlock |
| **Theorem 3**, promises | (a) No future is bound twice. (b) Every unresolved future has exactly one owner: a task, a message that can still be received, or a group with a member. (c) In a fair run, whoever waits on a future for ever waits on one that has such an owner at every moment | that the owner ever resolves it |
| **Theorem 4**, bulk queries | (a) `@gpu all` and `tabled all` have the same transitions. (b) For a relational predicate, if the search of an `all` ends, `all` and `tabled all` are weakly bisimilar, so they have the same traces. (c) If it does not end, `all` never answers, and its traces are among those of `tabled all` | anything about a device |
| **Theorem 5**, search | (a) Every answer is in the model of the rules. (b) Every atom of the model that matches the query is an answer somewhere in the search tree, unless the tree contains a negation or aggregate whose own search never ends. (c) Depth-first search yields exactly the answers to the left of the leftmost infinite branch. (d) The query forms consume that sequence. (e) Other tasks do not influence a search. (f) Neither do names that exist elsewhere | that `all` finds every answer of an infinite tree |
| **Lemma 7** | `ext(p)` is finite, is reached after finitely many rounds, and agrees with the model | |
| **Lemma 11** | A channel that is closed or abandoned stays so | |

*Table 1. The main results. The "model" is the perfect model of a stratified program [21, 22]; without negation and aggregates it is the least model [20].*

Theorem 4(a) holds by construction, since the two rules were written to coincide. Its use is to fix what an implementation owes. That a device computes `ext(p)` is an obligation on the implementation, and it is tested, not proved.

## 4. The mechanization

### 4.1 What is there

The [development](../proofs/README.md) is written in Lean 4 [49], version 4.36.0, with Lean's core and standard library only. It has 130 files and some 66,000 lines, as of 1 January 2027. In the build of that day a scan over all 11,231
constants, 5,633 of them theorems, auxiliary ones included, found no `sorry` and no axiom but the three standard ones of Lean (`propext`, `Classical.choice`, `Quot.sound`).

Theorems 1 to 5 and Corollary 1.1 are proved for the language of v0.13, with channel ends, promises in messages and groups. They rest on one structure of hypotheses, `Program.Standing13`; most of them need only
a part of it. The structure says what the specification presupposes: the declarations are well-formed, the clauses are well-typed as written, negation is stratified, the order on values is a strict total order,
the built-ins satisfy four conditions, and what is declared relational has the form that §3.6 asks for. It assumes nothing about reachable states or about the results of searches. One concrete program, with recursion, an aggregate and a procedure, is shown to satisfy all
of it, so the hypotheses do not contradict each other.

A part of the development can be run. The order of values, the 34 built-ins, unification, the search with negation and aggregates, `ext(p)` by rounds, and the steps of a state are functions, each with a proof that it does what the specification defines. They make up a **checker of runs**: if it accepts a recorded run, the specification allows the trace that the run showed
(`trace_checked`). This holds for every rule and for every well-typed program under the same hypotheses, and a type checker that is proven right, too, says of a program whether it meets them (`Written.checked`). What the checker accepts, and what it does not show, is in Section 6.

### 4.2 How to read the proofs

A mechanized theorem is about its definitions. These were written from the text by hand, and a reader should know the following choices.

- **Syntax is raw.** Variables are numbers and binders have names. Where the text says "rename if necessary", a Lean statement has a premise on freshness. Theorem 2 is stated up to renaming of the binders of new channels
  and futures; without that it is false, and the development contains the counterexample.
- **Built-ins and aggregate functions are parameters.** Of `count`, `sum`, `min` and `max` it is assumed that their values are typed, that they depend only on the set, and that `min` and `max` are elements of it. The results hold for every table of built-in predicates that meets the conditions of §1.8. That the
  complete table of the language meets them is proved, since 1 January 2027.
- **Eligibility goes one way.** The theorems on bulk queries assume that what is declared relational has the right form. They do not say that the checker decides this correctly.
- **The instance of a call is recorded at the call.** The specification leaves it to the typing of a state.

### 4.3 What is not covered

- **Any of the Rust code**: checker, machines, engine, devices. That includes the translation of the concrete syntax, with its operators, patterns and clause sets, into the core language of the theorems. The examples of this paper are written in the concrete syntax.
- That the program which reads a program and its run for the checker of runs reads them rightly.
- The second half of the lifting argument for Corollary 1.1 (L2: two ways of tracking one call differ by a renaming). The corollary does not need it.
- The rule by which the checker rejects a call whose type instance is not determined (§2.7), and the well-formedness of written types, but for one case.
- That every finite program has a numbering of its recursive groups, as the hypothesis on relational predicates asks. It is standard, but it is assumed.

### 4.4 What proofs and machines found

Twelve errors of the specification are [on record](../spec/ERRATA.md). All were corrected by its author. Five of them (E1, E7, E8, E9, E10) made a lemma or theorem false as it was written. The others were a missing premise, wrong or inconsistent test cases, and a disagreement between two sections.

| Found by | Errata | Example |
| --- | --- | --- |
| Lean proofs | E1, E7, E8, E9 | E9: the text said that a diverging `all` keeps the program from halting for ever. In a group, another member may fail, and the task is removed |
| Writing the checker, and its cases | E2, E3, E4 | E2: the rule for aggregates admitted a counted variable that the atom does not bind, so the set to be counted could be infinite |
| Reference machine | E5 | A test fixture declared a reserved name |
| Parallel runtime | E6 | Two sections disagreed on a send to an abandoned channel |
| A reference machine, written from the specification alone | E11, E12 | Two places of §3 did not know yet what v0.13 had added: the task of a group among the used identities, and an example that said that channels cannot be closed |
| Three type checkers, written from the specification alone | E10 | The call of a group was missing among the uses of a procedure, so that by the letter a program could have infinitely many instances. The lemma that excludes this is proved in Lean, where the uses are given as data; the gap was in the step before |

*Table 2. Errata by the tool that found them.*

The proofs had an error of their own kind. From release 0.4.0 on we said that progress (Theorem 2) was proved for the language of v0.13. One hypothesis, that clause variants exist, asked for variants at types that the language excludes.
It contradicted the other hypotheses for every program with a procedure, so the theorem said nothing about such programs. We found this when we derived all results from one structure, corrected the claim in 1.0.0-beta.1, and proved the theorem without that premise.
The lesson is an old one: a theorem without `sorry` can still be empty, and a witness for the hypotheses belongs beside it.

## 5. The implementation

The implementation has fourteen Rust crates with some 123,000 lines, a quarter of them in test directories. It uses no external crate, except for the model checker loom in the tests of the wake protocol; the GPU interfaces are loaded from the system at run time. The machines are named after those of the Fifth Generation project: PSI, PIM and Delta.

### 5.1 Checker and reference machine

The **checker** implements the judgments of Section 3. It infers the linear context: it computes which promises a process uses and compares the branches. That this agrees with the declarative rules is argued in the source, not proved. Operators, list notation, patterns and clause sets are
translated into the core language, and the result is checked again by the core rules. For a clause set of a procedure it verifies that the clauses cover every value and that each can apply.

The **reference machine** (PSI) has one arm of code for each rule. After every transition it checks that the new state is well-typed in the sense of Theorem 1, including the equation between promises and unresolved futures. For a search it carries
the configuration of the reference traversal along as a witness and compares with that. On top of it lies an explorer that runs a program under *every* interleaving. States that differ only in the names of tasks, channels and
variables count as one, so many loops close. Runs without end are reported only if they are fair. For the classic race of a message between two receivers, one of which passes it on, the explorer finds both outcomes, with a shortest way to the deadlock. (In the formal
syntax `νc:int, 1` makes a channel with one place, `c⟨0⟩` sends, `c(_)` receives, and `|` runs two processes side by side.)

```sl
% events: ✓
% events: δ
main = (νc:int, 1) ( c⟨0⟩ . 0 | ( c(_) . c⟨0⟩ . 0 | c(_) . 0 ) )
```

Exploration is for programs with few states. The command `streamlog test` explores up to 5,000 by default, and rare deadlocks are excluded only if it reports that every run was explored. A server that starts a task for each
request has infinitely many states.

### 5.2 The parallel runtime

The runtime (PIM) compiles clauses once and runs tasks on a fixed number of worker threads. Where the specification substitutes eagerly, a task here has a store of cells and a trail.

**Scheduling.** Each worker has its own queue and takes the newest task next, since that one's data is in its cache. An idle worker takes the older half of another one's tasks, a form of work stealing [47]. Newest-first alone would be
unfair, so a worker takes its oldest task every 64 turns, serves tasks that have used up their turn from a first-in first-out queue, and visits the queues of others now and then. A task gives up its worker at bounded intervals, within a search too.

**Waking.** A lost wake-up is the classic error of such a runtime. The contract in §5 asks for two atomic steps, and each resource has one lock for both. A task that is about to wait checks the condition and enters the wait queue under the lock.
An operation that makes the condition true takes a waiter out under the same lock. A deadlock is detected by counting: when the number of active tasks reaches zero and no task waits for input, none can move again. Then the run
ends, and the report names every task and what it waits for. **Tasks that wait for each other while others go on are not reported.** An inspector shows them on request.

**Closing.** Closed and abandoned are defined by reachability. The runtime keeps books of the names that each task, message and resolved future holds, under one lock. The books never show a name as unreachable too early. They may show it late,
but only by steps that nobody outside the task can see. Programs that use neither channel ends nor promises in messages keep no books.

**Reclaiming.** Futures and channels that no task can reach are freed. When their number has doubled, the workers stop at safe points and one of them marks what is reachable. It counts the tasks that it has seen. If one is missing, it frees nothing.

**Search.** The engine for pure predicates is a register machine inspired by Warren's [44]. It keeps no choice point where the first equations or tests of the clauses already decide. Unification has an exact occurs check, which skips terms that are known to be ground.

**Or-parallel search.** When workers are idle, a long search hands over the untried alternatives of its *oldest* choice point, an idea of the or-parallel Prologs [45, 46]. `all` waits for every part and forms a set. For `once` and `if` the
parts are ordered as depth-first search would visit them, and an answer counts only when every part to its left is exhausted. So the answer is the same with any number of workers. That is a requirement of the language, and it is tested, not proved.

### 5.3 The bulk engine

The bulk engine (Delta) computes the relations of `tabled all` and `@gpu all`. A relation without set arguments, as `uses` in Section 2.1, is computed once and whole when the program is loaded, and both forms then look rows up in it. A relation
over a set that a task holds, as `reach` in Section 2.5, is computed when it is asked for.

**Codes.** A device sees only 32-bit numbers. The constants of a relation are sorted by the canonical order of the language, and the rank of a constant is its code. So comparing codes compares values. A column of
integers holds the numbers themselves, shifted; if a number does not fit, the processor computes the relation from terms instead. A relation is a table of columns with its rows in ascending order.

**Batches.** Queries that wait at the same time are evaluated together. A batch is sent off when it is full, when its oldest query has waited for a set time, or when no other task can run. An answer takes effect only when its task takes its step, so a program cannot observe how queries were
grouped. The test cases run each group of queries both in one batch and separately.

**Evaluation.** Relations are computed component by component of the dependency graph and, within a component, *semi-naively* [25]: each round joins only the rows that the round before has added. The engine starts with joins of sorted tables. A join is a good way if most rows are derived once or twice. If a row is derived
hundreds of times, joins hold all these copies at once. So there are four other ways (Figure 3).

```mermaid
%%{init: {"flowchart": {"wrappingWidth": 420}}}%%
flowchart TB
    start["a component of relations, first round by joins"]
    few(["fewer than 64 constants?"])
    keep(["does the recursion pass one argument on?"])
    dense(["closure or same generation, up to 65,536 constants?"])
    lost(["do the joins take too long for their new rows, or lack memory?"])
    chain(["two arguments, and every clause a chain?"])
    J["<b>joins</b>, on the device"]
    V["<b>value by value</b><br/>one search for each value"]
    M["<b>bit matrices</b><br/>products, on the device<br/>or the processor"]
    R["<b>row by row</b><br/>lists and marks"]
    I["<b>by indices</b><br/>look-ups and a set of rows"]
    start --> few
    few -- yes --> J
    few -- no --> dense
    dense -- "yes, once that is less work" --> M
    dense -- no --> keep
    keep -- "yes, and a sample or<br/>the size favours it" --> V
    keep -- no --> lost
    lost -- no --> J
    lost -- yes --> chain
    chain -- yes --> R
    chain -- no --> I
```

*Figure 3. How a recursion is evaluated, simplified. Value by value also competes with matrices where both apply. Value by value, row by row and by indices run on the processor, whatever the device.*

- **Bit matrices** serve closures and "same generation" questions over 64 to 65,536 constants. The step from joins to matrices is chosen by counts.
- **Value by value** serves recursions that pass one argument on unchanged. RecStep computes closures in a similar way, each start by itself with a set of bits [30]. A sample decides, or the number of constants.
- **Row by row** serves predicates with two arguments whose clauses are chains of atoms, as in some points-to analyses. New rows are put together with marks, as in Gustavson's method for sparse matrices [48].
- **By indices** serves other recursions over up to four arguments, without aggregates in the clause. Each new row looks up the other atoms, and a row that is there already is dropped at once. Soufflé evaluates in a similar way, with B-trees [28, 29].
- **Clauses without recursion** go by indices only if a join would exceed a million pairs and eight for each row read, and a sample finds that rows are derived four times or more on average. A computed value is looked up in a table of all results, if that is small (since 1.0.0-beta.21).

Whether the joins "take too long" is decided by the clock, so the round in which the engine changes its way may differ from run to run. The rows, the rounds and the count of inferences may not, and the tests compare them. There is no optimizer for joins: atoms are joined in the order in which they are written.

**Only what is asked for, and only what has changed.** For a relation over a set that a task holds, `@gpu all` with a constant computes only the rows for that constant where the recursion has one of a few forms, in the spirit of magic sets [26, 27]. If several sets in a row differ by few elements, the engine
corrects the last result instead of computing a new one. It counts derivations without recursion, and deletes and rederives with it [37, 38]; closures have a form of their own. All this runs on the processor, for closures on several threads. In the version described here `tabled all` does neither for such
a relation and computes it whole, on one thread, for each new set. Since 1.0.0-beta.21 it takes the same way as `@gpu all` if the sets have 16 elements or more. Theorem 4(a) is what permits that.

### 5.4 Devices

A device implements a [contract](implementation/device-contract.md) of relational primitives on buffers of numbers: select, scan, sort, join, merge, difference, group, compute, multiply bit matrices, and some more. Four obligations hold.
Each result is the same as that of the plain sequential device `cpu`, bit for bit. No result depends on what else is in the batch. A failure is reported, never hidden, and the batch is then computed on `cpu`. And a device has a name, which the record of a
batch carries.

There is one source text of GPU kernels, in a small subset of C that Metal, OpenCL and CUDA all accept. No kernel uses floating point or atomic operations. The default device, `cores`, uses all processor cores with algorithms of its own. A composite device, `xpu`, places
work where it was cheapest so far. On Apple silicon the products of bit matrices can run on the Neural Engine. The devices have passed the conformance procedure on an Apple M4 Max, an NVIDIA RTX 4090 under Linux and two RTX 5090 under Windows. For the current version the changelog names an M3 Ultra and the RTX 4090.

### 5.5 The border to the outside

A program meets its host only at declared channels, one event for each line of text or JSON. A library module turns the clock, timers, random numbers, files and TCP into messages on such channels. On the command line, files, TCP and environment variables need a grant for each run; the clock,
timers, random numbers and arguments do not. A crate for hosts in Rust, `streamlog-host`, runs programs and queries inside another program, and there every service needs a grant. `explain`, recording and replay are commands and not part of that crate.

## 6. How the implementation is held to the language

No proof reaches the code. Instead there is a chain, in which each part is compared with a simpler one.

| Method | What is compared | Its limits |
| --- | --- | --- |
| **Required cases** | 388 cases on the runtime and each device, 378 on the reference machine: the examples and cases of the specification, with verdicts and traces derived by hand, and cases of our own | They show the cases that somebody thought of |
| **State validation** | On the reference machine, `Δ ⊢ S` after every transition, for cases and generated programs. The validator itself is tested with states that it must reject | Validator and machine were written from the same reading |
| **Exhaustive exploration** | Every interleaving of the concurrent cases and of small programs | Small programs only |
| **Runs as executions** | Generated well-typed programs run on the parallel runtime; the reference machine must find an execution with the same events and end | Programs that the generators do not make; schedules that did not occur |
| **Record and replay** | Any program can be recorded and followed by the reference machine step by step | Slow; for small runs |
| **A proven checker of runs** | Recorded runs of both machines. Functions in Lean that are proved to take only steps of the rules compute each run anew. They accepted all of 5,132 runs of programs that are proven to be well-typed, 2,464 of them of the parallel runtime. For small programs they name *all* traces, and the explorer of the reference machine found the same ones in 6,607 different programs | Only runs that somebody checks, and programs with few states; ten programs with large relations are left out. And a proof that what is accepted is allowed cannot show that the definition of "allowed" allows too much |
| **A proven type checker** | It judges the programs that the checker in Rust accepts, and found every one of 18,648 different ones well-typed, so the theorems speak of them | It may refuse a well-typed program, so it does not show that the checker in Rust refuses only what it should |
| **Model checking** of the wake protocol, halting, closing, reclaiming and or-parallel hand-over, with loom [54] | The runtime's own code, 28 tests with tiny programs, mostly on two workers | Interleavings with a bounded number of preemptions [53], three in most tests and fewer in some; and loom itself does not cover every behaviour that the memory model of C11 allows |
| **Differential tests of relations** | Random rules on every way of evaluation, against the definition of the least model on small inputs and against the joins | Random rules are not real analyses |
| **Device checks** | Every primitive against `cpu`, bit for bit | Only hardware that we have |
| **Fuzzing** | Random edits of programs must be refused with a message, or run correctly on both machines | Programs that are far from those it starts with |
| **Compatibility corpus** | 588 accepted programs with their traces; later versions must accept each and show no other trace. For 557 every trace is recorded | What no program of the corpus uses |

*Table 3. The chain of tests.*

**Do the tests find faults?** We put faults into the code on purpose and see whether a test fails. Early on this showed that the cases of the specification alone were too weak: a runtime that woke only one waiter of a future, or delivered messages in the wrong order,
passed them all. Cases C1 to C12 were added for that. For recent versions the changelog reports 77 of 77 faults found (1.0.0-beta.16), 35 of 36 (beta.10) and 13 of 13 (beta.19), each time in the code that was new in that version; in beta.10 that was the host crate and the command line. These numbers should not be over-read. Whoever plants the faults also wrote the tests.

**What escaped.** Released versions had errors that all of this had missed. The changelog has them all; these weigh most. From 0.3.0 to 1.0.0-beta.13, `@gpu all` and `tabled all` could *miss rows* if a rule named a number beyond 32 bits as the result of a computation or a sum. The releases 0.4.0, 0.4.7 and 0.4.10 could report a deadlock that the
program did not have, if a group failed. Releases 0.3.0, 0.4.0 and 0.4.7 crashed if a predicate took a set of lists or trees. Version 1.0.0-beta.3 could lose the end of a text sent over TCP. **The explorer itself was wrong**, twice: up to version 0.4.20, and for another reason from 0.4.0 to 1.0.0-beta.25, it could leave traces out and still
say that every run was explored. And from 0.3.0 to 1.0.0-beta.11 the workspace server `streamlog mcp` read tables from outside the directory to which it is confined. The first of these errors is exactly what Theorem 4(b) and Lemma 7 exclude for the language, while 4(a), that the two forms agree, held all the time.
It shows how far a theorem about the language is from one about the code.

**The proofs had errors of their own.** Up to 1.0.0-beta.28 the definition in Lean of a variant of a clause let a renaming exchange two channels of the environment of one type. So a procedure that sends on the one could also be taken as sending on the other, and the theorems about runs spoke of more traces than the specification allows. No program behaved
differently. It came out in a proof of the other direction, that a task has only one step up to names. A second one, in the theorem on the checker of runs, came out a few hours later: it let a program end in a deadlock if two tasks wrote the names of their new channels alike. The checker accepted no such end. All theorems hold with the right definitions.

**A promise over time.** The specification was closed on 24 December 2026 and reopened on 1 January 2027 to correct E10; the promise does not depend on that. A program that is accepted stays accepted and keeps its meaning, with one exception: a program that was accepted by mistake, against the specification. Version 1.0.0 is to follow six months after the language was first used by somebody outside the project, if the last six months brought no erratum and no change of meaning. That day has not come yet.

## 7. Evaluation

All numbers are from [measurements.md](performance/measurements.md) and the [changelog](../CHANGELOG.md), which have more of them. They were taken in release builds on machines that did nothing else (but for the run of 72 hours in Section 7.5), and are medians of three or five runs, or means of two such medians. *M4 Max* is an Apple M4 Max with 16 cores. *Linux* is an AMD Threadripper PRO 9985WX with 64 cores and 128 threads and an NVIDIA RTX 4090. A third
machine, under Windows with two RTX 5090, is in the source. Dates and versions stand with each table.

### 7.1 Two questions on public graphs

Papers on Datalog engines often ask which node reaches which, and which two nodes are of the same generation.

| Question, graph | Rows of the answer | M4 Max | Linux | GPUlog, H100 | Soufflé, 32 cores |
| --- | ---: | ---: | ---: | ---: | ---: |
| Reach, `p2p-Gnutella31` | 884,179,859 | 0.53 / 1.74 | 0.34 / 1.18 | 5.58 | 96.82 |
| Reach, `fe_body` | 156,120,489 | 0.15 / 0.40 | 0.07 / 0.29 | 3.76 | 23.40 |
| Same gen., `fe_body` | 408,399,724 | 0.82 / 1.40 | 0.68 / 1.12 | 5.05 | 74.26 |
| Same gen., `fe_sphere` | 205,797,714 | 0.31 / 0.68 | 0.29 / 0.54 | 2.36 | 48.12 |
| Same gen., `loc-Brightkite` | 92,386,346 | 1.15 / 1.35 | 0.93 / 1.11 | 3.42 | 48.18 |
| Same gen., `CA-HepTh` | 74,609,340 | 0.04 / 0.19 | 0.09 / 0.21 | 2.79 | 20.12 |
| Same gen., `ego-Facebook` | 15,015,116 | 0.11 / 0.14 | 0.12 / 0.17 | 1.23 | 17.01 |

*Table 4. Seconds: computation / whole program from start to answer, on the processor (`cores`), 1.0.0-beta.5, 25 December 2026. Under Linux `loc-Brightkite` takes 0.41 / 0.58 since 1.0.0-beta.10. The last two columns are not ours; the paper on GPUlog [31] reports them.*

GPUlog is not the fastest published engine here: SRDatalog [32] reports 3.23 s for the same generation of `fe_body` and 1.04 s for that of `fe_sphere`, on an NVIDIA RTX 6000 Ada.

**This is no race on equal terms, and it does not show that StreamLog is a faster Datalog engine.** The machines differ. We did not run the other engines on these graphs, and we found no statement in that paper on whether loading is included. Above all the methods differ. Those engines join tables. Here the same
generation is computed as products of bit matrices, and reachability so or value by value. The graphs were chosen because their nodes, at most 65,536, fit such matrices. Bit matrices for exactly these two questions were used by RecStep before [30]. On rules with many joins, as program analysis has them, for which Soufflé, GPUlog, SRDatalog [32] and FlowLog
[33] are built, there is a [comparison](../public-data/souffle/README.md) with Soufflé on one machine: StreamLog took 1.76 to 2.68 s for three points-to analyses and a medical ontology, and Soufflé 2.5 took 6.63 to 25.22 s. SRDatalog reports 0.73, 0.96 and 0.28 s for
three of these four on a GPU, without loading the facts, and is ahead there.

### 7.2 Rows that are derived many times

These programs compare two versions of StreamLog: before and after clauses without recursion could go by indices. "Ways" counts each row once for every way in which it is derived.

| Program | Ways | Rows | beta.16 | beta.19 |
| --- | ---: | ---: | ---: | ---: |
| who shares a label: 3,000 nodes, 200 labels | 279 million | 9.0 million | 1.53 s, 18,174 MiB | 0.63 s, 836 MiB |
| the same with 1,000 labels | 82 million | 9.0 million | 0.50 s, 5,719 MiB | 0.33 s, 845 MiB |
| the same with 100,000 nodes and labels | 11 million | 10.1 million | 0.27 s, 1,223 MiB | 0.29 s, 1,235 MiB |
| all pairs two links apart, a million links | 10 million | 10.0 million | 0.26 s, 1,134 MiB | 0.28 s, 1,151 MiB |

*Table 5. From start to exit, M4 Max, 31 December 2026.*

In the first two programs rows are derived often, and the joins had to hold every way at once. In the last two they are not. There the engine stays with joins, and the sample that tells it so costs 0.02 s. A points-to analysis after Andersen [35], with fields, over a made-up program, two million rows that are derived some hundred times each, took 2.07 s and 12,928 MiB before 1.0.0-beta.18 and
0.13 s and 173 MiB with it. That is the most favourable of the cases that we timed. With a million variables whose objects are rarely shared it went from 0.52 to 0.36 s and from 722 to 906 MiB, and with four million from 2.07 to 1.45 s and from 2,862 to 3,757 MiB: indices take *more* memory than joins where rows are rarely found twice. The programs behind these
analyses are synthetic.

### 7.3 Where a GPU pays

Seldom, on these machines. At the transitive closures that we timed, no GPU was ahead of the processor beside it by more than three thousandths of a second. A GPU was ahead in three cases: at one public graph, `ego-Facebook`, by 4 to 30 %; for batches of queries, on the NVIDIA cards at all three sizes that we timed (0.8 to 20 million rows, by 13 to 35 %), and by 7 % on the M4 Max against 20 million; and at joins over a dense relation, where an
RTX 5090 was 1.3 to 2.4 times as fast as the cores, and the GPU of the M4 Max 1.8 times at 1,024 constants and no faster at 4,096. In that last case the bit matrices are 20 to 170 times as fast as the joins of either. A recursion with three columns that only the joins took, with 19.8 million rows, needed 1.1 s on the cores of the M4 Max and 2.2 s on its GPU (1.0.0-beta.14). On a machine that was not quiet, the RTX 4090 was ahead of the 128 threads beside it at such a recursion from about 10 million rows on. So the default device is the processor. What the GPU path shows today is that the results agree, not that it is faster. We have not tried the rules with many joins for which others report large gains on a GPU.

### 7.4 Search and tasks

| What | M4 Max | Linux |
| --- | ---: | ---: |
| Naive reverse, one worker, inferences a second | 92 million | 65 million |
| The same, one task for each thread | 1.04 billion on 16 | 3.39 billion on 128 |
| 12 queens, all 14,200 solutions, 1 worker → best | 1.222 → 0.118 s on 16 | 1.599 → 0.078 s on 64 |
| A token passed a million times round 10,000 tasks, 1 worker → all | 0.277 → 0.296 s | 0.451 → 0.567 s |
| A tree of 999,999 tasks, 1 worker → best | 0.343 → 0.106 s on 16 | 0.641 → 0.223 s on 64 |

*Table 6. 1.0.0-beta.7, 25 December 2026; ring and tree on the M4 Max 1.0.0-beta.14, 30 December. Times are for the whole command. A second run of the second row made 999 million on the M4 Max.*

For scale: SICStus Prolog [publishes](https://sicstus.sics.se/performance.html) 303 million inferences a second for naive reverse on one core of an older Intel i7-4790, more than three times our figure. That is SICStus 4.6.0 with its just-in-time compiler to machine code; our engine interprets. The ring shows the opposite of a gain: only one task can run at a time, and more workers make it slower. We have not compared the
runtime with those of Erlang or Go.

### 7.5 Relations that change, and long runs

A task holds 100,000 links between 100,000 nodes, adds one link in every round, and asks which nodes a given node reaches. A round takes 0.027 ms on the M4 Max (1.0.0-beta.16, 30 December 2026, first hundred rounds left out). With 10,000 links between 5,000 nodes, where most nodes reach most others, it takes 0.080 ms. Changes that touch a large part of a dense graph are computed anew and gain nothing; over the first 40 sets the attempts to do better cost up to half as much again.

A hub of tasks that is built up and torn down again and again ran for 72 hours, 473 million rounds, before release 0.4.0: one run, on an Apple M3 Ultra that did other work meanwhile. Its memory rose from 47 to 68 MiB in the first three hours and was flat in the 69 after. The criterion set beforehand, to stay within 10 % of the value after the
first hour, was missed: it reached 26 % above that value. The release went ahead nevertheless, because what the program held did not grow.

## 8. Related work

**Concurrent logic languages.** Shapiro's survey [6] covers the family from which KL1 comes. StreamLog keeps guarded clauses that commit, processes that recurse with their state, and the group as the unit of failure. It gives up shared logic variables, and with them incomplete messages and partly filled streams. Channels, and futures whose promises travel, take over most of their uses, not all.
Moded Flat GHC [5] keeps the variables and gives them modes, which is finer than our two directions.

**Encapsulated search.** AKL [7] and Oz [8, 9] enclose search in a concurrent language. Oz makes it a first-class combinator with which a program can define its own strategies. StreamLog has fixed forms and one strategy. In return the first answer is part of the meaning of a program. The Verse calculus [57] has the first answer and all answers as expressions and derives `if` from the first, in a deterministic functional logic language; Curry's set functions [61] enclose the answers of a function. Mercury [10] is close in its declared modes
and collects the solutions of a predicate from deterministic code, as our `all` does; its determinism declarations have no counterpart here beyond the split into predicates and procedures.

**Futures, linearity, sessions.** Futures and promises are known from Multilisp [11] and from Liskov and Shrira [12]. Niehren, Schwinghammer and Smolka [13] use linear types to exclude that a future is bound twice, which is the nearest relative of our Theorem 3(a). Voss and Sarkar [56] give each promise one owning task, as we do, and find promises that are not kept and cycles of tasks that wait for each other *at run time*. We check the ownership before the run, and let promises travel in messages; in return we do not detect
a deadlock among some of the tasks while others go on, which they do. Session types [14] and their reading in linear logic [15, 16] describe whole protocols, and can exclude deadlock. Fowler et al. [59] and Mostrous and Vasconcelos [60] treat what happens to a session when a partner fails or gives up, as poisoning does here for a single promise. We type only this single obligation, and channels are not linear, so
deadlock remains possible. Type systems that exclude it [17] are where a later check would start.

**Failure.** Erlang's supervisors [18] and structured concurrency [19] organize tasks in trees whose failures are handled above. StreamLog groups nest as well, but have one fixed policy: the first failure removes the members and all groups below, and is reported once. Unlike a nursery, a group does not make its creator wait, and may outlive it.

**Datalog in and beside languages.** Flix [40, 41, 58] comes closest as a language. It embeds Datalog constraints as values in a functional language and has fixpoints over lattices, which we lack, and it has channels and structured concurrency, too. As far as we know it has neither an enclosed search that backtracks nor linear promises. Datafun [42] tracks monotonicity in its types, so that fixpoints are safe to compute. Dedalus [43] describes distributed systems in Datalog with time. We keep rules and tasks apart and join them through queries. Tabling [23, 24] makes top-down evaluation
of general logic programs terminate more often; `tabled all` covers relational predicates only.

**Engines.** Semi-naive evaluation, magic sets and stratification are standard [21, 22, 25, 26]. Soufflé [28, 29], RecStep [30], GPUlog [31], SRDatalog [32], FlowLog [33] and Graspan [34] are built for scale, and their published evaluations use real graphs and program analyses. Soufflé also explains rows by proof trees of minimal height [36], as our `explain` does. Incremental maintenance follows Gupta et al. [37] and the comparison by
Motik et al. [38]. DBSP [39] is a general theory, which we do not use.

**Verification.** Inference engines for Datalog with stratified negation have been certified in Coq [50], and a verified checker in Lean validates the output of an existing Datalog reasoner [51]. CompCert [52] shows what a proof about an implementation takes. Our proofs cover a language with concurrency and top-down search as well, but they stop at the rules and reach nothing that runs. A checker like that of [51], for the derivations of our bulk engine, would be a natural next step.

## 9. Limits and threats to validity

**Of the language.** No freedom from deadlock or starvation. No aggregates inside a recursion, no constraints, no complete search strategy, no predicates as values, no floating point. Search diverges where Prolog's does. Tasks exchange whole values only. A group cannot be stopped from outside; a deadline needs a timer of the host.

**Of the bulk engine.** A program without a relational predicate gets nothing from it. Rationals, strings and sets that a rule creates are computed by a plain evaluator on the processor. Joins have no optimizer. It runs on one machine, in memory.

**Of the evaluation.** Of other engines only Soufflé was run on our hardware, on seven questions: StreamLog was faster in six of them and took 1.2 to 3.6 times the memory outside of dense graphs ([results](../public-data/souffle/README.md)). Two questions on six public graphs, chosen to fit the method, say little about other workloads. The program analyses that we timed are made up. The baselines in Section 7.2 are our own older versions. The classics of logic programming are small.

**Of the proofs.** They are about definitions that were transcribed by hand from the specification. If a rule was misread in the same way in Lean and in Rust, neither would tell.

**Of the process.** The specification is its author's; an AI model helped to check it for consistency. Another one, Anthropic's Claude, later wrote the code, the proofs and the documents on the author's decisions, and some passages of the specification were taken from its proposals. So reference machine, runtime, tests, planted faults and proofs share one origin, which had a part in the specification, too, and errors in them may be correlated. The remedies are partial: verdicts derived by hand in the specification, a proof checker that does not trust its author, evaluators written apart
from each other, and, for the type checker, three more that were written from the specification alone and agree with ours on almost 26,000 different programs ([experiment](../experiments/lowering/RESULTS.md)). These, too, were written by a model of the same family. We know of no review by an outside expert.

**Of age and use.** The first commit is of 8 December 2026. There is one implementation. We know of no use outside the project. The usability of the language has been tried only with assistants of the same model, which is no user study.

## 10. Conclusion

StreamLog puts search, tasks and relations into one small language and makes the borders between them explicit. What crosses a border is a complete value, a set, or a promise with one owner. The theorems of its specification are mechanized, and that work found errors in it. The implementation is fast on a narrow class of relations, ordinary elsewhere, and tied to the
language by tests rather than proofs. Three things would change this assessment most: an evaluation against more engines and on more real analyses, a proof or a verified test oracle that reaches the checker, and readers who try to break it.

## References

1. T. Moto-oka. [Overview to the Fifth Generation Computer System Project](https://doi.org/10.1145/800046.801682). ISCA, 1983.
2. K. Ueda. [Guarded Horn Clauses](https://doi.org/10.1007/3-540-16479-0_17). Logic Programming '85, LNCS 221, 1986.
3. K. Ueda, T. Chikayama. [Design of the Kernel Language for the Parallel Inference Machine](https://doi.org/10.1093/comjnl/33.6.494). The Computer Journal 33(6), 1990.
4. T. Chikayama, T. Fujise, D. Sekita. [A Portable and Efficient Implementation of KL1](https://doi.org/10.1007/3-540-58402-1_4). PLILP, 1994.
5. K. Ueda, M. Morita. [Moded Flat GHC and Its Message-Oriented Implementation Technique](https://doi.org/10.1007/bf03038307). New Generation Computing 13(1), 1994.
6. E. Shapiro. [The Family of Concurrent Logic Programming Languages](https://doi.org/10.1145/72551.72555). ACM Computing Surveys 21(3), 1989.
7. S. Janson, S. Haridi. Programming Paradigms of the Andorra Kernel Language. International Logic Programming Symposium, MIT Press, 1991.
8. C. Schulte, G. Smolka. [Encapsulated Search in Higher-order Concurrent Constraint Programming](https://chschulte.github.io/papers/schultesmolka-ilps-1994.html). International Logic Programming Symposium, MIT Press, 1994.
9. P. Van Roy, S. Haridi, C. Schulte, G. Smolka. [A History of the Oz Multiparadigm Language](https://doi.org/10.1145/3386333). PACMPL 4 (HOPL), 2020.
10. Z. Somogyi, F. Henderson, T. Conway. [The Execution Algorithm of Mercury, an Efficient Purely Declarative Logic Programming Language](https://doi.org/10.1016/s0743-1066(96)00068-4). Journal of Logic Programming 29, 1996.
11. R. Halstead. [Multilisp: A Language for Concurrent Symbolic Computation](https://doi.org/10.1145/4472.4478). ACM TOPLAS 7(4), 1985.
12. B. Liskov, L. Shrira. [Promises: Linguistic Support for Efficient Asynchronous Procedure Calls in Distributed Systems](https://doi.org/10.1145/53990.54016). PLDI, 1988.
13. J. Niehren, J. Schwinghammer, G. Smolka. [A Concurrent Lambda Calculus with Futures](https://doi.org/10.1016/j.tcs.2006.08.016). Theoretical Computer Science 364(3), 2006.
14. K. Honda, V. Vasconcelos, M. Kubo. [Language Primitives and Type Discipline for Structured Communication-Based Programming](https://doi.org/10.1007/bfb0053567). ESOP, 1998.
15. L. Caires, F. Pfenning. [Session Types as Intuitionistic Linear Propositions](https://doi.org/10.1007/978-3-642-15375-4_16). CONCUR, 2010.
16. P. Wadler. [Propositions as Sessions](https://doi.org/10.1145/2364527.2364568). ICFP, 2012.
17. N. Kobayashi. [A New Type System for Deadlock-Free Processes](https://doi.org/10.1007/11817949_16). CONCUR, 2006.
18. J. Armstrong. Making Reliable Distributed Systems in the Presence of Software Errors. PhD thesis, Royal Institute of Technology, Stockholm, 2003.
19. N. J. Smith. [Notes on Structured Concurrency, or: Go Statement Considered Harmful](https://vorpus.org/blog/notes-on-structured-concurrency-or-go-statement-considered-harmful/). 2018.
20. M. van Emden, R. Kowalski. [The Semantics of Predicate Logic as a Programming Language](https://doi.org/10.1145/321978.321991). Journal of the ACM 23(4), 1976.
21. K. Apt, H. Blair, A. Walker. [Towards a Theory of Declarative Knowledge](https://doi.org/10.1016/b978-0-934613-40-8.50006-3). Foundations of Deductive Databases and Logic Programming, 1988.
22. T. Przymusinski. [On the Declarative Semantics of Deductive Databases and Logic Programs](https://doi.org/10.1016/b978-0-934613-40-8.50009-9). In the same volume, 1988.
23. W. Chen, D. S. Warren. [Tabled Evaluation with Delaying for General Logic Programs](https://doi.org/10.1145/227595.227597). Journal of the ACM 43(1), 1996.
24. T. Swift, D. S. Warren. [XSB: Extending Prolog with Tabled Logic Programming](https://doi.org/10.1017/s1471068411000500). Theory and Practice of Logic Programming 12, 2012.
25. F. Bancilhon, R. Ramakrishnan. [An Amateur's Introduction to Recursive Query Processing Strategies](https://doi.org/10.1145/16894.16859). SIGMOD, 1986.
26. F. Bancilhon, D. Maier, Y. Sagiv, J. Ullman. [Magic Sets and Other Strange Ways to Implement Logic Programs](https://doi.org/10.1145/6012.15399). PODS, 1986.
27. R. Ramakrishnan, C. Beeri, R. Krishnamurthy. [Optimizing Existential Datalog Queries](https://doi.org/10.1145/308386.308420). PODS, 1988.
28. H. Jordan, B. Scholz, P. Subotić. [Soufflé: On Synthesis of Program Analyzers](https://doi.org/10.1007/978-3-319-41540-6_23). CAV, 2016.
29. P. Subotić, H. Jordan, L. Chang, A. Fekete, B. Scholz. [Automatic Index Selection for Large-Scale Datalog Computation](https://doi.org/10.14778/3282495.3282500). PVLDB 12(2), 2018.
30. Z. Fan, J. Zhu, Z. Zhang, A. Albarghouthi, P. Koutris, J. Patel. [Scaling-Up In-Memory Datalog Processing: Observations and Techniques](https://doi.org/10.14778/3311880.3311886). PVLDB 12(6), 2019.
31. Y. Sun, A. Shovon, T. Gilray, S. Kumar, K. Micinski. [Optimizing Datalog for the GPU](https://doi.org/10.1145/3669940.3707274). ASPLOS, 2025; numbers from [arXiv 2311.02206](https://arxiv.org/abs/2311.02206).
32. Y. Sun, K. Qi, T. Gilray, S. Kumar, K. Micinski. [Scaling Worst-Case Optimal Datalog to GPUs](https://arxiv.org/abs/2604.20073). arXiv, 2026.
33. H. Zhao, Z. Yu, S. Rao, S. Frisk, Z. Fan, P. Koutris. [FlowLog: Efficient and Extensible Datalog via Incrementality](https://doi.org/10.14778/3778092.3778098). PVLDB 19(3), 2025.
34. K. Wang, A. Hussain, Z. Zuo, G. Xu, A. Amiri Sani. [Graspan: A Single-machine Disk-based Graph System for Interprocedural Static Analyses of Large-scale Systems Code](https://doi.org/10.1145/3037697.3037744). ASPLOS, 2017.
35. L. O. Andersen. [Program Analysis and Specialization for the C Programming Language](https://www.cmi.ac.in/~madhavan/courses/program-analysis-2014/papers/andersen-thesis94.pdf). PhD thesis, DIKU, University of Copenhagen, 1994 (the link leads to its chapter on pointer analysis).
36. D. Zhao, P. Subotić, B. Scholz. [Debugging Large-scale Datalog: A Scalable Provenance Evaluation Strategy](https://doi.org/10.1145/3379446). ACM TOPLAS 42(2), 2020.
37. A. Gupta, I. S. Mumick, V. S. Subrahmanian. [Maintaining Views Incrementally](https://doi.org/10.1145/170035.170066). SIGMOD, 1993.
38. B. Motik, Y. Nenov, R. Piro, I. Horrocks. [Maintenance of Datalog Materialisations Revisited](https://doi.org/10.1016/j.artint.2018.12.004). Artificial Intelligence 269, 2019.
39. M. Budiu, T. Chajed, F. McSherry, L. Ryzhyk, V. Tannen. [DBSP: Automatic Incremental View Maintenance for Rich Query Languages](https://doi.org/10.14778/3587136.3587137). PVLDB 16(7), 2023.
40. M. Madsen, M.-H. Yee, O. Lhoták. [From Datalog to Flix: A Declarative Language for Fixed Points on Lattices](https://doi.org/10.1145/2908080.2908096). PLDI, 2016.
41. M. Madsen, O. Lhoták. [Fixpoints for the Masses: Programming with First-Class Datalog Constraints](https://doi.org/10.1145/3428193). PACMPL 4 (OOPSLA), 2020.
42. M. Arntzenius, N. Krishnaswami. [Datafun: A Functional Datalog](https://doi.org/10.1145/2951913.2951948). ICFP, 2016.
43. P. Alvaro, W. Marczak, N. Conway, J. Hellerstein, D. Maier, R. Sears. [Dedalus: Datalog in Time and Space](https://doi.org/10.1007/978-3-642-24206-9_16). Datalog Reloaded, 2011.
44. D. H. D. Warren. [An Abstract Prolog Instruction Set](https://www.sri.com/publication/cyber-formal-methods-pubs/an-abstract-prolog-instruction-set/). Technical Note 309, SRI International, 1983.
45. K. Ali, R. Karlsson. [The Muse Approach to Or-Parallel Prolog](https://doi.org/10.1007/bf01407834). International Journal of Parallel Programming 19(2), 1990.
46. E. Lusk et al. [The Aurora Or-parallel Prolog System](https://doi.org/10.1007/bf03037208). New Generation Computing 7, 1990.
47. R. Blumofe, C. Leiserson. [Scheduling Multithreaded Computations by Work Stealing](https://doi.org/10.1145/324133.324234). Journal of the ACM 46(5), 1999.
48. F. Gustavson. [Two Fast Algorithms for Sparse Matrices: Multiplication and Permuted Transposition](https://doi.org/10.1145/355791.355796). ACM TOMS 4(3), 1978.
49. L. de Moura, S. Ullrich. [The Lean 4 Theorem Prover and Programming Language](https://doi.org/10.1007/978-3-030-79876-5_37). CADE, 2021.
50. V. Benzaken, É. Contejean, S. Dumbrava. [Certifying Standard and Stratified Datalog Inference Engines in SSReflect](https://doi.org/10.1007/978-3-319-66107-0_12). ITP, 2017.
51. J. Tantow, L. Gerlach, S. Mennicke, M. Krötzsch. [Verifying Datalog Reasoning with Lean](https://doi.org/10.4230/LIPIcs.ITP.2025.36). ITP, 2025.
52. X. Leroy. [Formal Verification of a Realistic Compiler](https://doi.org/10.1145/1538788.1538814). Communications of the ACM 52(7), 2009.
53. M. Musuvathi, S. Qadeer. [Iterative Context Bounding for Systematic Testing of Multithreaded Programs](https://doi.org/10.1145/1250734.1250785). PLDI, 2007.
54. [loom](https://github.com/tokio-rs/loom), a tool that permutes the interleavings of concurrent Rust code. Its page states its limits.
55. K. Ueda. [Making Exhaustive Search Programs Deterministic](https://doi.org/10.1007/bf03037456). New Generation Computing 5(1), 1987.
56. C. Voss, V. Sarkar. [An Ownership Policy and Deadlock Detector for Promises](https://doi.org/10.1145/3437801.3441616). PPoPP, 2021.
57. L. Augustsson, J. Breitner, K. Claessen, R. Jhala, S. Peyton Jones, O. Shivers, G. L. Steele Jr., T. Sweeney. [The Verse Calculus: A Core Calculus for Deterministic Functional Logic Programming](https://doi.org/10.1145/3607845). PACMPL 7 (ICFP), 2023.
58. M. Madsen, O. Lhoták. [Flix: A Design for Language-Integrated Datalog](https://doi.org/10.1145/3763126). PACMPL 9 (OOPSLA2), 2025. For its concurrency see the [documentation](https://doc.flix.dev/concurrency.html).
59. S. Fowler, S. Lindley, J. G. Morris, S. Decova. [Exceptional Asynchronous Session Types: Session Types without Tiers](https://doi.org/10.1145/3290341). PACMPL 3 (POPL), 2019.
60. D. Mostrous, V. T. Vasconcelos. [Affine Sessions](https://doi.org/10.23638/LMCS-14%284:14%292018). Logical Methods in Computer Science 14(4), 2018.
61. S. Antoy, M. Hanus. [Set Functions for Functional Logic Programming](https://doi.org/10.1145/1599410.1599420). PPDP, 2009.

## Appendix: how to check the claims

Commands are run in a clone of the [repository](https://github.com/bojingler/StreamLog). `streamlog` is the command line, from `cargo install streamlog --version 1.0.0-beta.34` or a build.

| Claim | Where, or how |
| --- | --- |
| The programs of Section 2 and their traces | save a block to a file, then `streamlog test <file>` |
| All interleavings of a small program | `streamlog ref explore <file>` |
| Rules, theorems, required cases | [`spec/foundation_specification.md`](../spec/foundation_specification.md), §2 to §5 |
| The theorems in Lean, no `sorry`, no further axiom | `lake build` in `proofs/`; statements in `StreamLog/Standing13.lean` and `StreamLog/Theorems45v13.lean`; each name with its assumptions in [`proofs/README.md`](../proofs/README.md) |
| The hypotheses can be met | `standing` in `proofs/StreamLog/RegressionExt.lean` |
| Errata | [`spec/ERRATA.md`](../spec/ERRATA.md) |
| 388 and 378 required cases | `streamlog conform conformance`; the same with `--machine psi` |
| Generated programs, validation, differential tests | `cargo test`; `STREAMLOG_PROPERTY_RUNS=2000` for longer runs ([building.md](implementation/building.md)) |
| Model checking | `RUSTFLAGS="--cfg loom" cargo test --release -p streamlog-pim --lib model` |
| Device conformance | `streamlog devices`; `streamlog device check <name>`; `streamlog conform --device <name>` |
| Compatibility corpus | `cargo test -p streamlog --test corpus`; [`corpus/README.md`](../corpus/README.md) |
| Which way a relation is evaluated | `streamlog plan <file> '<query>'`; [choosing-a-form.md](performance/choosing-a-form.md) |
| A run is an execution of the reference machine | `streamlog run <file> --record r.rec`, then `streamlog replay <file> r.rec` |
| Measurements | [measurements.md](performance/measurements.md); `streamlog bench`; the tables of the [changelog](../CHANGELOG.md) at the tag of each version |
| Faults that were planted, faults that escaped | [`CHANGELOG.md`](../CHANGELOG.md) at the tags named in Section 6 |
