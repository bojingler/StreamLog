# StreamLog — Formal Specification v0.13.4

*A concurrent logic language with dynamically spawned tasks and groups of tasks, channels that close, linear futures whose promises can be sent, built-in predicates, type parameters, stratified negation and aggregates, and GPU bulk queries.*

v0.13 is about failure and capabilities, in the layer of tasks. A channel gets two **ends**, a send end and a receive end, which are values of their own types (§1.2). A channel is **closed** when no task can reach a send end any more and **abandoned** when no task can reach a receive end (§3.1): a receiver then sees the end of the stream, a sender to nobody fails, and neither hangs (§3.3). **Promises can be sent in messages**: a channel type may carry write capabilities beside its value, and a capability that is left in a mailbox nobody will read is poisoned, so the guarantee that no promise is orphaned survives (Theorem 3). A **group** of tasks reports how its members ended as a value, to a supervisor that does not fail with them (§3.3). The pure fragment, search and the bulk layer are those of v0.12, with the three corrections of v0.12.1. v0.13.1 renames one procedure of the fixture of §5.3 (erratum E5), v0.13.2 brings the rules for a send on an abandoned channel and the implementation contract into agreement, and v0.13.3 corrects the statement of Lemma 11 (erratum E7). v0.13.4 changes no rule: it records the decision that depth-first search is the meaning of the forms that search (§0, item 1) and rewords the open issues accordingly (all four at the end of Appendix A). A v0.12 program is accepted with the same meaning: it uses its channels through one name for both ends, and such a channel is never closed while a task waits on it and never abandoned while a task sends on it. Each rule, proof obligation and harness command is stated once; counterexamples and reasons are in §2.6, in §4.5 with its notes, and in Appendix C. Appendix A lists what changed since v0.12 and where this version departs from the proposal it answers, and Appendix B maps the findings of the v0.1 review to the design. Proofs in §4 are sketches; none is mechanized in this document (see §6, item 8), and the verdicts of §2.6 and the required events of §5.1 to §5.3 are derived by hand.

---

## 0. Design decisions

1. **Encapsulated search.** Predicates are split into *pure predicates* (`pred`), which are relations defined by clauses and are searched depth-first with backtracking, in the order of their clauses (§3.4), and *procedures* (`proc`), which are deterministic and may perform effects. Effectful code reaches pure predicates only through `once`, `if … then … else`, `all`, `tabled all` and `@gpu all`. Failure inside a search is backtracking; failure in effectful code is an error. This replaces v0.1's angelic clause choice, which had no meaning once effects were involved. **Depth-first search is the meaning of the forms that search, and it stays.** `all`, `once`, `if`, negated calls and aggregates all decide by the one reference traversal of §3.4. This is not a default that an implementation, or a later version, may replace by a complete strategy. `once` and `if` deliver the first answer of that traversal, so another order changes the answers of programs that terminate. Where only termination would change, a query that is required to diverge would answer: a negated call whose predicate has an answer to the right of an infinite branch (§4.5, R32), and `all`, an aggregate or the else-branch of `if` over a query with an infinite tree that tabling would finish (§4.3). A complete strategy can come only as a form of its own, as `tabled all` is one for the GPU-eligible predicates (§6, item 6).
2. **Eager substitution, task-local variables.** A task holds only its process; bindings are applied to the process immediately. There is no substitution component in tasks. Variables are local to a task; only names (channels, futures) are shared.
3. **Groundness modes.** Every predicate and procedure argument has a mode (`+` input, ground at call; `−` output, ground on success). Mode checking makes "messages and future values are ground" a static guarantee instead of a runtime side condition.
4. **Promises are linear.** Creating a future yields a read capability `φ` (freely copyable) and a write capability `φ!` (linear: used exactly once on every normal path). Double binds are ill-typed, and a task that fails poisons the futures it still owns. The resulting guarantee is the **absence of orphaned unresolved promises**: an unresolved future always has exactly one owner that can still act: a live task that holds its write capability, a message that some task can still receive, or a group that has not ended (§4.1). It is not eventual resolution: the owner may wait or run forever, and the task that created a future may end while the future is unresolved, once it has moved the capability to another task.
5. **Two all-solutions operators, and @gpu as a pure annotation.** `all` is depth-first search over any pure predicate and may diverge. `tabled all` is least-fixpoint (bottom-up) evaluation over a decidable fragment (the GPU-eligible predicates of §3.6: stratified Datalog with aggregates, with arithmetic outside recursion and with relations as arguments) and always terminates. Which one runs is chosen in the source, never by the implementation. `@gpu all` is `tabled all` evaluated on the GPU; it has the same semantics unconditionally. Results are set values, not one spawned task per answer.
6. **Dynamic tasks, static capabilities.** Tasks are created by `|` in the initial process and by `spawn q(ē)` anywhere, including inside procedure bodies, so a recursive procedure can create tasks without bound: one handler per message, one worker per job. A spawned task starts as a procedure call whose value arguments are ground and whose promise arguments are **moved** to it; it shares no variable with its creator, and it reports back only through channels and futures. What tasks may hold is still fixed by the type system: a write capability is handed to a task when the task is created, or sent to it in a message on a channel whose type says so (§1.2); it is linear in both cases. Channels are shared mailboxes with any number of senders and receivers, not mailboxes owned by one task. A task that serves requests from one channel behaves like an actor, by convention; the language does not enforce it, and it is not a general actor system in which a running actor can accept an obligation from a client.
7. **Query results are bulk values, not answer streams.** A query form delivers its result in one step: `once` and `if` the first answer, the three `all` forms a complete set value. No form hands answers to the program one at a time. In particular, `all` over a query with infinitely many answers, or with finitely many answers and an infinite search tree, never returns: the answers found so far stay in the search status and are never visible to the continuation or to any other task, so there is no partial collection (§3.5; Theorem 5). For `tabled all` and `@gpu all`, evaluation always finishes; the action then either unifies the complete set with its destination or raises `fail` (§5.1, case G9; §5.2, case S7). The same alternative holds for `all` whenever its search terminates. No form ever delivers part of a set. This is deliberate, since a set value is what a GPU bulk query produces and what makes `@gpu` a transparent annotation, but it means that the "stream" in the name does not refer to answers. What streams in this language is messages on channels between tasks; a task that wants to publish answers incrementally must compute them in bounded pieces and send each piece itself. A streaming query form is an open issue (§6, item 11).
8. **Built-in predicates are a schema.** A built-in is a pure predicate without clauses whose answers are fixed by the specification: for ground inputs it has a finite, computable set of completions, the same in every world and every state. One search rule serves all of them, and `member` is its first instance. Arithmetic on integers of any size, comparison by the canonical order, and operations on strings and sets are rows of one table (§1.8); adding a row adds no typing rule, no search rule and no case to a proof. A built-in that has nothing to return fails its branch like a table without a matching row; the pure layer has no errors.
9. **Type parameters are checked at declarations and absent at run time.** A `data`, `pred` or `proc` declaration may have type parameters. A parameter is *unrestricted* (`α`: any value type, channels and futures included, so a list of reply channels is a `list(ch(τ))`) or *name-free* (`⋄α`: only types without channels and futures, which is what sets, the order tests and the set built-ins need). The mark is part of the signature, for the same reason modes are: the reader sees it, and the check stays local, once in the declaration and once at each use. No rule of the operational semantics reads a type, so every instance of a declaration behaves alike. Three restrictions keep this simple: a declaration uses the members of its own recursive group only at its own parameters (no polymorphic recursion), so a program has finitely many instances; tables, environment channels, GPU-eligible predicates and the initial process have no parameters; and an instance that the program leaves open is an error, not a default (§1.9, §2.7).
10. **Failure follows what a task could have written, and is otherwise a value.** A task that fails poisons the futures it owns and marks the channels on which it could have sent; a waiter on such a future, and a reader at the end of such a stream, fails in turn. A channel has two ends, and it is closed when no task can reach a send end any more and abandoned when none can reach a receive end; both are defined by the names tasks hold, both are permanent, and neither leaves a task waiting: a receiver sees the end of the stream and a sender to nobody fails. Failure stops at a **group**: a group of tasks reports how it ended as a value, once, to whoever holds the future for it, and that task does not fail. There is no exception handler and no shared flag.

---

## 1. Syntax

### 1.1 Metavariables

| Symbol | Ranges over |
| --- | --- |
| `x, y, z` | local logic variables (task-local) |
| `a` | constants (literals of base types, nullary constructors) |
| `g` | constructors (functors) of arity ≥ 1 |
| `c` | channel names |
| `φ` | future names |
| `p` | pure predicates (declared, or built-in) |
| `b` | built-in predicates |
| `q` | procedures |
| `κ` | mailbox capacities, `κ ∈ ℕ₊` (rendezvous channels, κ = 0, are not supported) |
| `δ` | names of data types |
| `α, β` | unrestricted type parameters |
| `⋄α, ⋄β` | name-free type parameters; the mark `⋄` is part of the spelling, so `α` and `⋄α` are different parameters |
| `agg` | aggregate operators: `count`, `sum`, `min`, `max` (§1.4) |
| `π` | type parameters of either kind |
| `σ` | instance substitutions, from type parameters to types (§1.9) |
| `μ` | message types (§1.2) |
| `h` | groups of tasks (§3.1) |

The symbol classes are pairwise disjoint: variables, constants, constructors, channel names, future names, pure predicate symbols (declared by `pred` or `table`, never both), the **built-in predicate symbols** (§1.8), and procedure symbols. A *qualified name* is `ns::name`, a namespace and a name joined by `::`. The **reserved namespaces** are `int`, `rat`, `string`, `ord`, `set`, `list`, `option`, `pair`, `ch`, `fut`, `prom` and `std`. A built-in symbol is `member` or a qualified name in a reserved namespace; such a name cannot be declared, in the table of §1.8 or not. Built-ins and additions to the prelude in later versions will have qualified names in reserved namespaces only, so a later version changes neither the meaning nor the well-formedness of a program accepted before. In every other namespace a program may declare qualified names: for data types, constants, constructors, predicates, tables and procedures. Such a name is one name, in the class of what it is declared as, and the namespace has **no meaning** in this specification: it opens no scope, hides nothing, and is not related to a file. `lists::append` and `append` are two symbols, and so are `a::f` and `b::f`. Variables, type parameters, channel names (those of `Ext` included) and future names are never qualified. `member`, `tup`, `all`, `tabled`, `once`, `if`, `wait` and `spawn` are reserved and are not constructors, predicates or procedures. The names of the base types and of the prelude (§1.9) are reserved as well: `int`, `rat`, `string`, `list`, `option` and `pair` are not names of declared data types, and `nil`, `cons`, `none`, `some` and `pair` are not declared as constants, constructors, predicates or procedures. Names of data types, and type parameters, occur in types only and form classes of their own. So the form of a term, action or call always determines which rule family applies to it.

Names `n ::= c | c⁺ | c⁻ | φ` are global (`c⁺` and `c⁻` are the two ends of the channel `c`, §1.3): they are allocated fresh at runtime and may appear inside messages. Variables never leave the task that owns them.

### 1.2 Types

```
τ ::= ι                 base type (int, rat, string)
    | α | ⋄α            type parameter, unrestricted or name-free; only in a declaration and its clauses (§1.9)
    | δ(τ₁,…,τₙ)        algebraic data type: an instance of a declaration
                        data δ(π₁,…,πₙ) = g₁(τ̄₁) | … | gₖ(τ̄ₖ) | a₁ | … | aₘ      (n ≥ 0; written δ when n = 0)
    | ch(μ)             channel carrying messages of type μ: both ends
    | snd(μ)            the send end of such a channel
    | rcv(μ)            the receive end of such a channel
    | fut(τ)            read capability of a future of type τ
    | set(τ)            finite set of values of type τ; τ must be name-free (see below)

ρ ::= τ | prom(τ)       parameter types; prom(τ) is the linear write capability of a future

μ ::= τ                 message types: a value,
    | τ ; prom(τ₁), …, prom(τₙ)        or a value with n ≥ 1 write capabilities
```

`τ` are *value types*: they may be sent, stored in futures, and appear in terms. `prom(τ)` is not a value type: it may only be held by a process, passed to procedures, and sent as a capability component of a message. `ch(μ)`, `snd(μ)` and `rcv(μ)` are value types whatever `μ` is: a channel or an end is copied freely, and it is the messages that carry linear capabilities. `ch(τ)` is the channel type of earlier versions. The three types are distinct and there is no subtyping: a `ch(μ)` is not accepted where a `snd(μ)` is expected; the two ends are obtained where the channel is created (§1.3). The message type of a channel in `Ext` is a value type, without capabilities.

A type is **closed** if no type parameter occurs in it. Each constructor has a signature `g : τ₁ × … × τₙ → δ(π̄)` and each constant of a data type a signature `a : δ(π̄)`, where `π̄` are the parameters of the declaration; the only type parameters in the `τᵢ` are those in `π̄`. A constructor or constant belongs to exactly one declaration and is used at any instance of its signature (§1.9, §2.2). Literals have base types (below).

**Base types.** `int` is the set ℤ of all integers. There is no largest or smallest integer, arithmetic (§1.8) is exact, and nothing overflows, wraps or saturates. An integer literal is a decimal numeral, with `-` in front for a negative number. `rat` is the set ℚ of all rational numbers, also exact and without bounds. **The integers are among the rationals**: the rational with denominator one *is* the integer, the same value, so every value of type `int` is a value of type `rat`. The types stay apart: there is no conversion and no subtyping in §2, and an `int` and a `rat` meet only through the built-ins of §1.8. A *rational literal* is one token `n/d`: an integer literal, a slash, and a numeral without sign that is not zero, with no space in between. It denotes the quotient, whatever the common factors (`2/4` is the value `1/2`, and `4/2` is the value `2`), and its type is `rat`. An integer literal has type `int` and also type `rat` (§2.2, (lit)). `3/0` is not a literal and not a term. The **written form** of a value of type `rat`, in traces and wherever else a value is shown, is unique: an integer literal if the value is an integer, and otherwise `n/d` in lowest terms with a positive denominator, the sign in front (`-1/2`). So the integer five is written `5` on a channel of either type; the type of the channel says which type is meant. Where a value is read at a given type, as for an environment input, the literal rules above apply: at `rat` any integer or rational literal is read, and at `int` only an integer literal, so `4/2` is not an input for an `int` channel. `string` is the set of finite sequences of Unicode scalar values (the code points `0` to `10FFFF` hexadecimal without the surrogates `D800` to `DFFF`). Two strings are equal iff they are the same sequence: there is no normalization and no locale. Positions in a string count scalar values from `0`.

**Name-free and external types.** Whether a type is *name-free* is defined for types with or without parameters. An *instance of a data type* is `δ(τ̄)`; its *constructor argument types* are those of the declaration with `τ̄` put for the parameters; and the instances *reachable* from a type are those that occur in it, or in the constructor argument types of a reachable instance. A value type is **name-free** if none of `ch(·)`, `snd(·)`, `rcv(·)`, `fut(·)` and an unrestricted parameter `α` occurs in it or in the constructor argument types of any instance reachable from it. A name-free parameter `⋄α` counts as name-free: it stands for name-free types only (§1.9). So `list(int)`, `list(⋄α)` and `set(pair(int, string))` are name-free, and `list(ch(int))` and `list(α)` are not. The *inhabited* closed name-free types are the least set such that: every base type `ι` is inhabited; `set(τ)` is inhabited (by `{}`); and `δ(τ̄)` is inhabited if the declaration has a constant, or a constructor all of whose argument types at `τ̄` are inhabited. A type is **external** if it is closed, name-free and inhabited. Finitely many instances are reachable from any type, because a data declaration uses its own recursive group at its own parameters only (§1.9), so both conditions are decidable by a simple fixpoint. Every external type has at least one value, and every value of an external type contains no names, so it is typable in the empty world: `·;· ⊢ v : τ`.

**Canonical order.** A *name-free value* is a value in which no channel or future name occurs. This is a property of the value, not of its type: for `data d = box(ch(int)) | a | b`, the type `d` is not name-free, but `a` and `b` are name-free values of it. The canonical order `≺` is defined on name-free values, by structural recursion on the value and without reference to a type, so a value that has several types (`{}`, `nil`, `2`) has one place in the order:

- base types: numeric order for `int` and `rat`, which is one order, the integers being rationals; for `string`, lexicographic order of the sequences of scalar values, compared by their numbers, a proper prefix being smaller;
- data types: values with different head symbols are ordered by the declaration order of their constructors and constants in `data δ(π̄) = …`, which is the same at every instance; values with the same constructor are ordered lexicographically by their arguments, left to right (the arguments of a name-free value are name-free values, of whatever types the constructor declares);
- `set(τ)`: sets are compared as their `≺`-ascending element sequences, lexicographically, a proper prefix being smaller;
- tuples (table rows, `tup(…)`): lexicographically, left to right.

For each closed value type, `≺` is a strict total order on its name-free values, and it depends only on the declarations `D`, not on the state or the schedule. (Values of unrelated types are never compared: no rule and no built-in instance relates them.) If the type is name-free, all of its values are name-free, so `≺` is total on the whole type. Constants (literals and nullary constructors) are name-free values of any type they belong to, so `≺` always covers table rows, whatever the column types. Names have no canonical order (they are allocated at runtime and identified only up to renaming), so values containing names are not ordered. A set may hold arbitrary runtime values of its element type, which is why set element types must be name-free types: a set of channels or futures is not expressible; use `list(ch(τ))` instead.

### 1.3 Terms

```
t, u ::= x                 variable
       | a                 constant
       | g(t₁,…,tₙ)        constructed term
       | c                 channel name: both ends
       | c⁺ | c⁻           the send end and the receive end of the channel c
       | φ                 future name (read capability)
       | {v₁,…,vₙ}         set value (written in a program, or produced by all, tabled all, @gpu all and the set built-ins)
       | (t : τ)           type ascription: the term t, stated to have type τ (static only)
```

A **type ascription** is written in a program to determine an instance (§2.7). It is checked by (asc) in §2.2 and has no other role: the term `(t : τ)` *is* the term `t` for unification, substitution, groundness and every rule of §3. The clauses in `Cls` and the process `P₀` to which §3 and §4 refer are the program with its ascriptions removed; removing them keeps every typing derivation, without its (asc) steps. An ascription may stand wherever a term may, including inside a set value, and its type may mention the type parameters of the clause it is in.

**Ends.** `c⁺` and `c⁻` are names, like `c`: they are values, they are not variables, and a holder of one of them does not thereby hold the other or `c`. They are written only for a channel name bound by `(νc:μ, κ)`, inside the scope of that binder, and they are renamed with it. `x⁺` for a variable `x` is not a term, so a task that was given `c` as a value cannot split it; the task that creates a channel decides who gets which end. The channels of `Ext` have no ends (§3.2). `base(c) = base(c⁺) = base(c⁻) = c`.

A term is *ground* if it contains no variables. *Values* `v` are ground terms. Set values contain only (name-free) values, carry no duplicates, and are equal iff they have the same elements; unification treats a set value as an atomic constant. A set value is always enumerated in ascending canonical order: `{v₁,…,vₙ}` implies `v₁ ≺ … ≺ vₙ`. A set written in a program is a **value**: its elements are values of one name-free type, and the written form denotes the set of those elements, whatever their order or repetition in the text (`{2, 1, 2}` is the value `{1, 2}`). A set with a variable in it, such as `{x, 1}`, is not a term, since it would need unification of sets; a set is built from runtime values with `all` or with the set built-ins of §1.8.

Write-capability positions are separate from terms:

```
w ::= φ!                   write capability of future φ
    | y                    variable of type prom(τ) (procedure parameter)

e ::= t | w                procedure actual: a term or a write capability
```

Procedure calls take **actuals** `e`, not just terms. Which form is allowed at each position is directed by the procedure's signature `proc q : m̄ρ̄`: position `i` takes a term `tᵢ` if `ρᵢ` is a value type `τᵢ`, and a write capability `wᵢ` if `ρᵢ = prom(τᵢ)`. A call that puts a term where a capability is expected, or the reverse, is ill-formed. For a call `q(ē)`, `in(ē)` and `out(ē)` denote the terms at the `+` and `−` value positions; promise positions belong to neither. Pure predicates have no promise parameters and take terms only.

### 1.4 Pure goals (bodies of pure predicates)

```
G ::= 0                    success
    | (t₁ = t₂) . G        unification
    | p(t₁,…,tₙ) . G       call of a pure predicate (declared, or a built-in)
    | (∃x:τ) G             fresh local variable
    | ¬p(t₁,…,tₙ) . G      negated call of a pure predicate (declared, or a built-in)
    | (t = agg{z₁:τ₁,…,zₖ:τₖ | p(ū)}) . G
                           aggregate, agg ∈ {count, sum, min, max}
```

In an aggregate, `z₁, …, zₖ` (`k ≥ 0`) are pairwise distinct variables, the **tuple** of the aggregate. They are bound in `p(ū)` and nowhere else, each of them occurs in `ū`, and an aggregate is identified up to their renaming. For `sum`, `min` and `max`, `k ≥ 1` and `z₁` is the **aggregated variable**. The other variables of `p(ū)` are free in the aggregate and are its **group**. `t` is the **destination**, a term. `(t = agg{…})` is one goal and not an equation between two terms: an aggregate is not a term. The four words are not reserved; they are recognized in this position only. A negated call and an aggregate apply to one atom: a condition over several atoms is given a predicate of its own, which also says which of its variables are local (Appendix C).

Pure goals contain no names as literals (names reach pure code only through arguments), no effects and no parallel composition.

### 1.5 Processes

```
P, Q ::= 0                                  terminated process
       | act . P                            action with continuation
       | if p(ū) then P else Q              conditional on a pure query
       | P | Q                              parallel composition
       | on k(x ; ȳ) then P else Q          conditional receive: P with a message, Q at the end of the stream
       | (νc:μ, κ) P                        new channel of type ch(μ), capacity κ; binds c, c⁺ and c⁻
       | (νφ:τ) P                           new future of type τ; binds φ and φ!
       | (∃x:τ) P                           fresh local variable

act ::= k⟨t ; w₁,…,wₙ⟩                      send t on channel k, with n ≥ 0 write capabilities; written k⟨t⟩ for n = 0
      | k(x ; y₁,…,yₙ)                      receive on channel k into x and the capabilities into ȳ (binders); k(x) for n = 0
      | t₁ = t₂                             unification (failure is an error)
      | w := t                              bind the future written by w
      | wait k(x)                           wait for future k, bind its value to x (binder)
      | q(e₁,…,eₙ)                          procedure call with actuals e (§1.3), directed by q's signature
      | spawn q(e₁,…,eₙ)                    start a new task that runs the call q(e₁,…,eₙ); the spawner continues at once
      | group w q(e₁,…,eₙ)                  the same, in a new group of tasks that will resolve w with its outcome
      | once p(ū)                           first answer of a pure query; error if none
      | d = all(t : p(ū))                   unify d with the set of all answers, instantiated in template t
      | d = tabled all(t : p(ū))            the same set, by least-fixpoint evaluation (always terminates; p must be GPU-eligible)
      | d = @gpu all(t : p(ū))              tabled all, evaluated as a GPU bulk query (placement annotation)

d ::= t                                    destination: any term of type set(τ) (a variable or a set value)

k ::= c | c⁺ | c⁻ | φ | x                   channel or future position (a variable of type ch/snd/rcv/fut is allowed)
```

### 1.6 Programs

A program is `⟨D, Cls, Tab, P₀⟩`:

- `D`: data type declarations, constructor signatures, environment channels `Ext` with their types (`out : ch(τ)`, where the payload type `τ` **must be external**, §1.2), and signatures
  ```
  pred  p : m₁τ₁ × … × mₙτₙ          mᵢ ∈ {+, −}
  table p : −τ₁ × … × −τₙ
  proc  q : m₁ρ₁ × … × mₙρₙ          (the mode of a prom(τ) parameter is irrelevant and omitted)
  ```
  The types of a `data`, `pred` or `proc` declaration may contain type parameters (§1.9). The column types of a `table` and the payload types of `Ext` are closed. `D` always contains the prelude of §1.9.
- `Cls`: the handwritten clauses. **Which symbols may head a clause is fixed by their declaration**: a symbol declared by `pred` has zero or more clauses `p(y₁,…,yₙ) :- G`; a symbol declared by `table` has **none** in `Cls`, its clauses being exactly the row clauses induced by `Tab` (below); a built-in has none either; and a clause whose head symbol is undeclared is an error. A program in which a `table` symbol heads a handwritten clause is ill-formed and is rejected (§2.6, N11). A procedure has **exactly one** clause `q(y₁,…,yₙ) :- B` where `B` is a sequential process: it contains no `|`, including inside the branches of conditionals. It may contain `spawn`, which starts a task without splitting the body: the body continues as one sequential process, and the spawned call receives no part of it. Clause heads are **linear**: the `yᵢ` are pairwise distinct variables.
- `Tab`: for each `table p`, a finite set of rows `ā ∈ τ₁ × … × τₙ` of constants (literals and nullary constructors; names, including `Ext` channel names, are not constants and cannot appear in rows). Column types are not restricted: a column may have a type such as `d` above that is not name-free, because its rows still consist of name-free values and are ordered by `≺` (§1.2). A table induces one pure clause per row, `p(y₁,…,yₙ) :- (y₁ = a₁) . … . (yₙ = aₙ) . 0`, so tables and derived predicates are treated uniformly. `Tab` is a set, so the order in which rows were written or loaded carries no meaning: the induced clauses are ordered by the **canonical order `≺` of their rows** (§1.2), and that is their "textual order" for S-CALL.
- `P₀`: the initial process, closed (no free variables, no free names other than `Ext`); every type written in it is closed.

**Which orders carry meaning.** `D`, `Cls` and `Tab` are sets of declarations, clauses and rows, with exactly two orders on them: the order of the constructors and constants *within* one data declaration, which defines `≺` (§1.2), and the order of the clauses *of one predicate*, which S-CALL follows (§3.4). Nothing else in a program is ordered: not the declarations among themselves, not the clauses of different predicates, not the rows of a table. A program may therefore be assembled from parts in any order, provided each data declaration and the clauses of each predicate are kept whole and in their order.

**Stratification.** A `pred` declaration uses a predicate **negatively** if the predicate occurs in one of its clauses in a negated call or as the atom of an aggregate. A program is **stratified** if no `pred` declaration uses a member of its own group (§1.9) negatively. A program that is not stratified is rejected (§2.6, N45, N46). Tables and built-ins have no clauses and are not nodes of the dependency graph, so negating or aggregating them is never restricted. In a stratified program every `pred` has a **level** `ℓ(p) ≥ 0`: the least numbers with `ℓ(q) ≤ ℓ(p)` whenever `p` uses the `pred` `q`, and `ℓ(q) < ℓ(p)` whenever it uses `q` negatively. They exist because a negative use always leaves the group; the level of a predicate is the largest number of negative uses on a chain of uses that starts from it. A table has level 0, and built-ins are below every level. Stratification is a condition on predicates, not on ground atoms: `win(x) :- (∃y:node) move(x, y) . ¬win(y) . 0` is rejected also when `move` has no cycle (§6, item 5).

The **built-in predicates** are those of the table in §1.8. Each has a signature schema and a fixed interpretation. The first is `member : −⋄α × +set(⋄α)`, which succeeds once for each element of its second argument, in ascending canonical order. A built-in has no clauses; it cannot be declared, and it cannot head a clause (§2.6, N16).

### 1.7 Continuation threading

`▹` threads a continuation through a sequential body. Every binder of the body must be kept apart from the continuation. The binders are `ν`, `∃`, and the two binding actions: `bv(k(x ; ȳ)) = {x} ∪ ȳ`, `bv(wait k(x)) = {x}`, and `bv(act) = ∅` for every other action (the destination of an `all` form is a term, not a binder; `spawn q(ē)` and `group w q(ē)` bind nothing, and a continuation threaded past them goes to the spawner only). `B ▹ P` is defined on α-equivalence classes: an equation applies only when its side condition holds, and a binder of `B` that violates it is α-renamed first, which is always possible.

```
0 ▹ P                          = P
(act . B) ▹ P                  = act . (B ▹ P)          bv(act) ∩ vars(P) = ∅
(if p(ū) then B₁ else B₂) ▹ P  = if p(ū) then (B₁ ▹ P) else (B₂ ▹ P)
(on k(x ; ȳ) then B₁ else B₂) ▹ P = on k(x ; ȳ) then (B₁ ▹ P) else (B₂ ▹ P)      ({x} ∪ ȳ) ∩ vars(P) = ∅
((νc:τ,κ) B) ▹ P               = (νc:τ,κ)(B ▹ P)        c ∉ fn(P)
((νφ:τ) B) ▹ P                 = (νφ:τ)(B ▹ P)          φ ∉ fn(P)
((∃x:τ) B) ▹ P                 = (∃x:τ)(B ▹ P)          x ∉ vars(P)
```

Here `vars(P)` and `fn(P)` are the free variables (promise variables included) and the free names of `P`; a write capability `φ!` counts as an occurrence of `φ`. The same equations restricted to `0`, unification, calls, negated calls, aggregates and `∃` define `▹` on pure goals. A negated call and an aggregate are threaded like a call, `(¬p(ū) . G₁) ▹ G = ¬p(ū) . (G₁ ▹ G)` and `((t = agg{z̄:τ̄ | p(ū)}) . G₁) ▹ G = (t = agg{z̄:τ̄ | p(ū)}) . (G₁ ▹ G)`: the tuple variables of an aggregate are bound inside its braces and never meet the continuation. Pure actions bind nothing, so `∃` is the only binder there whose scope reaches the continuation.

The condition on actions is what makes the operation respect α-equivalence (Appendix C, §1.7). With the side conditions, `B ≡α B'` and `P ≡α P'` imply `B ▹ P ≡α B' ▹ P'`. If `B₁` and `B₂` are sequential bodies, so is `B₁ ▹ B₂`, and threading is associative: `(B₁ ▹ B₂) ▹ P = B₁ ▹ (B₂ ▹ P)`, by induction on `B₁`, with the binders of `B₁` kept apart from `B₂` and `P` and those of `B₂` from `P`.

Clause parameters are binders of the clause as a whole. In `(B ▹ P)[ȳ ↦ ē]` (R-PROC) and `(Gᵢ ▹ G)[ȳᵢ ↦ ū]` (S-CALL) the substitution ranges over the threaded continuation as well, so the parameters `ȳ` must not occur in the continuation either. Both rules take a **fresh variant** of the clause: its parameters, its bound variables and its bound names are all chosen apart from the continuation and from the actuals, which discharges every side condition above at once. The types written in the binders of a variant are those of the clause with the instance of the call put for the type parameters (§1.9); for a call in a state this is a closed instance, which exists by Lemma 10(b). No rule of §3 reads them.

### 1.8 Built-in predicates

A **built-in** `b` is a pure predicate that is defined by this specification and not by clauses. It is given by

- a **signature schema** `b : m₁τ₁ × … × mₙτₙ`, `mᵢ ∈ {+, −}`, whose types may contain type parameters. Every type parameter of a schema is a **name-free** parameter `⋄α` and ranges over the name-free value types (§1.2). An *instance* of the schema replaces every parameter by a name-free type, the same type for every occurrence of the same parameter, exactly as for a declared predicate (§1.9);
- an **interpretation** `⟦b⟧`: a set of tuples of values `(v₁, …, vₙ)`, each of them typed by some instance of the schema.

For a tuple `v̄` of values at the `+` positions, the **completions** of `b` at `v̄` are

```
C_b(v̄) = { w̄ | the tuple with v̄ at the + positions and w̄ at the − positions is in ⟦b⟧ }
```

Every built-in satisfies four conditions:

- **(B1) Name-free.** Every type of every instance is name-free. So the values in `⟦b⟧` contain no names, `⟦b⟧` is the same in every world, its values are typable in the empty world, and `≺` is total on completions.
- **(B2) Finitely many completions, computably.** `C_b(v̄)` is finite for every `v̄`, and the function `v̄ ↦ C_b(v̄)` is computable.
- **(B3) No state.** `C_b(v̄)` depends on `v̄` and on the declarations `D` only: not on the state, the world, the schedule or the time.
- **(B4) One interpretation for all instances.** `⟦b⟧` is a set of value tuples, not a family indexed by instances: if `v̄` is typed by two instances of the schema, its completions are the same under both, and a completion of `v̄` is typed at the `−` positions of every instance that types `v̄`. (A value can have several types: `{}` and `nil` have one for every element type, and `2` is an `int` and a `rat`. The instance at which a call is typed must not matter.)

A built-in with no `−` position is a **test**: its completions at any input are `{()}` or `∅`. A built-in with at most one completion at every input is **functional**. A built-in that has no completion at some input is *partial* there; a call then fails its branch, exactly like a call of a table without a matching row. There is no error in the pure layer: in effectful code `once` turns the failure into `fail`, and `if` takes its else-branch (§3.5).

**The built-ins of v0.13.** Below, `x`, `y` are the values at the `+` positions in order; `|s|` is the number of scalar values of a string `s`.

| Built-in | Signature schema | Completions at the inputs | Kind |
| --- | --- | --- | --- |
| `member` | `−⋄α × +set(⋄α)` | each element of the set | several |
| `int::add` | `+int × +int × −int` | `x + y` | functional |
| `int::sub` | `+int × +int × −int` | `x − y` | functional |
| `int::mul` | `+int × +int × −int` | `x · y` | functional |
| `int::div` | `+int × +int × −int` | `⌊x / y⌋`; none if `y = 0` | functional, partial |
| `int::mod` | `+int × +int × −int` | `x − y · ⌊x / y⌋`; none if `y = 0` | functional, partial |
| `rat::add` | `+rat × +rat × −rat` | `x + y` | functional |
| `rat::sub` | `+rat × +rat × −rat` | `x − y` | functional |
| `rat::mul` | `+rat × +rat × −rat` | `x · y` | functional |
| `rat::div` | `+rat × +rat × −rat` | `x / y`; none if `y = 0` | functional, partial |
| `rat::make` | `+int × +int × −rat` | for inputs `n, d`: the rational `n / d`; none if `d = 0` | functional, partial |
| `rat::num` | `+rat × −int` | the numerator of `x` in lowest terms with a positive denominator | functional |
| `rat::den` | `+rat × −int` | the denominator of `x` in lowest terms, which is positive | functional |
| `rat::of_int` | `+int × −rat` | `x` itself | functional |
| `rat::floor` | `+rat × −int` | `⌊x⌋`, the greatest integer not above `x` | functional |
| `ord::lt` | `+⋄α × +⋄α` | `()` if `x ≺ y` | test |
| `ord::le` | `+⋄α × +⋄α` | `()` if `x ≺ y` or `x = y` | test |
| `ord::eq` | `+⋄α × +⋄α` | `()` if `x = y` | test |
| `ord::ne` | `+⋄α × +⋄α` | `()` if `x ≠ y` | test |
| `string::length` | `+string × −int` | `|x|` | functional |
| `string::concat` | `+string × +string × −string` | `x` followed by `y` | functional |
| `string::slice` | `+string × +int × +int × −string` | for inputs `s, i, n`: the `n` scalar values of `s` from position `i`; none unless `0 ≤ i`, `0 ≤ n` and `i + n ≤ |s|` | functional, partial |
| `string::code` | `+string × +int × −int` | for inputs `s, i`: the number of the scalar value at position `i`; none unless `0 ≤ i < |s|` | functional, partial |
| `string::of_code` | `+int × −string` | the string of the one scalar value with number `x`; none unless `x` is the number of a scalar value | functional, partial |
| `string::of_int` | `+int × −string` | the decimal numeral of `x`: digits without leading zeros, `0` for zero, `-` in front for a negative number | functional |
| `string::to_int` | `+string × −int` | the integer denoted, if `x` is an optional `-` followed by one or more of the digits `0` to `9`; none for any other string | functional, partial |
| `set::insert` | `+⋄α × +set(⋄α) × −set(⋄α)` | for inputs `v, V`: `V ∪ {v}` | functional |
| `set::union` | `+set(⋄α) × +set(⋄α) × −set(⋄α)` | `x ∪ y` | functional |
| `set::inter` | `+set(⋄α) × +set(⋄α) × −set(⋄α)` | `x ∩ y` | functional |
| `set::diff` | `+set(⋄α) × +set(⋄α) × −set(⋄α)` | `x ∖ y` | functional |
| `set::card` | `+set(⋄α) × −int` | the number of elements | functional |
| `set::min` | `+set(⋄α) × −⋄α` | the `≺`-least element; none for `{}` | functional, partial |
| `set::max` | `+set(⋄α) × −⋄α` | the `≺`-greatest element; none for `{}` | functional, partial |
| `set::to_list` | `+set(⋄α) × −list(⋄α)` | the list of the elements in ascending canonical order: `nil` for `{}`, and `cons(v₁, … cons(vₙ, nil) …)` for `{v₁,…,vₙ}` | functional |

- *Integers.* Division is **floored**: the quotient is rounded toward minus infinity, so the remainder is zero or has the sign of the divisor, and `x = y · (x div y) + (x mod y)` whenever `y ≠ 0`. For `y > 0` the remainder satisfies `0 ≤ r < y` for every `x`. The modes are fixed: `int::add` computes a sum from two ground summands and does not solve for a summand (§2.6, N13); use `int::sub`.
- *Rationals.* The arithmetic is exact, and every result is a value of §1.2, so there is nothing to normalize: `rat::make(2, 4, q)` and `rat::make(-1, -2, q)` both give `1/2`. `rat::make` accepts a negative denominator. For every rational `q` and all integers `n` and `d ≠ 0`: `rat::make` of `rat::num(q)` and `rat::den(q)` is `q`; `rat::of_int(n)` is `rat::make(n, 1)`; and `rat::floor` of `rat::make(n, d)` is `int::div(n, d)`, because integer division is floored. `rat::of_int` and `rat::floor` are thus definable from the others and are in the table for convenience. Ceiling is the negated floor of the negation; there is no remainder for rationals; other rounding modes and powers are written in the language. There is no implicit conversion: `int::add` on a `rat` is ill-typed, as is `rat::add` on a variable of type `int` (§2.6, N31).
- *Order and equality.* The four tests compare by the canonical order `≺` of §1.2: numerically on `int` and `rat`, by scalar values on `string`, by declaration order and then argument by argument on data types, and as ascending element sequences on sets. They exist at every name-free type and at no other: channels and futures are not ordered (§2.6, N14). `ord::eq` and `ord::ne` are identity and non-identity of values. In a pure goal an equation `t₁ = t₂` between ground terms already tests equality; `ord::eq` is for the condition of an `if`, and `ord::ne` states directly that two values differ, which otherwise takes two clauses with `ord::lt`.
- *Strings.* `string::to_int` accepts leading zeros and `-0`, so it is a left inverse of `string::of_int` and not a right inverse: `"-007"` gives `−7`. It accepts no sign `+`, no spaces and no digits other than `0` to `9`.
- *Sets.* All results are set values in the sense of §1.3: no duplicates, canonical order. `set::insert` of an element that is already present returns the set unchanged. `set::to_list` is the way from a set to its elements one after another: its result is a value of the prelude type `list` (§1.9), name-free because the element type is, and a sum or any other fold over a set is a recursive predicate over that list (§5.3, B18). For two sets of one type, `V ≺ W` holds exactly when the lists do: `nil` is declared before `cons`, so a proper prefix is smaller in both orders.

The table is closed: a qualified name in a reserved namespace (§1.1) that is not in it is not a predicate, and a call of it is ill-typed (§2.3). What the table does not hold is written in StreamLog. A range, for example, enumerates in ascending order because its first clause comes first:

```
pred between : +int × +int × −int
between(l, h, x) :- ord::le(l, h) . (x = l) . 0
between(l, h, x) :- ord::lt(l, h) . (∃m:int) int::add(l, 1, m) . between(m, h, x) . 0
```

### 1.9 Type parameters and the prelude

**Declarations with parameters.** A data declaration lists its type parameters, `data δ(π₁,…,πₙ) = …`; they are pairwise distinct, and no other parameter occurs on its right-hand side. The type parameters of a `pred` or `proc` declaration are those that occur in its signature; they are not listed. They are in scope in the signature and in every clause of the predicate or procedure: the types written in the clause (in `(∃x:τ)`, `(νc:τ,κ)`, `(νφ:τ)` and in ascriptions) may mention them and no other parameter (§2.6, N35).

```
data list(α) = nil | cons(α, list(α))
pred append : +list(α) × +list(α) × −list(α)
proc relay  : +ch(α) × +ch(α)
pred total  : +set(⋄α) × −int
```

**Two kinds.** An unrestricted parameter `α` stands for any value type. A name-free parameter `⋄α` stands for name-free types only, and in exchange it may be used where a name-free type is required. There are three such places: the element type of `set(·)`; the type at which a built-in is used (`member`, the `ord::` tests, the set built-ins); and the type put for a **marked parameter of another declaration**, of a data type or of a predicate or procedure. The third follows from the definition of an instance below, and it makes the mark propagate: with `data bag(⋄α) = bag(set(⋄α))`, the declaration `data wrap(α) = w(bag(α))` is not well-formed, and a clause of `pred p : +α` cannot call `same : +⋄α × +⋄α` on its argument (§2.6, N38 and N39). Nothing else distinguishes the kinds. A data declaration needs the mark only where a parameter occurs in one of these places, under `set(·)` or as the argument of a marked parameter; `list(α)` has an unrestricted parameter, and `list(τ)` is name-free exactly when `τ` is (§1.2).

**Instances.** An **instance substitution** `σ` for a declaration maps each of its type parameters to a value type and each name-free parameter `⋄α` to a **name-free** type. The *instance* of the declaration at `σ` is its signature with `σ` applied: `δ(π̄)σ` for a data type, with the constructor signatures `g : τ̄σ → δ(π̄)σ`, and `m̄τ̄σ` or `m̄ρ̄σ` for a predicate or procedure. Modes are not affected. The types in the range of `σ` may themselves contain the type parameters of the clause in which the use occurs; a use in `P₀` or in a state has a closed instance. A type `δ(τ̄)` is a type only if it is an instance in this sense, wherever it is written: in a signature, in a constructor argument, in a binder or in an ascription. An instance of a predicate, procedure or built-in is never written in a program: it is the one under which the arguments are typed (§2.2, §2.3, §2.5), and §2.7 requires that there be exactly one.

**The mark is checked twice.** *In the declaration*: a clause is checked once, with the type parameters of its signature as types of their own. A parameter is equal to itself only, is not a base type, and is name-free exactly if it is marked; so a clause of `pred same : +α × +α` cannot call `ord::eq` on its arguments, and one of `pred same : +⋄α × +⋄α` can (§2.6, N26 and N27). *At each use*: the instance substitution must map a marked parameter to a name-free type (N28). By Lemma 10(a) the two checks suffice: a clause that is well-typed with its parameters is well-typed at every instance.

**Where parameters are not allowed.** The column types of a `table`, the payload types of `Ext`, and the types written in `P₀` are closed. A GPU-eligible predicate and every predicate reachable from it have closed signatures (§3.6). So everything that an implementation stores, exchanges with the environment or evaluates in bulk has one fixed type.

**No polymorphic recursion.** The *dependency graph* of a program has the `data`, `pred` and `proc` declarations as nodes. A data declaration *uses* every data type that occurs in the argument types of its constructors. A `pred` or `proc` declaration *uses* every predicate and procedure that occurs in one of its clauses as a call, as a negated call, as the atom of an aggregate, as a spawned call, or as the predicate of a query form. A **group** is a strongly connected component of this graph. Data types do not use predicates, and pure predicates do not use procedures, so a group consists of data declarations only, of `pred` declarations only, or of `proc` declarations only.

> Where a declaration uses a member of its own group, every type argument of that use is a type parameter of the using declaration.

For data the type arguments are the `τ̄` of an occurrence `δ'(τ̄)`; for a call they are the types that the instance substitution of the call assigns to the parameters of the callee. A declaration therefore does not use itself, or a declaration that uses it, at another type; it may use them with its own parameters permuted or repeated (§2.6, N25). Uses of *other* groups are free:

```
data rose(α) = node(α, list(rose(α)))                     accepted: rose is used at α; list is another group
data nest(α) = flat(α) | deep(nest(list(α)))              rejected: nest uses itself at list(α)
```

The cost is nested data types such as `nest`, and the predicates over them. The gain is that a program has **finitely many instances** (Lemma 10(c)): an implementation may generate code or layouts per instance, and a later version may let tables and eligible predicates have parameters. The semantics does not need the restriction (Appendix C, §1.9).

**The prelude.** Every program contains these five declarations, and cannot redeclare their names (§1.1):

```
data list(α)    = nil | cons(α, list(α))
data option(α)  = none | some(α)
data pair(α, β) = pair(α, β)
data std::error   = std::fail | std::poisoned(std::error) | std::closed | std::dropped | std::aborted
data std::outcome = std::done | std::failed(std::error)
```

The order of the alternatives is part of the definition: `nil ≺ cons(…)` and `none ≺ some(…)`. The prelude holds no predicates; `append`, a length or a sum are written in the language. It will not grow by further unqualified names, so no later version takes a name from a program: additions to the prelude are qualified, in a reserved namespace (§1.1), as built-ins are. The two types added in v0.13 are the first: `std::error` has one value for each error `e` of §3.1, written `⌜e⌝`, and `std::outcome` is what a group reports (§3.3). Both are name-free and external.

**Types at run time.** There are none. Terms, values, mailboxes and stores carry no types, the rules of §3 have no premise about a type, and the instances of a clause differ only in the types written in its binders, which no rule reads. All instances of a predicate or procedure therefore take the same steps on the same arguments (Lemma 10(d)), and an implementation is free to share one body among them or to generate one per instance.

---

## 2. Static semantics

### 2.1 Contexts

- `Γ` maps variables to value types with a groundness mode: `x : τᵍ` (known ground) or `x : τᵘ` (possibly unbound).
- `Δ` maps names to `ch(μ)` or `fut(τ)` (unrestricted). The ends of a channel have no entries of their own: they are typed from the entry of the channel (§2.2). `Δ₀` is the typing of the environment channels `Ext` given by the program. A **world** is a `Δ` that extends `Δ₀`: it contains every `Ext` channel with its declared type. Clause bodies may mention `Ext` channels, so a statement that relates a call to its clause body is meaningful only in a world. Term typing and pure typing make sense under any `Δ`.
- `Π` maps write capabilities (`φ!`, or variables of type `prom(τ)`) to `prom(τ)`. `Π` is **linear**: it is split between parallel components and must be empty at `0`. `Π` is a finite map, and the comma on linear contexts is **disjoint union**: `Π₁, Π₂` and `Π, w:prom(τ)` are defined only when the domains are disjoint, and a rule whose conclusion mentions an undefined context does not apply. There is no contraction (a capability cannot be duplicated) and no weakening (it cannot be dropped).
- `O` is the set of output variables that must be ground when the body finishes (the `−` parameters of the enclosing clause; empty for tasks).

**Obligations are in scope.** A judgment `O;Γ;Δ;Π ⊢ P` or `O;Γ;Δ ⊢ₚ G` is well-formed only if `O ⊆ dom Γ`: an obligation is a variable of the context, whether or not it occurs in the process. The rules preserve this. Every rule passes `O` on unchanged to premises whose context extends `Γ`, except (p-exists), which adds the new variable to both. Because a binder must be fresh for `Γ`, it is fresh for `O` as well, so a variable bound inside a process can never be, or come to be spelled like, an obligation of the enclosing judgment.

**All contexts are finite.** `Γ`, `Δ`, `Π` and `O` are finite, in every judgment of this specification: a context is a finite map (or, for `O`, a finite set), and a world is a *finite* `Δ` that extends `Δ₀`. Variables and names are drawn from countably infinite sets, so for any contexts there is a variable outside `dom Γ ∪ pv(Π)` and a name outside `dom Δ`; every freshness condition below (on `∃`, receive, `wait`, `ν`, and on the variants taken by R-PROC and S-CALL) can therefore be met by α-renaming. This is a condition and not only a convention: Lemma 4(iv) fails in a world that contains every channel name (§4.5, R7). §4.1 repeats the condition for the stores and the world of a state.

**One namespace for variables.** Value variables and promise variables are the same syntactic class (`x, y, z`); what a variable is depends on its declaration, not on its spelling, and `u := 0` does not show which kind `u` is. They are deliberately not made separate sorts: that would need a lexical marker on every promise variable and a second notion of binding, for no gain in expressiveness. Instead the two contexts are kept apart and no binder may shadow:

- Write `pv(Π)` for the promise *variables* in `dom Π` (the entries that are not of the form `φ!`). A judgment `O;Γ;Δ;Π ⊢ P` is well-formed only if `dom Γ ∩ pv(Π) = ∅`. Every variable in scope is in exactly one of the two.
- Promise variables are bound by the head of a procedure clause, with the whole body as their scope, and by the capability binders `ȳ` of a receive `k(x ; ȳ)` or of `on k(x ; ȳ) then P else Q`, with the continuation (for `on`: `P`) as their scope. Clause heads are linear across both kinds: the parameters `y₁,…,yₙ`, value and promise alike, are pairwise distinct.
- Every variable binder inside a process, i.e. `(∃x:τ)`, the `x` and the `ȳ` of a receive `k(x ; ȳ)` and the `x` of `wait k(x)`, must be **fresh for both contexts**: `x ∉ dom Γ ∪ pv(Π)`. The `ȳ` of a receive bind promise variables, and all the others bind *value* variables; the binders of one receive are pairwise distinct. A binder that reuses a name in scope is α-renamed before the rule is applied. Typing is thereby invariant under α-conversion (§2.6, N1).
- Name binders are fresh in the same way: `(νc:τ,κ)` requires `c ∉ dom Δ`, and `(νφ:τ)` requires `φ ∉ dom Δ` and `φ! ∉ dom Π`.

With this discipline an occurrence of a variable in a write-capability position (`y := t`, or a promise actual) is always an occurrence of a promise variable of `Π`, never of a value variable, which is what Lemma 2(iii) relies on.

Notation:
- `gr_Γ(t)` holds iff every variable of `t` is `ᵍ` in `Γ`.
- `Γ ⊕ g(t̄)` marks every variable of `t̄` as ground.
- `Γ ⊕ [t₁ = t₂]` is `Γ ⊕ g(t₁, t₂)` if `gr_Γ(t₁)` or `gr_Γ(t₂)`, and `Γ` otherwise. This is a conservative analysis: it tracks no aliasing, so it may reject programs whose variables are in fact ground, but never accepts one whose variables may be unbound.
- For a call `p(ū)` against signature `m̄τ̄`: `in(ū) = {uᵢ | mᵢ = +}`, `out(ū) = {uᵢ | mᵢ = −}`.

### 2.2 Term typing `Γ;Δ ⊢ t : τ`

```
Γ(x) = τᵐ                a : δ(π̄) declared         g : τ₁×…×τₙ → δ(π̄)    Γ;Δ ⊢ tᵢ : τᵢσ
───────────── (var)      ───────────────── (const) ───────────────────────────────────── (con)
Γ;Δ ⊢ x : τ              Γ;Δ ⊢ a : δ(π̄)σ           Γ;Δ ⊢ g(t₁,…,tₙ) : δ(π̄)σ

a is a literal of base type ι                      Γ;Δ ⊢ t : τ
───────────────────────────── (lit)                ───────────────── (asc)
Γ;Δ ⊢ a : ι                                        Γ;Δ ⊢ (t : τ) : τ

c : ch(τ) ∈ Δ            φ : fut(τ) ∈ Δ            ·;Δ ⊢ vᵢ : τ  (all i)
───────────── (chan)     ───────────── (fut)       ─────────────────────── (set)
Γ;Δ ⊢ c : ch(τ)          Γ;Δ ⊢ φ : fut(τ)          Γ;Δ ⊢ {v₁,…,vₙ} : set(τ)
```

```
c : ch(μ) ∈ Δ    c ∉ Ext                           c : ch(μ) ∈ Δ    c ∉ Ext
───────────────────────── (snd)                    ───────────────────────── (rcv)
Γ;Δ ⊢ c⁺ : snd(μ)                                  Γ;Δ ⊢ c⁻ : rcv(μ)
```

In (chan), `ch(τ)` stands for any `ch(μ)`. In (const) and (con), `σ` is an instance substitution for the declaration of `δ` (§1.9): it maps a name-free parameter to a name-free type. In (lit), a string literal is a literal of `string`, a rational literal one of `rat`, and an integer literal one of `int` **and** of `rat` (§1.2). In (set), `τ` is name-free. A term can have several types: `nil` has the type `list(τ)` for every `τ`, `{}` the type `set(τ)` for every name-free `τ`, and `2` the types `int` and `rat`. Which one a program means is settled in §2.7. Type equality is syntactic: inside a clause, a type parameter of the clause is a type of its own (§1.9), so `1` does not have the type `⋄α` (§2.6, N37).

### 2.3 Query checking `Γ;Δ ⊢q p(ū) ⇒ Γ₁`

One judgment checks the arguments and input modes of a pure query and computes the context that holds **if the query succeeds**. It has no continuation premise; each rule that uses it decides separately under which context its continuation is typed.

```
m̄τ̄ is an instance of the signature of p (pred, or table, whose signature is closed),  or  of the schema of the built-in p (§1.8, §1.9)
Γ;Δ ⊢ uᵢ : τᵢ  (all i)        gr_Γ(u) for every u ∈ in(ū)
───────────────────────────────────────────────────────────── (query)
Γ;Δ ⊢q p(ū) ⇒ Γ ⊕ g(out(ū))
```

For a built-in the rule is otherwise the same as for a declared predicate: every `+` argument must be ground, and success grounds the `−` arguments. A declared predicate with type parameters is treated in the same way. The instance is not written in the program. For this rule any instance under which the arguments are typed will do, and the choice has no effect on the meaning of the call, by (B4) for a built-in and by Lemma 10(d) for a declared predicate; the checker demands more, namely that the program leave no choice (§2.7). A call has no instance, and is ill-typed, if its arguments cannot be typed by one instance: because a name-free parameter would have to be a type that is not name-free (N14, N28), or a parameter two different types at once (N15), or because the symbol is a qualified name in a reserved namespace and outside the table of §1.8. A qualified name in another namespace is a declared symbol or, like any undeclared symbol, an error.

`Γ₁ = Γ ⊕ g(out(ū))` describes the variables *inside* a successful answer. Whether the bindings of that answer reach the code after the query depends on the query form: `once`, the then-branch of `if`, and a call inside a pure goal continue under `Γ₁`; the else-branch of `if` and the continuation of `all` do not.

### 2.4 Pure goal typing `O;Γ;Δ ⊢ₚ G`

```
O ⊆ {x | Γ(x) = τᵍ}
─────────────────── (p-end)
O;Γ;Δ ⊢ₚ 0

Γ;Δ ⊢ t₁ : τ    Γ;Δ ⊢ t₂ : τ    O;Γ⊕[t₁=t₂];Δ ⊢ₚ G
──────────────────────────────────────────────────── (p-unify)
O;Γ;Δ ⊢ₚ (t₁ = t₂) . G

Γ;Δ ⊢q p(ū) ⇒ Γ₁        O;Γ₁;Δ ⊢ₚ G
───────────────────────────────────── (p-call)
O;Γ;Δ ⊢ₚ p(ū) . G

O ∪ {x};Γ, x:τᵘ;Δ ⊢ₚ G     x ∉ dom Γ
───────────────────────────────────── (p-exists)
O;Γ;Δ ⊢ₚ (∃x:τ) G

Γ;Δ ⊢q p(ū) ⇒ Γ₁        gr_Γ(u) for every u ∈ ū        O;Γ;Δ ⊢ₚ G
───────────────────────────────────────────────────────────────── (p-not)
O;Γ;Δ ⊢ₚ ¬p(ū) . G

z̄ ∉ dom Γ        Γ, z̄:τ̄ᵘ;Δ ⊢q p(ū) ⇒ Γ₁        gr_Γ(x) for every variable x of ū that is not in z̄
gr_Γ₁(z) for every z in z̄        res(agg, τ̄) = τ        Γ;Δ ⊢ t : τ        O;Γ ⊕ g(t);Δ ⊢ₚ G
───────────────────────────────────────────────────────────────── (p-agg)
O;Γ;Δ ⊢ₚ (t = agg{z̄:τ̄ | p(ū)}) . G
```

The **result type** `res(agg, τ̄)` is `int` for `count`; `τ₁` for `sum`, provided `τ₁` is `int` or `rat`; and `τ₁` for `min` and `max`, provided `τ₁` is name-free (§1.2). Otherwise it is undefined and (p-agg) does not apply.

**A negated call binds nothing.** (p-not) checks the call as a query, so its arguments have the right types, and requires every argument to be ground, the outputs as well as the inputs. The continuation is typed under `Γ`, not under `Γ₁`. This is the condition under which negation by a failed search is sound: the call is a closed question, and there is no variable of which "there is no such value" could be confused with "not for every value". A negated call therefore never generates; a variable must be bound before it is tested (§2.6, N43, N44).

**An aggregate binds its destination.** In (p-agg) the atom is checked as a query under the context extended by the tuple variables, which are not ground. The premise `gr_Γ₁(z)` requires that the atom ground every tuple variable, so that every answer gives each of them a value and the set `S` of §3.4 is a set of tuples of values. A tuple variable is ground in `Γ₁` exactly if it occurs in an argument at an output position. A tuple variable at an input position would have to be ground there, which it is not, so (query) fails (§2.6, N49); and one that does not occur in the atom at all is no aggregate by §1.4, and is excluded by this premise as well, so that the rule does not depend on the well-formedness condition (N56). The group must be ground before the aggregate: the aggregate is evaluated for one group, the one the clause has reached (N47, N48). The destination is a term of the result type; it is unified with the result, so it may be ground already, and it is ground afterwards. Neither rule changes `O`. The types written for the tuple determine the instance of the atom (§2.7) and, for `sum`, `min` and `max`, the result type. A type parameter is not `int` or `rat`, so a clause cannot sum at a parameter; it can take `min` and `max` at a name-free parameter `⋄α`, and at no unrestricted one (N50, N51).

A pure clause `p(ȳ) :- G` for `pred p : m̄τ̄` is **well-typed and well-moded** if `O;Γ₀;Δ ⊢ₚ G` for any `Δ`, with the type parameters of the signature kept as they are (§1.9), where `Γ₀ = {yᵢ : τᵢᵍ | mᵢ = +} ∪ {yᵢ : τᵢᵘ | mᵢ = −}` and `O = {yᵢ | mᵢ = −}`. Table clauses are well-moded by construction.

**Local variables must be grounded.** (p-exists) adds the new variable to `O`, so (p-end) requires every `∃`-variable of a pure clause, like every output parameter, to be ground when the body succeeds. A variable that is only ever equated with other unbound variables ("equality-only", e.g. `(∃z:τ)(∃w:τ)(z = w) . …`, or a local that is never used) is therefore ill-moded and rejected. Consequences: every success leaf of a search instantiates *all* variables of the clauses used along its path to values that the derivation itself produced; no clause instance ever needs a witness that the program did not compute; and so the declarative semantics never depends on whether the sort of a local variable has a constant in the program, or is inhabited at all (an empty sort, or `ch(τ)` when no channel exists, cannot make an operationally successful derivation declaratively false). This restriction applies to pure goals only; `(∃x:τ)` in a process may stay unbound.

### 2.5 Process typing `O;Γ;Δ;Π ⊢ P`

```
O ⊆ {x | Γ(x) = τᵍ}
─────────────────── (end)
O;Γ;Δ;∅ ⊢ 0

Γ;Δ ⊢ k : ch(μ) or snd(μ)   μ = τ ; prom(σ₁),…,prom(σₙ)   gr_Γ(k)   Γ;Δ ⊢ t : τ   gr_Γ(t)
the wᵢ are pairwise distinct,  Π_msg = ⨄ᵢ {wᵢ : prom(σᵢ)}        O;Γ;Δ;Π ⊢ P
──────────────────────────────────────────────────────────────── (send)
O;Γ;Δ;Π, Π_msg ⊢ k⟨t ; w̄⟩ . P

Γ;Δ ⊢ k : ch(μ) or rcv(μ)   μ = τ ; prom(σ₁),…,prom(σₙ)   gr_Γ(k)
O;Γ, x:τᵍ;Δ;Π, y₁:prom(σ₁),…,yₙ:prom(σₙ) ⊢ P
──────────────────────────────────────────────────────────────── (recv)
O;Γ;Δ;Π ⊢ k(x ; ȳ) . P

Γ;Δ ⊢ k : ch(μ) or rcv(μ)   μ = τ ; prom(σ₁),…,prom(σₙ)   gr_Γ(k)
O;Γ, x:τᵍ;Δ;Π, y₁:prom(σ₁),…,yₙ:prom(σₙ) ⊢ P        O;Γ;Δ;Π ⊢ Q
──────────────────────────────────────────────────────────────── (on)
O;Γ;Δ;Π ⊢ on k(x ; ȳ) then P else Q

Γ;Δ ⊢ t₁ : τ   Γ;Δ ⊢ t₂ : τ   O;Γ⊕[t₁=t₂];Δ;Π ⊢ P
──────────────────────────────────────────────────── (unify)
O;Γ;Δ;Π ⊢ (t₁ = t₂) . P

Γ;Δ ⊢ t : τ   gr_Γ(t)   O;Γ;Δ;Π ⊢ P
──────────────────────────────────── (bind)
O;Γ;Δ;Π, w:prom(τ) ⊢ (w := t) . P

Γ;Δ ⊢ k : fut(τ)   gr_Γ(k)   O;Γ, x:τᵍ;Δ;Π ⊢ P
─────────────────────────────────────────────── (wait)
O;Γ;Δ;Π ⊢ wait k(x) . P

m̄ρ̄ an instance of the signature of proc q;  for value positions (ρᵢ = τᵢ): eᵢ is a term tᵢ, Γ;Δ ⊢ tᵢ : τᵢ, gr_Γ(tᵢ) if mᵢ = +
for promise positions (ρᵢ = prom(τᵢ), indices i ∈ I): eᵢ is a capability wᵢ, the wᵢ are pairwise distinct,
                     Π_args = ⨄_{i∈I} {wᵢ : prom(τᵢ)}   (disjoint union, so |Π_args| = |I|)
O;Γ⊕g(out(ē));Δ;Π ⊢ P
──────────────────────────────────────────────────────────── (proc)
O;Γ;Δ;Π, Π_args ⊢ q(ē) . P

m̄ρ̄ an instance of the signature of proc q;  every value position of q has mode + : eᵢ is a term tᵢ, Γ;Δ ⊢ tᵢ : τᵢ, gr_Γ(tᵢ)
promise positions as in (proc): the wᵢ are pairwise distinct, Π_args = ⨄_{i∈I} {wᵢ : prom(τᵢ)}
O;Γ;Δ;Π ⊢ P
──────────────────────────────────────────────────────────── (spawn)
O;Γ;Δ;Π, Π_args ⊢ spawn q(ē) . P

the premises of (spawn) for q(ē) and P        w ∉ dom Π_args
──────────────────────────────────────────────────────────── (group)
O;Γ;Δ;Π, w:prom(std::outcome), Π_args ⊢ group w q(ē) . P

Γ;Δ ⊢q p(ū) ⇒ Γ₁        O;Γ₁;Δ;Π ⊢ P
────────────────────────────────────── (once)
O;Γ;Δ;Π ⊢ once p(ū) . P

Γ;Δ ⊢q p(ū) ⇒ Γ₁        O;Γ₁;Δ;Π ⊢ P₁        O;Γ;Δ;Π ⊢ P₂
──────────────────────────────────────────────────────────── (if)
O;Γ;Δ;Π ⊢ if p(ū) then P₁ else P₂

Γ;Δ ⊢q p(ū) ⇒ Γ₁        Γ₁;Δ ⊢ t : τ        gr_Γ₁(t)        Γ;Δ ⊢ d : set(τ)
O;Γ ⊕ g(d);Δ;Π ⊢ P
──────────────────────────────────────────────────────────────────────── (all)
O;Γ;Δ;Π ⊢ (d = all(t : p(ū))) . P

Γ;Δ ⊢q p(ū) ⇒ Γ₁        Γ₁;Δ ⊢ t : τ        gr_Γ₁(t)        Γ;Δ ⊢ d : set(τ)
O;Γ ⊕ g(d);Δ;Π ⊢ P        p is GPU-eligible (§3.6)
──────────────────────────────────────────────────────────────────────── (gpu)
O;Γ;Δ;Π ⊢ (d = tabled all(t : p(ū))) . P        and        O;Γ;Δ;Π ⊢ (d = @gpu all(t : p(ū))) . P

O;Γ;Δ;Π₁ ⊢ P    O;Γ;Δ;Π₂ ⊢ Q
───────────────────────────── (par)
O;Γ;Δ;Π₁,Π₂ ⊢ P | Q

O;Γ;Δ, c:ch(μ);Π ⊢ P                    O;Γ;Δ, φ:fut(τ);Π, φ!:prom(τ) ⊢ P
────────────────────── (newc)           ───────────────────────────────── (newf)
O;Γ;Δ;Π ⊢ (νc:μ,κ) P                     O;Γ;Δ;Π ⊢ (νφ:τ) P

O;Γ, x:τᵘ;Δ;Π ⊢ P     x ∉ dom Γ ∪ pv(Π)
──────────────────────────────── (exists)
O;Γ;Δ;Π ⊢ (∃x:τ) P
```

Remarks:
- For `n = 0` the rules (send) and (recv) are those of v0.12: `μ` is `τ`, `Π_msg` is empty, and a channel of type `ch(τ)` is used through its one name for sending and for receiving. A send takes `ch(μ)` or `snd(μ)` and a receive takes `ch(μ)` or `rcv(μ)`; a send on a receive end, or a receive on a send end, is ill-typed (§2.6, N57, N58).
- (send) **moves** the capabilities `w̄` out of the sender's `Π`, as (spawn) does: the continuation is typed without them (N60). (recv) and the then-branch of (on) put the received capabilities into `Π` under the binders `ȳ`, which are promise variables until R-RECV replaces them by concrete capabilities; the receiver is then obliged to use each exactly once, like any other entry of `Π` (N61). The else-branch of (on) is typed with `Π` alone: at the end of the stream nothing was received. Both branches get the same `Π` otherwise, as in (if).
- (group) is (spawn) with one more capability: `w`, at the type `prom(std::outcome)`, is moved to the new group, which resolves it when its last member has gone (§3.3). The spawner cannot bind it any more (N64), and it is not passed to the call.
- `x` in (recv) and (wait) is a binder and must be fresh for both contexts, `x ∉ dom Γ ∪ pv(Π)`, exactly as in (exists) (§2.1; α-convert if necessary). In (bind) and in the promise positions of (proc), a variable `y` is looked up in `Π` only; by the disjointness of `dom Γ` and `pv(Π)` there is never a choice. The destination `d` of `all` is not a binder but an ordinary term: the collected set is **unified** with it. `d` may be an unbound variable (the usual case), or already a set value, for instance because an alias of it was bound earlier; then `all` acts as an equality test. No rule requires a variable to be unbound: `τᵘ` only ever means "possibly unbound", and every syntactic position that can hold a variable can hold any term of its type (Lemma 1, closure).
- (par) gives both components the same `Γ`. Variables are copied, not shared: binding `x` in one component has no effect on the other. Consequently `|` is not logical conjunction, and it does not occur in pure goals.
- The continuation contexts differ by query form, which is why (query) carries no continuation premise. (once) and the then-branch of (if) continue under `Γ₁`: the first answer is applied to the continuation. In (all) and (gpu), `Γ₁` is used only to check that the template `t` is ground *within each answer*; the continuation `P` is typed under `Γ ⊕ g(d)`, that is, the context **before** the query plus groundness of the destination. Variables of `ū` are not ground after `all` unless they occur in `d`.
- (if) gives both branches the same `Π`, so every promise is used exactly once on each path.
- (proc) consumes one distinct capability per promise parameter. A call such as `twice(φ!, φ!)` is ill-typed: the two actuals are not distinct, so `Π_args` is undefined. Together with linear heads, this makes the substitution `[ȳ ↦ ē]` of R-PROC **injective on promise parameters**, so distinct formals never alias the same future.
- (spawn) is (proc) for a call that runs in another task. Three things differ. *No outputs:* a procedure with a `−` value parameter cannot be spawned, because the new task has its own variables and a binding it makes would never reach the spawner; results come back through a future or a channel. *Ground inputs:* every value actual is ground, so the spawned call `q(ē) . 0` has no free variable of the spawner at runtime and the two tasks share names only. *Unchanged continuation context:* `P` is typed under the same `Γ`, since the spawn binds nothing, and under `Π` without `Π_args`: the capabilities passed to the spawned task are **moved**, and the spawner can no longer bind them. Once the signature restriction is imposed, that `q` has no `−` value position, the remaining premises are those under which `∅;Γ;Δ;Π_args ⊢ q(ē) . 0` holds by (proc) and (end). The restriction is an additional premise and does not follow from the typing of the child call: for `make : −int`, the call `make(7) . 0` is typable by (proc), its actual being ground, and `spawn make(7) . 0` is rejected all the same (§2.6, N12). So `spawn q(ē) . P` is typed like `q(ē) . 0 | P`, restricted to a form that keeps a body sequential. It is allowed in `P₀` as well.
- The rules that consume or split `Π` are exactly (bind), (proc), (spawn), (group), (send), (par) and (end); (newf), (recv) and (on) introduce fresh entries. All other rules pass `Π` through unchanged. Write capabilities are not terms, so they cannot be stored in a future, placed in a set, put inside a constructed value, or passed to a pure predicate; they are sent only as the capability components of a message, on a channel whose type lists them.
- A procedure clause `q(ȳ) :- B` for `proc q : m̄ρ̄` is well-typed if `O;Γ₀;Δ₀;Π₀ ⊢ B`, with the type parameters of the signature kept as they are, where `Γ₀` and `O` are built from the value parameters as for pure clauses and `Π₀ = {yᵢ : prom(τᵢ) | ρᵢ = prom(τᵢ)}`. Procedure clauses contain no literal names other than those of `Ext`.
- In (proc) and (spawn), an instance is the signature under an instance substitution (§1.9); a promise parameter `prom(τ)` becomes `prom(τσ)`. In (newc), (newf), (exists) and (p-exists) the written type is a value type, and every `set(τ)` in it has a name-free `τ`.
- A program is **well-typed** if all clauses are, every table row has the declared types, and `∅;·;Δ₀;∅ ⊢ P₀` where `Δ₀` types `Ext`. It is **accepted** if it is well-formed (§1, including the rule on recursive groups of §1.9), well-typed, and every clause and `P₀` is determined (§2.7). §3 and §4 are about accepted programs, and use of them only that they are well-formed and well-typed.

### 2.6 Type-checking regression cases

A type checker must reject the following programs and accept those marked *accept*. N11, N30, N33, N34, N35, N38 and N41 are well-formedness rejections, made before type checking; N23 and N24 violate the rule on recursive groups (§1.9), which for a predicate is applied to the instances that type checking finds; N19 and N22 are well-typed programs that are rejected because an instance is open (§2.7). N45 and N46 are rejected because the program is not stratified (§1.6), and N52 and N55 contain well-typed predicates that are not GPU-eligible (§3.6). The cases N19 to N67 use the declarations given after the table. They pin down the freshness and linearity conditions, which are easy to lose in an implementation that keeps separate symbol tables for `Γ` and `Π`.

| # | Clause or process | Verdict | Reason |
| --- | --- | --- | --- |
| N1 | `proc q : prom(int)` with `q(u) :- (∃u:int) (u := 0) . 0` | reject | The binder `∃u` is not fresh for `pv(Π) = {u}`. After α-renaming, `(∃z:int) (z := 0) . 0`: `z` is not a write capability, and the formal `u` is never bound, so (end) fails with `Π ≠ ∅`. A checker that lets (exists) put `u` in `Γ` while (bind) finds `u` in `Π` accepts it wrongly. |
| N2 | `proc r : prom(int) × +ch(int)` with `r(u, c) :- c(u) . (u := 0) . 0` | reject | The receive binder `u` shadows the promise parameter; same reason as N1. |
| N3 | `proc r' : prom(int) × +fut(int)` with `r'(u, f) :- wait f(u) . (u := 0) . 0` | reject | The same for the binder of `wait`. |
| N4 | `proc d : prom(int) × +int` with `d(u, u) :- (u := 0) . 0` | reject | The head is not linear across value and promise parameters. |
| N5 | `(νφ:int) twice(φ!, φ!) . 0` for `proc twice : prom(int) × prom(int)` | reject | The promise actuals are not pairwise distinct (§2.5, (proc)). |
| N6 | `proc ok : prom(int)` with `ok(u) :- (∃z:int) (z = 0) . (u := z) . 0` | accept | Control: a fresh local, and the formal `u` bound exactly once with a ground term. |
| N7 | `(∃x:int) spawn make(x) . out⟨x⟩ . 0` for `proc make : −int` with `make(y) :- (y = 7) . 0` and `Ext: out : ch(int)` | reject | A procedure with a `−` value parameter cannot be spawned (§2.5, (spawn)). With (proc) in place of (spawn) the call would be accepted and `x` would count as ground afterwards, although the binding happens in another task. |
| N8 | `(νφ:int) spawn fill(φ!) . (φ! := 0) . 0` for `proc fill : prom(int)` with `fill(u) :- (u := 7) . 0` | reject | (spawn) moves `φ!` to the new task, so (bind) finds no `φ!` in the continuation's `Π`. Accepting it allows a double bind across two tasks. |
| N9 | `(νφ:int) spawn fill(φ!) . wait φ(r) . out⟨r⟩ . 0`, same declarations | accept | Control: the capability is moved, the read side `φ` stays usable, and the continuation's `Π` is empty at `0`. |
| N10 | `(∃x:int) spawn emit(x) . 0` for `proc emit : +int` with `emit(n) :- out⟨n⟩ . 0` | reject | The value actual of a spawn must be ground; `x` is `intᵘ`. |
| N11 | `table t : −int` with the row `(1)`, together with the handwritten clause `t(x) :- (x = 2) . 0` | reject | Only `pred` symbols may head handwritten pure clauses; the clauses of a `table` symbol are exactly its induced row clauses (§1.6). If it were accepted, `once t(x)` would depend on an unspecified order between the row clause and the handwritten clause. |
| N12 | `spawn make(7) . 0` for `proc make : −int` with `make(y) :- (y = 7) . 0` | reject | (spawn) requires that the signature has no `−` value position; that is a condition on the signature, not on the actuals. The synchronous `make(7) . 0` is accepted, the actual is ground and no caller variable receives an output, and the spawn is still rejected. N7 does not isolate this: its actual `x` is unbound, so a checker that only demands ground actuals rejects N7 as well and accepts this case. |
| N13 | `pred p : −int` with `p(x) :- (∃y:int) int::add(y, 1, x) . 0` | reject | `y` is not ground at a `+` position of the call (query). `int::add` has one mode and does not solve for a summand; a checker that treats built-in arithmetic as a constraint accepts this. |
| N14 | `proc q : +ch(int) × +ch(int)` with `q(c, d) :- if ord::lt(c, d) then 0 else 0` | reject | The schema `+⋄α × +⋄α` has no instance at `ch(int)`: a name-free parameter ranges over name-free types (B1). Names have no canonical order. |
| N15 | `if ord::lt(1, "a") then 0 else 0` | reject | No single instance types both arguments: `⋄α` would have to be `int` or `rat`, and `string`. |
| N16 | The clause `int::add(x, y, z) :- 0`, or a declaration `pred int::add : +int × +int × −int` | reject | A built-in cannot be declared and cannot head a clause (§1.6); the same holds for `member` and for every qualified name in a reserved namespace, in the table or not (N41). |
| N17 | `pred inc : +int × −int` with `inc(x, y) :- int::add(x, 1, y) . 0` | accept | Control: ground inputs, and the output is ground on success. |
| N18 | `(∃s:set(int)) (∃x:int) (∃y:int) (s = tabled all(y : nxt(x, y))) . 0` for `pred nxt : −int × −int` with `nxt(x, y) :- item(x) . int::add(x, 1, y) . 0` and `table item : −int` | accept | Control since v0.12: `nxt` is GPU-eligible. `int::add` is a computing built-in, and the group of `nxt` is not recursive (§3.6). Until v0.11 the case was a rejection, because any built-in with an output made a predicate ineligible; the rejection that remains is the recursive case, N52. |
| N19 | `(∃n:int) once len(nil, n) . 0` | reject | Open instance: `nil` has the type `list(τ)` for every `τ`, and nothing in the process says which (§2.7). The process is well-typed. |
| N20 | `(∃n:int) once len((nil : list(int)), n) . 0` | accept | Control: the ascription determines the instance. `(∃l:list(int)) (l = nil) . (∃n:int) once len(l, n) . 0` is accepted as well; the binder does the same. |
| N21 | `(∃n:int) once set::card({1, 2}, n) . 0` | accept | The literals can be read at `int`, so they are (§2.7); the call is at `+set(int) × −int`. A checker that reports an open instance here has not applied the convention for integer literals. |
| N22 | `if ord::eq({}, {}) then 0 else 0` | reject | Open instance: the element type of `{}` is not determined, and there is no literal to read. `ord::eq(({} : set(int)), {})` is accepted. |
| N23 | `data nest(α) = flat(α) \| deep(nest(list(α)))` | reject | `nest` uses itself at `list(α)`, which is not a parameter of `nest` (§1.9). The instances reachable from `nest(int)` would be infinitely many. |
| N24 | `pred grow : +α` with `grow(x) :- grow(cons(x, nil)) . 0` | reject | The same for a predicate: the call is at the instance `α ↦ list(α)`. |
| N25 | `alt`, as declared below | accept | Control: `alt` calls itself at `(β, α)`. Both type arguments are parameters of `alt`, in another order; the instances reachable from `alt` at `(int, string)` are that one and `(string, int)`. A checker that demands the identical parameter list rejects this. |
| N26 | `pred same : +α × +α` with `same(x, y) :- ord::eq(x, y) . 0` | reject | In the clause, `α` is not name-free, so `ord::eq` has no instance for it (§1.9). Accepting it would let `same` compare two channels. |
| N27 | `pred same : +⋄α × +⋄α` with the same clause | accept | Control: the parameter is marked. |
| N28 | `proc q : +ch(int)` with `q(c) :- if same(c, c) then 0 else 0`, for `same` of N27 | reject | The mark is checked at the use: `⋄α ↦ ch(int)` is not an instance substitution. |
| N29 | `pred wrap : +α × −set(α)`, with any clauses | reject | `set(α)` is not a type: the element type of a set is name-free, and an unrestricted parameter is not. With `⋄α` the signature is accepted. |
| N30 | `table t : −list(α)`, or `Ext: out : ch(α)` | reject | Column types and environment payload types are closed (§1.9). |
| N31 | `pred h : +rat × −int` with `h(q, z) :- int::add(q, 1, z) . 0`; and `pred k : −int` with `k(x) :- (x = 1/2) . 0` | reject | No conversion: a variable of type `rat` is not an argument of `int::add`, and a rational literal has the type `rat` only. The second is rejected for `(x = 4/2)` too, although the value is an integer. |
| N32 | `pred three : −rat` with `three(q) :- (q = 3) . 0` | accept | Control: an integer literal has the type `rat` as well. |
| N33 | `pred z : −rat` with `z(q) :- (q = 1/0) . 0` | reject | `1/0` is not a literal (§1.2). This is a rejection of the program text and not a failure at run time; compare `rat::make(1, 0, q)`, which is accepted and has no completion (§5.3, B25). |
| N34 | `data shape = nil \| dot`; or `pred none : −int`; or `data option = yes \| no` | reject | The names of the prelude are reserved (§1.1). |
| N35 | `pred e : −int` with `e(n) :- (∃l:list(α)) (l = nil) . (n = 0) . 0` | reject | `α` is not a type parameter of the signature of `e`, so it is not in scope in the clause (§1.9). |
| N36 | `proc relay : +ch(α) × +ch(α)` with `relay(i, o) :- i(x) . o⟨x⟩ . relay(i, o) . 0` | accept | Control: a recursive procedure with a parameter, used at its own parameter. The binder `x` has the type `α`. A call `relay(a, b)` with `a, b : ch(ch(int))` is accepted: an unrestricted parameter may stand for a channel type. |
| N37 | `pred one : −⋄α` with `one(x) :- (x = 1) . 0` | reject | In the clause `⋄α` is a type of its own and not `int`: the clause must be well-typed at every instance, and it is not at `string`. |
| N38 | `data bag(⋄α) = bag(set(⋄α))` together with `data wrap(α) = w(bag(α))` | reject | `bag(α)` is not a type: the parameter of `bag` is marked and `α` is not name-free (§1.9). `bag` alone is accepted, and so is `data wrap(⋄α) = w(bag(⋄α))`. Accepting the unmarked `wrap` would make `wrap(ch(int))` a type that contains a set of channels. |
| N39 | `pred p : +α` with `p(x) :- same(x, x) . 0`, for `same` of N27 | reject | The same at a call: `⋄α ↦ α` is not an instance substitution for `same`, because inside the clause `α` is not name-free. N26 is the case of a built-in and N28 that of a closed type; here a parameter is passed on to a marked parameter. With `pred p : +⋄α` the clause is accepted. |
| N40 | `pred lists::len : +list(α) × −int` with the two clauses of `len` under that name, and `(∃n:int) once lists::len(cons(1, nil), n) . 0` | accept | Control: `lists` is not a reserved namespace, so the qualified name is declared like any other (§1.1). A program may declare `len` beside it; they are two predicates. |
| N41 | `pred int::twice : +int × −int`, or `data set::bag = set::empty`, or a call `std::now(t)` | reject | `int`, `set` and `std` are reserved namespaces: nothing can be declared in them, and a name in them that is not in the table of §1.8 is not a predicate. |
| N42 | `proc q : prom(α)` with `q(u) :- once ord::lt(0, 0) . 0` | reject | (end) requires `Π = ∅`, and `u` is still in it. That the `once` always raises `fail` does not discharge the capability: typing does not know that the continuation is unreachable, and for a parameter of type `α` there is no value with which `u` could be bound. So a procedure cannot contain a branch whose only purpose is to fail (Appendix C, clause sets). |
| N43 | `pred np : −int` with `np(x) :- ¬item(x) . (x = 1) . 0` | reject | (p-not): `x` is not ground at the negated call. A negated call binds nothing, so it cannot come before the goal that binds its argument. |
| N44 | `np(x) :- (x = 1) . ¬item(x) . 0`; and `pred out_of : +set(⋄α) × +⋄α` with `out_of(s, x) :- ¬member(x, s) . 0` | accept | Controls. In the first, `x` is ground when the call is negated. The second negates a built-in with every argument ground, the output position included; a built-in is not a node of the dependency graph, so no question of levels arises. |
| N45 | `pred even : +int`, `pred odd : +int` with `even(n) :- ¬odd(n) . 0` and `odd(n) :- ¬even(n) . 0`; and `pred win : +node` with `win(x) :- (∃y:node) move(x, y) . ¬win(y) . 0` | reject | Not stratified (§1.6): `even` uses `odd`, a member of its own group, negatively, and `win` uses itself negatively. Each clause is well-typed and well-moded; the program is rejected, whatever the rows of `move` are. |
| N46 | `pred dist : −node × −int` with `dist(x, k) :- (∃y:node) move(y, x) . (∃m:int) (m = min{e:int \| dist(y, e)}) . int::add(m, 1, k) . 0` | reject | Not stratified: the atom of an aggregate is a negative use, and `dist` is in its own group. Recursion through an aggregate is not in the language (§6, item 5). |
| N47 | `pred deg : −node × −int` with `deg(x, n) :- (n = count{y:node \| move(x, y)}) . 0` | reject | (p-agg): `x` is in the group and is not ground. An aggregate is evaluated for one group and does not enumerate the groups. |
| N48 | `deg(x, n) :- (∃w:node) move(x, w) . (n = count{y:node \| move(x, y)}) . 0` | accept | Control: `x` is ground when the aggregate is reached. The clause gives one row for every `x` with at least one move; `w` is a local of the clause and has nothing to do with the tuple variable `y`. |
| N49 | `pred small : −int` with `small(n) :- (n = count{y:int \| ord::lt(y, 3)}) . 0` | reject | The tuple variable `y` stands at an input position of the atom and is not ground there, so (query) fails inside (p-agg). Nothing enumerates the integers below 3. |
| N50 | `pred cat : +set(string) × −string` with `cat(s, t) :- (t = sum{w:string \| member(w, s)}) . 0`; the same at `⋄α` in place of `string`; and `pred least : +list(α) × −α` with `least(l, m) :- (m = min{w:α \| elem(w, l)}) . 0` | reject | `res` is undefined: `sum` is for `int` and `rat` and for nothing else, a parameter is not a base type (§1.9), and `min` needs a name-free type, which an unrestricted parameter is not. |
| N51 | `pred least : +set(⋄α) × −⋄α` with `least(s, m) :- (m = min{w:⋄α \| member(w, s)}) . 0` | accept | Control: `min` at a name-free parameter. The predicate has no answer for `{}` and is otherwise `set::min`. |
| N52 | `pred n : −int` with `n(x) :- (x = 0) . 0` and `n(x) :- (∃y:int) n(y) . int::add(y, 1, x) . 0`, and `(∃s:set(int)) (∃x:int) (s = tabled all(x : n(x))) . 0` | reject | The clauses are well-typed, but `n` is not GPU-eligible: a computing built-in in a clause of a recursive group (§3.6), so (gpu) does not apply. With `all` in place of `tabled all` the process is accepted, and its search diverges. |
| N53 | `pred cost : −node × −int` with `cost(x, k) :- (∃w:int) weight(x, w) . int::mul(w, 2, k) . 0`, and `(∃s:set(int)) (∃x:node) (∃k:int) (s = tabled all(k : cost(x, k))) . 0` | accept | Control: the group of `cost` is not recursive, so the computing built-in is allowed and `cost` is GPU-eligible. It stays so if `weight` is replaced by a recursive eligible predicate: the condition is on the group of the clause that computes. |
| N54 | `pred hop : +set(pair(node, node)) × −node × −node` with `hop(e, x, y) :- member(pair(x, y), e) . 0` and `hop(e, x, y) :- (∃z:node) member(pair(x, z), e) . hop(e, z, y) . 0`, and `(∃s:set(node)) (∃y:node) (s = tabled all(y : hop({pair(a, b)}, a, y))) . 0` | accept | A relation position: `pair(node, node)` is a record type, the parameter `e` occurs only in `member` with a constructor pattern and as the relation argument of a call, and the query passes a set value. `member` on a relation parameter creates no value, so it may stand in a recursive group. |
| N55 | `pred size : +set(node) × −int` with `size(s, n) :- set::card(s, n) . 0`; and `pred both : +set(pair(node, node)) × −pair(node, node)` with `both(e, p) :- member(p, e) . 0`; each under `tabled all` | reject | Neither is GPU-eligible. In `size` the relation parameter occurs outside `member`. In `both` the first argument of `member` at a record type is a variable and not a constructor pattern, which would put a constructed value into a column (§3.6). Both predicates are well-typed and may be queried with `all`. |
| N56 | `pred kk : −int` with `kk(n) :- (n = count{y:int, w:int \| item(y)}) . 0` | reject | The tuple variable `w` does not occur in the atom. This is not an aggregate (§1.4), and (p-agg) does not apply either: `w` is not ground in `Γ₁`. No answer of `item(y)` gives `w` a value, so the tuples would not be tuples of values. |
| N57 | `(νc:int, 1) c⁻⟨1⟩ . 0` | reject | (send) takes `ch(μ)` or `snd(μ)`; `c⁻` has the type `rcv(int)`. |
| N58 | `(νc:int, 1) c⁺(x) . 0` | reject | (recv) takes `ch(μ)` or `rcv(μ)`; `c⁺` has the type `snd(int)`. |
| N59 | `(νc:int, 1) (c⁺⟨1⟩ . 0 \| c⁻(x) . 0)`; and `(νc:int, 1) c⟨1⟩ . c(x) . 0` | accept | Controls: each end used for what it is, and the one name used for both, as before v0.13. |
| N60 | `(νφ:int) (νc:int ; prom(int), 1) c⟨0 ; φ!⟩ . (φ! := 1) . 0` | reject | (send) moves `φ!` out of `Π`; the continuation is typed without it, so (bind) does not apply. |
| N61 | `(νc:int ; prom(int), 1) c(x ; u) . 0` | reject | (recv) puts `u : prom(int)` into `Π`, and (end) requires `Π = ∅`: a received capability must be used. |
| N62 | `(νφ:int) (νc:int ; prom(int), 1) c⟨0 ; φ!⟩ . c(x ; u) . (u := x) . 0` | accept | Control: the capability is sent, received under the binder `u`, and used once. |
| N63 | `(νc:int ; prom(int), 1) on c(x ; u) then 0 else 0` | reject | The then-branch holds `u` and ends without using it. With `(u := x) . 0` as the then-branch the process is accepted: the else-branch is typed without `u`, since nothing was received. |
| N64 | `(νφ:std::outcome) group φ! try(1) . (φ! := std::done) . 0` | reject | (group) moves `φ!` to the group, which resolves it; the maker cannot bind it. |
| N65 | `(νφ:std::outcome) group φ! try(1) . wait φ(o) . 0`; and `data mine = done \| failed(int)` in a program | accept | Controls. The maker keeps the read end and waits for the outcome. The names of the two new prelude types are qualified, so `done` and `failed` remain free for programs (§1.9). |
| N66 | `Ext: reply : ch(int ; prom(int))`; and `out⁺⟨1⟩ . 0` for `out ∈ Ext`; and `(νc:ch(int), 1) c(x) . x⁺⟨1⟩ . 0` | reject | Well-formedness: a channel of `Ext` carries values only and has no ends, and an end is written for a ν-bound name, not for a variable (§1.2, §1.3). |
| N67 | `(νc:int, 1) (νd:snd(int), 1) d⟨c⟩ . 0` | reject | `c` has the type `ch(int)`, not `snd(int)`: there is no subtyping. With `d⟨c⁺⟩` the process is accepted. |

Declarations for N19 to N67 (`try` is declared in §5.3). The second block is for N43 to N56 only: it declares `a`, `b`, `c` and `d` as constants, and earlier cases use these letters as variables.

```
pred len : +list(α) × −int
len(l, n) :- (l = nil) . (n = 0) . 0
len(l, n) :- (∃h:α) (∃t:list(α)) (l = cons(h, t)) . (∃m:int) len(t, m) . int::add(m, 1, n) . 0

pred alt : +list(α) × +list(β) × −int
alt(x, y, n) :- (x = nil) . (n = 0) . 0
alt(x, y, n) :- (∃h:α) (∃t:list(α)) (x = cons(h, t)) . (∃m:int) alt(y, t, m) . int::add(m, 1, n) . 0
```

```
data  node = a | b | c | d
table item   : −int
table move   : −node × −node
table weight : −node × −int

pred elem : −α × +list(α)
elem(x, l) :- (∃t:list(α)) (l = cons(x, t)) . 0
elem(x, l) :- (∃h:α) (∃t:list(α)) (l = cons(h, t)) . elem(x, t) . 0
```

### 2.7 Instances are determined

The rules of §2.2 to §2.5 ask that *some* instance type each constructor, constant, set value, literal and call. That is enough for §3 and §4, because the meaning of a program does not depend on the instances (Lemma 10(d)). It is not what a checker accepts. A program has to say which instance it means.

A **unit** is one clause, or the initial process `P₀`. Units are checked one by one: the instances in a unit are determined inside it and never by how a predicate is used elsewhere.

- **Reading of integer literals.** An occurrence of an integer literal in a unit is *read at `int`* if some typing derivation of the unit gives it the type `int`, and *read at `rat`* otherwise. A derivation is *admissible* if it gives every integer literal the type at which it is read. Types are related by equations only, so the literals of a typable unit fall into classes that are read alike, the classes are independent of one another, and a typable unit has an admissible derivation.
- **Determined.** A unit is **determined** if all its admissible derivations give the same type to every occurrence of a term in it. Equivalently: every instance substitution used by (const), (con), (query), (proc) and (spawn), and every element type used by (set), is the same in all of them.
- **Open instance.** A unit that is well-typed and not determined *has an open instance*. The program is rejected, and the checker names an occurrence whose type is not determined. The remedy is a type ascription on that term (§1.3), or a variable with a declared type in its place.

Three consequences. *The parameters of the enclosing clause are not open*: in a clause of `len`, `(l = nil)` is determined, `nil : list(α)`, because `α` is a type and not something to be found. *A binder is an annotation*: types are written at every `∃` and `ν`, so open instances arise only where a term with several types meets a parameter of a callee and nothing else, as in `len(nil, n)`, `set::card({}, n)` or `ord::eq(nil, nil)` (N19, N22). *An ascription always suffices*: every parameter of a signature occurs in the type of some argument, of a constructor or of a call, so an ascription on that argument, or on the constant itself, fixes it.

**The one convention.** The reading of integer literals is a convention, and the only one: `set::card({1, 2}, n)` and `ord::lt(1, 2)` are read at `int`, although `rat` would type them too. It is harmless for a reason that holds for nothing else: the integers are rationals (§1.2), so both readings denote the same values, and by (B4) every built-in returns the same completions under both. Without it every arithmetic test on literals would need an ascription. Nothing else is defaulted; in particular an open element type is not closed with `int` (Appendix C, §2.7).

---

## 3. Operational semantics

### 3.1 States and tasks

```
Future store   Φ : φ ⇀ None | Some(v) | Err(e)
Mailboxes      M : c ⇀ (Queue[Message] × κ)        (only for channels created by νc; Ext channels have no mailbox)
               each mailbox also has a failure mark mk(c), which is an error e or absent; it starts absent
Message        m ::= ⟨v ; φ₁!,…,φₙ!⟩                a value and n ≥ 0 write capabilities in transit; written v for n = 0
Groups         𝔾 : h ⇀ (parent, φ!, mark)          parent a group of dom 𝔾 or ⊤ (none); φ! the capability the group will
                                                    resolve; mark an error e or absent. grp(i) ∈ dom 𝔾 ∪ {⊤} is the group of task i
               Φ and M have finite domain; names are drawn from a countably infinite set
Task           ⟨P, s⟩                               at runtime ⟨P, s⟩ᵢ with an identity i (below)
Status         s ::= run                            runnable
                   | srch(Ξ, A)                     running a pure search for the head of P
                   | waitf(φ) | waitc(c) | blk(c)   suspended
Search stack   Ξ ::= [] | ⟨r, G⟩ :: Ξ               branches: current instance r of the query's argument tuple, remaining goal G
State          S = ⟨Φ, M, T⟩                        T a finite set of identified tasks, identities pairwise distinct;
                                                    with the groups 𝔾 and grp as a fourth component, left unwritten
Errors         e ::= fail | poisoned(e) | closed | dropped | aborted
```

Each task has its own variable namespace; "fresh" for a variable means fresh for that task. A task's free variables are private to it and never observed, so tasks are also identified up to renaming of their free variables; this absorbs the choice of mgu representative in R-UNIFY (unifying two unbound variables may keep either one), just as `≐` does for search stacks (§3.4). A consequence is that a free variable of a task has no identity across steps: a statement that follows particular variables through an execution must carry them in a component that is renamed together with the process. Search does this with the instance `r` of a branch, and Corollary 1.1 with a proof-only tuple for the entry variables of a call. Processes are identified up to α-conversion of binders; there is no other structural congruence (ν and `|` are executed by rules).

**Task identities.** Every task of a state carries an **identity** `i` drawn from a countable set, and the identities in `T` are pairwise distinct; so `T` is a finite map from identities to tasks, and two tasks with the same process and status are still two distinct occurrences. The initial task has an arbitrary identity. The rules are written without identities, under these conventions:

- a rule that rewrites one task, `⟨P, s⟩ → ⟨P', s'⟩`, keeps its identity; this includes suspension, R-WAKE, R-PROC and all search steps, so an identity persists through the whole sequential life of a task;
- R-PAR removes the identity of `P | Q` and gives `P` and `Q` two fresh identities, never used before in the execution;
- R-SPAWN keeps the identity of the spawner, whose process is the continuation, and gives the spawned task a fresh identity, never used before in the execution;
- R-END and R-ERROR remove the task's identity; identities are never reused.
- R-GROUP is like R-SPAWN for identities; R-KILL is like R-ERROR.

**Groups.** Every task is in a group or in none (`grp(i) = ⊤`). The two tasks made by R-PAR and the task made by R-SPAWN are in the group of the task that made them; R-GROUP puts the new task into a new group whose parent is the group of its maker. A task is a **member** of its own group and of every group above it. `𝔾` and `grp` belong to the state. A rule that does not mention them leaves them unchanged, and `⟨Φ, M, T⟩` is written for a state as before. Group names `h` are not names in the sense of terms: they occur in no process, value or label.

Every transition except R-HALT is performed by exactly one task occurrence, its **actor**: the task that is rewritten, split, removed or, for R-WAKE, woken; for R-SPAWN it is the spawner. A transition is formally `S —ℓ→ᵢ S'` with actor `i`, and an **execution** is a sequence of such transitions, so it records which occurrence took each step. *R-WAKE for `i` is enabled in `S`* and *`i` has an enabled transition in `S`* refer to transitions with actor `i`.

**Identity freshness belongs to executions, not to states.** "Never used before in the execution" cannot be checked in a state `⟨Φ, M, T⟩`, which shows only the identities of the tasks that exist now. Two histories can reach the same state and forbid different identities at the next step, so the relation `S —ℓ→ᵢ S'` on states alone does not enforce the convention. It is enforced one level up, by a bookkeeping component. An **identified configuration** is a pair `⟨S ; U⟩` of a state and a finite set `U` of **used identities** that contains the identity of every task of `S`. Its transitions are those of `S`, with `U` updated:

- R-PAR and R-SPAWN choose their new identities **outside `U`**, and add them to `U`;
- every other rule leaves `U` unchanged; in particular R-END and R-ERROR remove a task and keep its identity in `U`.

So `U` only grows, and it is exactly the set of identities that have occurred so far. An **execution** is a path of this transition system, and an execution of a program starts at `⟨S₀ ; {i₀}⟩`, with `i₀` the identity of the initial task. Equivalently, an execution is a sequence of state transitions in which no identity introduced by R-PAR or R-SPAWN occurs in any earlier state; `U` is the finite information about the past that this condition needs, and an executable semantics may implement it as a counter. `U` is proof-only: it is not part of `S`, no rule's applicability depends on it except through the choice of a new identity, which always succeeds because `U` is finite, and it does not enter typing (§4.1), labels, traces or the equivalences of §3.2.

Renaming of identities is likewise applied to an execution as a whole: one bijection on identities, applied to every state and to `U` throughout. Executions are identified up to such a renaming. Renaming state by state would not do, because it could give the name of a finished task to a later one and so merge two occurrences that the execution keeps apart. Fairness (§3.7) and every statement about "this task" over time are defined on executions in this sense, with their actors, and only then considered up to renaming.

Identities are **not observable**. They occur in no label, no process and no value, nothing in a rule's premises depends on them, and a state taken by itself is considered up to a bijective renaming of identities (an execution, up to one renaming for the whole execution, as just said). Erasing identities and actors maps every transition to a transition of the multiset reading of `T` with the same label, and every multiset transition arises this way; hence traces, `Tr`, and the equivalences `∼`, `≈`, `≈ₜᵣ` of §3.2 are exactly what they would be without identities. Identities exist for one purpose: to state properties of executions that refer to a particular task over time, namely fairness (§3.7), "a task stays suspended forever" (Theorem 3(c)) and "that task's own steps" (Corollary 1.1). The sequence of states and labels does not determine these: see the example in §3.7.

**Task population.** `T` is finite in every state, but its size is not bounded by the program text: R-PAR and R-SPAWN each add one task, and R-SPAWN can occur inside a recursive procedure, so the number of tasks created in an execution, and the number alive at one time, may grow without bound (§3.10). Nothing in the semantics depends on a bound. (Before v0.7 only `|` created tasks, and since `|` cannot occur in a procedure body, the occurrences of `|` in `P₀` bounded the number of tasks.)

A state is **closed** if every **free** name of the state is allocated or external: `fn(S) ⊆ dom Φ ∪ dom M ∪ Ext`, an end `c⁺` or `c⁻` counting as allocated when `c ∈ dom M`. (This sense of *closed*, for a state, is not the one defined below for a channel.) `fn(S)` collects the free names `fn(P)` of every task's process (§1.7; a write capability `φ!` counts as an occurrence of `φ`), the names occurring in a search status `srch(Ξ, A)`, and the names occurring in the values stored in `Φ` and in the mailbox queues of `M`. Names bound by a `(νc:τ,κ)` or `(νφ:τ)` inside a process are not free: they are placeholders, identified up to α-conversion, and get their store entry only when R-NEWC or R-NEWF executes the binder and picks a fresh name. So the initial state `⟨∅, ∅, {⟨P₀, run⟩}⟩` of a program such as `P₀ = (νc:int,1) c⟨0⟩ . 0` is closed although `c` has no mailbox yet; `fn(P₀) ⊆ Ext` for every well-typed program.

**Reachable names; closed and abandoned channels.** `c`, `c⁺` and `c⁻` are three names: `fn(P)` contains exactly those that occur free in `P`. For a state `S`, `reach(S)` is the least set of names such that

- it contains `fn(P)` for the process `P` of every task, whatever its status;
- if `φ ∈ reach(S)` and `Φ(φ) = Some(v)`, it contains the names of `v`;
- if `c ∈ reach(S)` or `c⁻ ∈ reach(S)`, it contains the names of every message in the queue of `M(c)`: those of its value, and `φ` for each capability `φ!` in it.

A channel `c ∈ dom M` is **closed** in `S` if neither `c` nor `c⁺` is in `reach(S)`: no task holds a name on which it could send, and none can obtain one. It is **abandoned** in `S` if neither `c` nor `c⁻` is in `reach(S)`. It is **plainly abandoned** if neither `c` nor `c⁻` occurs in the state at all: in no process, in no value stored in `Φ`, in no queued message. A plainly abandoned channel is abandoned, and stays plainly abandoned, since a name that occurs nowhere cannot come back. The two differ only when a receive end survives in a place that nobody can reach: in the value of a future that no task holds, or in a queue that nobody can receive from before settling has emptied it. The names in a search status are among those of the task's process (they come from the arguments of its query, which the process keeps), and a group holds its capability only to resolve it, so neither adds to `reach(S)`. Both properties are **stable**: a channel that is closed or abandoned in a state is so in every later state (Lemma 11, §4.2). They are read from the processes as they stand, under eager substitution (§0, item 2): a task holds `c⁺` exactly as long as `c⁺` occurs in its process, so a producer that has made its last send, and whose continuation does not mention the end, holds it no longer. A channel of `Ext` has no mailbox and is never closed or abandoned.

A program that uses a channel only through its name `c`, as every v0.12 program does, sees neither: a task that receives on `c` or waits to receive holds `c`, so the channel is not closed, and a task that sends on `c` holds `c`, so it is not abandoned. Closing and abandonment concern channels whose ends were handed out separately.

**Every transition settles.** The state after a transition is the one the rule gives, **settled**:

1. *Groups end.* Every group `h` that has no member task any more is removed from `𝔾`, and its capability is resolved: with `𝔾(h) = (·, φ!, mark)`, `Φ(φ)` becomes `Some(std::done)` if the mark is absent and `Some(std::failed(⌜e⌝))` if the mark is `e`.
2. *Abandoned mailboxes are emptied.* For every abandoned channel `c` whose queue is not empty, the queue becomes `ε`, and `Φ(φ)` becomes `Err(dropped)` for every capability `φ!` in one of its messages.

This is part of the step and has the actor of the step; there is no transition without an actor (below). Settling once is enough: resolving or poisoning a future, and emptying a queue that nobody could read, changes neither `reach(S)` nor the members of any group. A state in which no group is without members and every abandoned channel has an empty queue is **settled**; the initial state is, and so is every state after a transition. `dropped` is not the error of any task: it is what the waiters of such a future get (R-WAIT-ERR), instead of waiting for a capability that nobody will ever hold.

### 3.2 Labels

Transitions are labelled: `S —ℓ→ S'` with

```
ℓ ::= τ               internal step
    | c!v             output on environment channel c ∈ Ext
    | c?v             input from environment channel c ∈ Ext
    | err(e)          a task that is in no group failed with error e
    | caught(e)       a member of a group failed with error e; the group reports it (§3.3)
    | ✓               outcome: the program halted with no task remaining
    | δ               outcome: the program halted in a deadlock
```

**Environment contract.** The environment is an open peer on the channels of `Ext`, and nothing else:

1. *Data only.* Payloads on `Ext` channels have external types, so no name ever crosses the boundary in either direction. The program's futures, promises and mailboxes are invisible to the environment, and the environment cannot introduce a name that has no store entry or owner. (An `Ext` channel name is itself an ordinary value of type `ch(τ)` inside the program, but it cannot be sent to the environment, because `ch(τ)` is not external.)
2. *Input-enabled.* On a receive from `c ∈ Ext` with `c : ch(τ)`, the environment may supply **any** value `v` with `·;· ⊢ v : τ`. The typing world of an input is the empty world; it does not depend on the current state. Since `τ` is inhabited, at least one such `v` exists.
3. *Always accepting.* A send on `c ∈ Ext` never blocks; `Ext` channels have no mailbox and no capacity.
4. *No obligation to act.* The environment need not ever deliver an input. Fairness (§3.7) constrains the scheduler, not the environment.

**Maximal executions, relative to the environment.** Because inputs are always enabled where a task receives on `Ext`, an execution that stops while an input is possible is not maximal in the usual sense, and the plain transition system has no execution in which the environment stays silent: for the whole program `src(x) . 0` with `src ∈ Ext`, every execution that cannot be extended has taken an input and ends in `✓`. Silence of the environment is represented by the notion of maximality, not by an extra transition. An execution is **maximal** iff it is

- **infinite**, or
- **halted**: finite and ending in `⊥` (its last step is R-HALT, with label `✓` or `δ`), or
- **waiting**: finite and ending in a state all of whose transitions are environment inputs `c?v`, and which has at least one (a *quiescent* state, §4.4).

A waiting execution is one in which the environment never delivers another input, which item 4 allows. It is maximal *relative to the environment*: the program can do nothing more by itself. For `src(x) . 0` the zero-step execution is maximal and waiting. A waiting execution has no outcome label. It is not a deadlock and is never classified as `δ`: R-HALT-δ requires that no input transition is enabled, so `δ` is emitted only when no environment could help. There is deliberately no idle or stuttering label: silence is the absence of an observation, an observer cannot tell "still waiting" from "not yet", and a label for it would make every equivalence of this section sensitive to something that cannot be observed. **Prefixes and maximal executions.** An **execution prefix** from `S` is any finite sequence of consecutive transitions starting in `S`; it may stop anywhere, with transitions still enabled. Maximality is reserved for the claims that need it: fairness (§3.7), liveness (Theorem 3(c)), and outcomes (§4.4: halted, completed, deadlocked, successful, waiting). Wherever those speak of "every execution" they mean every maximal execution in the sense above. Everything else is about prefixes and must not be read as assuming maximality: reachability ("in every reachable state"), traces and `Tr`, preservation and progress (Theorems 1 and 2, which are about single steps), and Corollary 1.1. The corollary must cover prefixes that are not maximal: when `make(x) . 0` has returned normally the task stands at `0`, R-END is still enabled, and the statement is about exactly that point. It does not require non-maximality either; a return prefix may happen to be maximal (Corollary 1.1).

**Observations.** The *visible* labels are `c!v`, `c?v`, `err(e)`, `caught(e)` and the two outcome labels `✓` and `δ` (rules R-HALT, §3.3); `τ` is hidden. A *visible trace* of `S` is the sequence of visible labels of an execution prefix from `S`. `Tr(S)` is the set of visible traces of `S`; a trace that ends in `✓` or `δ` belongs to a halted execution and is called a *completed trace*. The trace of a waiting execution carries no mark: it is one of the traces without an outcome label, and the same sequence may also be a proper prefix of other executions. Three equivalences are used in §4, from finest to coarsest:

- `S₁ ∼ S₂` (*strong bisimilarity*): the largest symmetric relation such that every transition `S₁ —ℓ→ S₁'` is matched by `S₂ —ℓ→ S₂'` with `S₁' ∼ S₂'`.
- `S₁ ≈ S₂` (*weak bisimilarity*): the same, where a transition with a visible label `ℓ` is matched by `τ* ℓ τ*`, and a `τ` transition by `τ*`.
- `S₁ ≈ₜᵣ S₂` (*trace equivalence after hiding internal steps*): `Tr(S₁) = Tr(S₂)`.

`∼` implies `≈`, which implies `≈ₜᵣ`. `≈ₜᵣ` is the notion of "same observable behaviour" in this specification.

**What traces do and do not show.** `Tr(S)` records the *possible finite observations* of `S`: it is a set over all executions, prefix-closed up to the outcome label, and labels do not identify the task that performed them. Halting is a visible label, so an observed `✓` distinguishes completion from deadlock (`δ`), and a state that cannot halt has no completed trace. Beyond that, traces show divergence only through the finite observations made on the way:

- Divergence has no label of its own, but a divergent execution still contributes its finite visible prefixes. `spin(0) . 0` and `out⟨1⟩ . spin(0) . 0` both diverge and have no completed trace, yet only the second has the trace `out!1`. An additional divergent execution leaves `Tr` unchanged **iff** all its finite visible prefixes were already possible; in general it can add traces.
- A visible action performed by one task is indistinguishable from the same action performed by another. That a task can perform an action does not imply that the state has a trace it would otherwise lack.
- Consequently two states *can* be trace equivalent, and even weakly bisimilar, although one has a divergent execution that the other lacks, namely when that execution adds no new finite prefix. `≈` and `≈ₜᵣ` do not record divergence as such; they are not blind to what a divergent execution does visibly.

A claim that two states differ observably must therefore exhibit a trace that one has and the other has not; a reachable outcome label is the typical witness (Theorem 4(c)).

Write `S → S'` for `S —τ→ S'`. In the rules below, a rule for a single task `⟨P, s⟩ → ⟨P', s'⟩` stands for `⟨Φ, M, T ⊎ {⟨P,s⟩ᵢ}⟩ →ᵢ ⟨Φ', M', T ⊎ {⟨P',s'⟩ᵢ}⟩` with the same identity `i`, and `Φ' = Φ` and `M' = M` unless stated. `⊎` adds tasks with identities not in `T` (§3.1).

### 3.3 Structural and effect rules

```
(R-END)          ⟨Φ, M, T ⊎ {⟨0, run⟩}⟩ → ⟨Φ, M, T⟩

(R-HALT-✓)       ⟨Φ, M, ∅⟩ —✓→ ⊥

(R-HALT-δ)       T ≠ ∅,  ⟨Φ, M, T⟩ has no transition labelled τ, c!v, c?v, err(e) or caught(e):   ⟨Φ, M, T⟩ —δ→ ⊥
                 (⊥ is the halted configuration; it has no transitions and is not a state ⟨Φ, M, T⟩)

(R-PAR)          ⟨Φ, M, T ⊎ {⟨P | Q, run⟩}⟩ → ⟨Φ, M, T ⊎ {⟨P, run⟩, ⟨Q, run⟩}⟩

(R-NEWC)         c fresh:  ⟨(νc:τ,κ) P, run⟩ → ⟨P, run⟩,  M' = M[c ↦ (ε, κ)]

(R-NEWF)         φ fresh:  ⟨(νφ:τ) P, run⟩ → ⟨P, run⟩,  Φ' = Φ[φ ↦ None]

(R-EXISTS)       x' fresh: ⟨(∃x:τ) P, run⟩ → ⟨P[x'/x], run⟩

(R-UNIFY)        θ = mgu(t₁, t₂):  ⟨(t₁ = t₂) . P, run⟩ → ⟨Pθ, run⟩

(R-UNIFY-FAIL)   t₁, t₂ not unifiable:  ⟨(t₁ = t₂) . P, run⟩ raises fail        (see R-ERROR)

(R-SEND)         base(k) = c ∈ dom M,  k is c or c⁺,  M(c) = (q, κ),  |q| < κ,  c not plainly abandoned,  t ground
                 ⟨k⟨t ; φ̄!⟩ . P, run⟩ → ⟨P, run⟩,  M' = M[c ↦ (q·⟨t ; φ̄!⟩, κ)]

(R-SEND-BLK)     base(k) = c ∈ dom M,  M(c) = (q, κ),  |q| = κ,  c not abandoned:
                 ⟨k⟨t ; φ̄!⟩ . P, run⟩ → ⟨k⟨t ; φ̄!⟩ . P, blk(c)⟩

(R-SEND-GONE)    base(k) = c ∈ dom M,  c abandoned:  ⟨k⟨t ; φ̄!⟩ . P, run⟩ raises closed

(R-OUT)          c ∈ Ext,  t ground:  ⟨c⟨t⟩ . P, run⟩ —c!t→ ⟨P, run⟩

(R-RECV)         base(k) = c ∈ dom M,  k is c or c⁻,  M(c) = (⟨v ; φ̄!⟩·q, κ):
                 ⟨k(x ; ȳ) . P, run⟩ → ⟨P[x ↦ v, ȳ ↦ φ̄!], run⟩,  M' = M[c ↦ (q, κ)]

(R-RECV-EMPTY)   base(k) = c ∈ dom M,  M(c) = (ε, κ),  c not closed:  ⟨k(x ; ȳ) . P, run⟩ → ⟨k(x ; ȳ) . P, waitc(c)⟩

(R-RECV-END)     base(k) = c ∈ dom M,  M(c) = (ε, κ),  c closed:
                 ⟨k(x ; ȳ) . P, run⟩ raises closed  if mk(c) is absent,  and raises poisoned(e)  if mk(c) = e

(R-ON-RECV)      as R-RECV:        ⟨on k(x ; ȳ) then P else Q, run⟩ → ⟨P[x ↦ v, ȳ ↦ φ̄!], run⟩,  M' = M[c ↦ (q, κ)]
(R-ON-EMPTY)     as R-RECV-EMPTY:  ⟨on k(x ; ȳ) then P else Q, run⟩ → ⟨on k(x ; ȳ) then P else Q, waitc(c)⟩
(R-ON-END)       base(k) = c ∈ dom M,  M(c) = (ε, κ),  c closed,  mk(c) absent:
                 ⟨on k(x ; ȳ) then P else Q, run⟩ → ⟨Q, run⟩
(R-ON-ERR)       base(k) = c ∈ dom M,  M(c) = (ε, κ),  c closed,  mk(c) = e:
                 ⟨on k(x ; ȳ) then P else Q, run⟩ raises poisoned(e)
(R-ON-IN)        c ∈ Ext:  as R-IN, with the continuation P[x ↦ v]  (a channel of Ext has no end of stream)

(R-IN)           c ∈ Ext,  c : ch(τ) ∈ Δ₀,  ·;· ⊢ v : τ:  ⟨c(x) . P, run⟩ —c?v→ ⟨P[x ↦ v], run⟩
                 (v is typed in the empty world: it contains no names; τ is external, so some v exists)

(R-BIND)         Φ(φ) = None,  t ground:  ⟨(φ! := t) . P, run⟩ → ⟨P, run⟩,  Φ' = Φ[φ ↦ Some(t)]

(R-WAIT-READY)   Φ(φ) = Some(v):  ⟨wait φ(x) . P, run⟩ → ⟨P[x ↦ v], run⟩

(R-WAIT-ERR)     Φ(φ) = Err(e):  ⟨wait φ(x) . P, run⟩ raises poisoned(e)

(R-WAIT-SUSP)    Φ(φ) = None:  ⟨wait φ(x) . P, run⟩ → ⟨wait φ(x) . P, waitf(φ)⟩

(R-WAKE)         ⟨P, waitf(φ)⟩ → ⟨P, run⟩   if Φ(φ) ≠ None
                 ⟨P, waitc(c)⟩ → ⟨P, run⟩   if M(c) = (q, κ), q ≠ ε,  or c is closed
                 ⟨P, blk(c)⟩   → ⟨P, run⟩   if M(c) = (q, κ), |q| < κ,  or c is abandoned
                 ⟨P, s⟩        → ⟨P, run⟩   if s is waitf, waitc or blk and the task is doomed (below)

(R-PROC)         q(ȳ) :- B is a variant of the clause of q with ȳ and all variables and bound names of B fresh
                 ⟨q(ē) . P, run⟩ → ⟨(B ▹ P)[ȳ ↦ ē], run⟩
                 ([ȳ ↦ ē] substitutes terms for value parameters and write capabilities for promise parameters)

(R-SPAWN)        ⟨Φ, M, T ⊎ {⟨spawn q(ē) . P, run⟩}⟩ → ⟨Φ, M, T ⊎ {⟨P, run⟩, ⟨q(ē) . 0, run⟩}⟩

(R-GROUP)        h fresh:  ⟨Φ, M, T ⊎ {⟨group φ! q(ē) . P, run⟩ᵢ}⟩ → ⟨Φ, M, T ⊎ {⟨P, run⟩ᵢ, ⟨q(ē) . 0, run⟩ⱼ}⟩
                 𝔾' = 𝔾[h ↦ (grp(i), φ!, absent)],  grp'(j) = h

(R-KILL)         the task is doomed, s is run or srch:  ⟨Φ, M, T ⊎ {⟨P, s⟩}⟩ → ⟨Φ', M', T⟩
                 with Φ' and M' as in R-ERROR for the error aborted
```

In all rules for sending and receiving the channel position `k` is a name at run time, and typing guarantees that it is an end the action may use: `c` or `c⁺` for a send, `c` or `c⁻` for a receive. In R-SEND the capabilities `φ̄!` leave the process and are held by the mailbox; in R-RECV they enter the process of the receiver in place of the binders `ȳ`.

**Spawn.** R-SPAWN is a `τ` step with no premise. It does not expand the call: the new task starts as `q(ē) . 0` in status `run` and takes its own R-PROC step when it is scheduled. The spawner does not wait for it, then or later; there is no join, and a procedure returns (Corollary 1.1) whether or not the tasks it spawned have finished. By (spawn) the value actuals are variable-free at runtime, so the new task has no free variable, and the promise actuals are concrete capabilities `φ!` that occur in the spawned call and no longer in `P`. A failure of the spawned task is its own: R-ERROR removes that task and poisons the futures it owns, and the spawner notices only if it waits on one of them. The spawner keeps its identity (§3.1), which is what distinguishes `spawn q(ē) . P` from `q(ē) . 0 | P` operationally: R-PAR ends the task `P | Q` and starts two new ones, whereas a body that spawns remains the same task, so statements about "that task's own steps" hold across a spawn.

**Errors.** "`⟨P, s⟩` raises `e`" means:

```
(R-ERROR)   ⟨Φ, M, T ⊎ {⟨P, s⟩ᵢ}⟩ —ℓ→ ⟨Φ', M', T⟩
            where Φ'(φ) = Err(e)  for every φ ∈ fwc(P),
                  Φ'(φ) = Φ(φ)    otherwise;
                  M' is M with the failure mark e on every c ∈ dom M that has no mark and has c ∈ fn(P) or c⁺ ∈ fn(P);
                  if grp(i) = ⊤:  ℓ = err(e);
                  otherwise:      ℓ = caught(e), and 𝔾' gives the mark e to the group grp(i)
                                  and the mark aborted to every unmarked group below it.
```

`fwc(P)` is the set of **free write capabilities** of `P`: the futures `φ` such that `φ!` occurs in `P` outside the scope of a binder `(νφ:τ)` for that same `φ`. Formally, `fwc` collects `φ` from every `φ! := t`, every promise argument `φ!` of a procedure call, of a `spawn` or of a `group`, the capability `φ!` that a `group` gives to its group, and every capability `φ!` of a send, is the union over subprocesses (both branches of `if`, both sides of `|`, continuations), and `fwc((νφ:τ) P) = fwc(P) ∖ {φ}`. An occurrence of `φ!` under its own `(νφ:τ)` denotes a future that has not been allocated yet; it is not owned by the task and is not poisoned. In a well-typed state, `fwc(P)` is exactly the domain of the failing task's promise context `Πᵢ` (Lemma 2(iii)), i.e. the capabilities the task **owns**, and by the ownership invariant each of them has `Φ(φ) = None`. So R-ERROR poisons precisely the unbound futures owned by the failing task, and never overwrites a bound one.

The failed task is removed, and every future it still owned is poisoned, so its waiters fail with `poisoned(e)` instead of hanging (R-WAIT-ERR).

**The end of a stream.** A receiver finds a closed channel with an empty queue at **the end of the stream**: every message that was sent has been received, since closing matters to an empty queue only, and no further message can come. `on k(x ; ȳ) then P else Q` continues with `Q` there. A plain receive has no branch for it and raises `closed`, where before v0.13 such a receiver waited for ever. The condition is stable, so a receiver that is suspended when the channel closes is woken (R-WAKE) and then takes one of these steps; it cannot suspend again.

**A sender that failed.** R-ERROR leaves a mark on every channel on which the failing task could have sent: those whose name `c` or send end `c⁺` it held. The first mark stays. A stream with a mark does not end normally: at its end both receive forms raise `poisoned(e)`, as a `wait` on a poisoned future does, and `on` does not take its else-branch. The mark has no effect before the end: the messages that were sent are received first, and as long as another task holds a send end the stream goes on. So what a failing task could have written to is poisoned, futures at once and streams at their end. A mark is permanent, like the error in a future: a task that is to be restarted after a failure is given a channel of its own, as it is given a future of its own (§3.3, Groups).

**A send to nobody.** A send on an abandoned channel raises `closed` (R-SEND-GONE): no task can ever receive the message. Before v0.13 such a sender filled the mailbox and then blocked for ever. A sender that is blocked when the channel is abandoned is woken and then fails in the same way. The capabilities of the message are still in the process of the failing sender, so R-ERROR poisons them.

On a **plainly abandoned** channel this is the only step of a send: R-SEND does not apply. On a channel that is abandoned but not plainly so, R-SEND applies as well. The queue of an abandoned channel is empty (§3.1), so there is room, and the message that R-SEND puts there is removed by the settling of the same step, its capabilities poisoned with `dropped`: the send has gone nowhere and the sender continues. So in that one situation a send has two possible steps. The reason is what can be known at the moment of a send. That no receive end exists any more is known from counts of holders, exactly. That a receive end exists but lies where no task can reach it is known only by following what is reachable, and requiring that at every send would require it of every implementation at every send. Which of the two steps is taken is left open, like the order of two tasks; that a sender does not go on for ever sending to nobody is a matter of fairness (§3.7, clause (iii)).

**Capabilities in transit.** While a message is in a queue, the mailbox holds its capabilities. If the channel is abandoned, settling empties the queue and poisons them with `dropped` (§3.1). A client that sends its reply promise to a server that ends, or fails, without receiving the request therefore sees `poisoned(dropped)` on its future and does not wait for ever (§5.3, B38).

**Groups.** `group w q(ē)` starts the call in a new task, as `spawn` does, and makes that task the first member of a new group. The tasks that members create are members, and a group made by a member lies below the group of its maker (§3.1). A group **ends** when it has no member left, and settling then resolves its capability (§3.1): with `std::done` if no member failed, and otherwise with `std::failed(⌜e⌝)` for the error `e` of the first member that failed. The task that holds the read end of that future, usually the one that made the group, learns the outcome by `wait` and does not fail.

A member that fails does so by R-ERROR as any task does: its futures are poisoned with `e` and its channels marked. Its label is `caught(e)` and not `err(e)`, and its group and all groups below get a mark. A task whose group has a mark is **doomed**. No rule applies to a doomed task except R-WAKE, if it is suspended, and then R-KILL, which removes it, poisons the futures it owns with `aborted` and marks its channels with `aborted`. R-KILL is silent: a killed task has not failed. So after the first failure in a group no member takes another step of its own, each member is removed at its next turn, and the outcome is reported when the last one is gone, not before. A group below a failed group reports `std::failed(std::aborted)`. A failure in a group does not reach the groups above it or beside it: for them the failed group is a task that ended, and whether its failure matters is for the task that reads the outcome to decide.

A doomed task is never left alone: if it is suspended, R-WAKE is enabled and stays so, and once it runs, R-KILL is its only step and stays enabled, so a fair execution removes it (§3.7).

There are deliberately **no rules** for a non-ground send or bind, for `Φ(φ) ≠ None` at a bind, or for a *free* name outside `dom Φ ∪ dom M ∪ Ext` at the head of a process. Theorem 2 and Theorem 3 show these configurations are unreachable from well-typed states (which are closed, §3.1).

### 3.4 Pure search

Pure search runs inside the task that issued the query, as a sequence of internal steps, so a long or divergent search never blocks other tasks. A search stack `Ξ` is a list of branches `⟨r, G⟩`. A branch `⟨r, 0⟩` is an **answer**; an answer at the top of the stack is consumed by its consumer (D-YIELD below, or the rules of §3.5), not by `⇝`. The search relation `Ξ ⇝ Ξ'` is depth-first and explores clauses in textual order:

```
(S-UNIFY)    η = mgu(t₁, t₂):  ⟨r, (t₁ = t₂) . G⟩ :: Ξ  ⇝  ⟨rη, Gη⟩ :: Ξ
(S-FAIL)     no mgu:           ⟨r, (t₁ = t₂) . G⟩ :: Ξ  ⇝  Ξ
(S-EXISTS)   x' fresh:         ⟨r, (∃x:τ) G⟩ :: Ξ       ⇝  ⟨r, G[x'/x]⟩ :: Ξ
(S-CALL)     p is a predicate declared by `pred` or `table` (so p is not a built-in);
             p(ȳ₁) :- G₁, …, p(ȳₘ) :- Gₘ are fresh variants of the clauses of p, in textual order (m ≥ 0):
             for a `pred`, its clauses in Cls; for a `table`, exactly its induced row clauses, in the order ≺ of the rows
             ⟨r, p(ū) . G⟩ :: Ξ  ⇝  ⟨r, (G₁ ▹ G)[ȳ₁ ↦ ū]⟩ :: … :: ⟨r, (Gₘ ▹ G)[ȳₘ ↦ ū]⟩ :: Ξ
(S-BUILTIN)  b is a built-in; v̄ = in(ū) are values; C_b(v̄) = {w̄₁, …, w̄ₖ} with w̄₁ ≺ … ≺ w̄ₖ (k ≥ 0):
             ⟨r, b(ū) . G⟩ :: Ξ  ⇝  ⟨r, (out(ū) = w̄₁) . G⟩ :: … :: ⟨r, (out(ū) = w̄ₖ) . G⟩ :: Ξ
(S-NOT)      ū are values; by the reference traversal of q(ū) (below):
             it yields an answer:                      ⟨r, ¬q(ū) . G⟩ :: Ξ  ⇝  Ξ
             it is exhausted and has yielded none:     ⟨r, ¬q(ū) . G⟩ :: Ξ  ⇝  ⟨r, G⟩ :: Ξ
             it is infinite and yields none:           ⟨r, ¬q(ū) . G⟩ :: Ξ  ⇝  ⟨r, ¬q(ū) . G⟩ :: Ξ
(S-AGG)      the only variables of ū are z̄; by the reference traversal of p(ū), with Y its answers:
             it is exhausted, S = { z̄η | η in Y }, and agg(S) = v:
                                                       ⟨r, (t = agg{z̄:τ̄ | p(ū)}) . G⟩ :: Ξ  ⇝  ⟨r, (t = v) . G⟩ :: Ξ
             it is exhausted and agg(S) is undefined:  ⟨r, (t = agg{z̄:τ̄ | p(ū)}) . G⟩ :: Ξ  ⇝  Ξ
             it is infinite:                           the stack steps to itself, as in S-NOT
```

In S-BUILTIN, `(t̄ = w̄) . G` abbreviates `(t₁ = w₁) . … . (tₘ = wₘ) . G`, one equation for each `−` position in order, and is `G` itself when `m = 0`. A test therefore either leaves the goal `G` in place or drops the branch, and a functional built-in puts at most one branch in place. The completions are tuples of name-free values (B1) and are ordered as tuples (§1.2). For `member(u, {v₁,…,vₙ})` the input is the set, the completions are the one-tuples `(v₁), …, (vₙ)`, and the rule puts `⟨r, (u = v₁) . G⟩ :: … :: ⟨r, (u = vₙ) . G⟩` in place of the branch: one branch per element, in canonical order.

**Negated calls and aggregates.** S-NOT and S-AGG decide by a search of their own, which is not on the stack: the reference traversal, defined below, of the negated call `q(ū)`, which is ground, or of the atom `p(ū)` of the aggregate, whose only variables are the tuple. Both are realized queries. A traversal yields an answer at some point, or is exhausted without having yielded one, or is infinite and yields none; these three exclude one another and S-NOT has a case for each. A negated call needs only the first answer, as `once` does, so it is decided also when the traversal goes on forever after that answer. An aggregate needs all answers, so S-AGG distinguishes only exhausted from infinite. For a finite set `S` of `k`-tuples of values:

```
count(S) = |S|
sum(S)   = the sum of the first components of the tuples of S, each tuple counted once;  0 for S = ∅
min(S)   = the ≺-least first component;      undefined for S = ∅
max(S)   = the ≺-greatest first component;   undefined for S = ∅
```

`S` is a **set of tuples**: two answers with the same aggregated value and different other components are two tuples and both count, while an answer that the traversal yields several times, from several success leaves, is one tuple and counts once. The sum of an empty set is the value `0`, which is a value of `int` and of `rat` (§1.2). An aggregate without a value drops its branch, as a built-in without a completion does.

**A divergent branch steps to itself.** In the last case of each rule the search does not stop: the stack is put back unchanged, so the search takes this step again, forever, and the task that owns the search keeps taking R-SEARCH steps (§3.5). The branch is called **divergent**. This is the behaviour of an implementation, which runs the search of `q(ū)` inside the search and never returns from it, and it is the behaviour of every other search that does not end. It is not a state without a step: no well-moded branch is ever stuck (Lemma 5(b)), a traversal is still either exhausted or infinite, and "infinite" in the premises of S-NOT and S-AGG includes the traversals that are infinite because of a divergent branch of their own (§4.5, R31, R33).

**The rules are well-defined, level by level.** S-NOT and S-AGG refer to reference traversals, and those are defined from `⇝`. This is an induction and not a circle. In a stratified program (§1.6), every goal on the stack of a search for a query of `p` calls predicates of level at most `ℓ(p)` and negates or aggregates only predicates of a level below `ℓ(p)`, or built-ins: a clause of a predicate of level `n` uses level `n` at most, and negatively only levels below `n`, and threading (§1.7) puts such bodies in front of continuations of the same search. So `⇝` on the stacks of queries of level `n`, and with it their trees and traversals, is defined once the traversals of all queries below level `n` are; queries of built-ins need neither rule. Which case of a rule applies is in general not decidable. The rule says what the step is, as S-CALL does for a predicate whose search does not end; an implementation does not decide the case, it runs the sub-search (§5).

**Enumeration order.** The order of branches is fully specified: clauses of a derived predicate in textual order, rows of a table in canonical order `≺`, completions of a built-in in canonical order `≺` of their tuples, which for `member` is the canonical order of the elements. The sources never mix: a `pred` symbol has only handwritten clauses and a `table` symbol only induced row clauses (§1.6), so no rule is needed for merging them. Hence `⇝` is deterministic up to variant equivalence (below), and the first answer seen by `once` and `if` is determined by the program and the query. For example, `once member(x, {1,2})` binds `x` to `1`, and `once edge(x, y)` in §3.9 binds `(x, y)` to `(a, b)`. The result of a terminating `all` does not depend on the order.

**Variant equivalence.** Two branches are *variants*, `⟨r, G⟩ ≐ ⟨r', G'⟩`, iff `⟨r', G'⟩ = ⟨rπ, Gπ⟩` for some bijective renaming `π` of variables (any variables, including those of the query). Two stacks are variants, `Ξ ≐ Ξ'`, iff they have the same length and are branch-wise variants, each pair of branches by its own renaming. Branch-wise renaming is sound because branches do not communicate: what happens under a branch depends only on that branch, and the only thing that ever leaves a branch is its answer, which is ground (Lemma 5) and hence unaffected by renaming. `≐` absorbs both the choice of fresh variable names and the choice of mgu representative (Lemma 6). Search stacks, the search tree and the reference traversal are all taken up to `≐`.

Because clause heads are linear, `[ȳ ↦ ū]` is always a well-defined substitution; a call to a *declared* predicate with no clauses (`m = 0`) simply drops the branch.

**Dispatch is disjoint.** Exactly one S-rule applies to a non-answer branch, chosen by the head of its goal: an equation (S-UNIFY or S-FAIL, according to whether the mgu exists), `∃` (S-EXISTS), a call to a `pred` or `table` predicate (S-CALL), a call to a built-in (S-BUILTIN), a negated call (S-NOT), or an aggregate (S-AGG); S-NOT and S-AGG have three cases each, of which exactly one applies. Built-in symbols, `member` and the qualified names in reserved namespaces (§1.1), cannot be declared or given clauses, and are handled by S-BUILTIN alone; a declared predicate with a qualified name is handled by S-CALL like any other. In particular S-CALL never applies to a built-in: `once member(x, {1})` has the single derivation that binds `x` to `1`, and a `member` call on the empty set, like `int::div(1, 0, x)`, drops the branch through S-BUILTIN with `k = 0`. A predicate symbol that is neither declared nor a built-in is ill-typed ((p-call), (once)) and does not occur in a well-typed program.

**Realized queries.** Search is defined for queries as they exist at runtime, not for queries as the static rules see them. A query `p(ū)` is **realized** (under `Δ`) if `Γ';Δ ⊢q p(ū) ⇒ Γ₁` holds for a context `Γ'` that assigns only `ᵘ` modes and closed types; that is, `p` is a built-in or declared by `pred` or `table`, the arguments are well-typed, and every input argument `u ∈ in(ū)` is a value. Equivalently, it is an instance `p(ū₀ρ)` of a statically checked query `Γ;Δ ⊢q p(ū₀) ⇒ Γ₁` under a realization `ρ : Γ ⇒ Γ'` (§4.2). Derivability of the static judgment alone is not enough: `member(x, s)` checks under `s : set(int)ᵍ`, but S-BUILTIN has no instance for the syntactic variable `s`; it can step once a realization has supplied the set value. The search tree, the answers, the reference traversal and every statement about them in §4 (Lemmas 5, 6 and 8, Theorem 5) are for realized queries. Every query issued by a task of a well-typed state is realized, because §4.1 types the task's process under an all-`ᵘ` context; and every call selected inside the search of a realized query is again realized, by well-modedness of the clauses (Lemma 5).

The *search tree* `𝒯(p(ū))` of a realized query is the **ordered** tree whose root is labelled `⟨tup(ū), p(ū) . 0⟩` (where `tup` is an internal tuple constructor) and in which the children of a node labelled `⟨r, G⟩` are labelled by the branches that `⇝` puts in its place, in that order: one child for S-UNIFY and S-EXISTS, none for S-FAIL, `m` for S-CALL and `k` for S-BUILTIN, none or one for S-NOT and S-AGG; a node labelled `⟨r, 0⟩` is a success leaf. The one child of a **divergent node** (a node whose branch is divergent) carries the label of its parent and is divergent again, so an infinite path hangs below every divergent node, and a finite tree has none. The searches by which S-NOT and S-AGG decide are not part of the tree. Labels are taken up to `≐`. A **node** is an *occurrence*, identified by its **path** from the root, the finite sequence `i₁ … iₙ` of child indices, and not by its label: two different nodes may carry the same label `⟨r, G⟩` (two clauses with the same body, or two rows that agree after projection onto the variables in play), and they are still two nodes with their own subtrees and their own answers. A node is an *ancestor* of another iff its path is a proper prefix; *left-to-right order* is the lexicographic order of paths. Every node has finite depth and finitely many children, but the tree may be infinite. A search stack is a list of node occurrences; its entries show only their labels. The first component of a branch records the query's argument tuple as instantiated so far; it is never a projection. Each success leaf `⟨r, 0⟩` determines an **answer substitution** `η_r = mgu(tup(ū), r)` restricted to `vars(ū)`, with `r = tup(ū)η_r`. The **computed answers** are `Ans(p(ū)) = { η_r | ⟨r, 0⟩ a success leaf of 𝒯(p(ū)) }`, a set of substitutions on the query variables; several success leaves may determine the same answer substitution. Templates (for `all`) are applied to answer substitutions afterwards and are not part of the search.

**Declarative semantics.** The reference model for pure code is a many-sorted least Herbrand model, **indexed by a world**. Which terms are values of a type depends on the names that exist: `c` is a value of type `ch(int)` only if `c : ch(int) ∈ Δ`. For a name context `Δ`, the universe at type `τ` is `Val_Δ(τ) = { v | ·;Δ ⊢ v : τ }` (names and set values are atomic constants; equality is identity of values), and the model is written `M_{Cls,Δ}`; `M_Cls` abbreviates it when `Δ` is fixed by the context, which for a query issued by a task is the world of the current state. There is no global supply of names behind this: names are allocated at runtime and typed by `Δ` only. The universes grow with the world, `Val_Δ(τ) ⊆ Val_Δ'(τ)` for `Δ ⊆ Δ'`, and so does the model; Theorem 5(f) states that a larger world adds no facts about the values of a smaller one. Name-free types have the same universe in every world, so for the constant-only predicates of §3.6 the index is immaterial. A built-in has a **fixed interpretation** `⟦b⟧`, not defined by clauses (§1.8). By (B1) it consists of name-free values and is the same in every world. For `member`:

```
⟦member⟧ = { (v, V) | V a set value, v ∈ V }
```

`M_{Cls,Δ}` is the least set of ground atoms over the universes `Val_Δ(τ)` of the closed types, typed by the signatures (for a predicate with type parameters: by some closed instance of its signature), that contains `b(v̄)` for every built-in `b` and every `v̄ ∈ ⟦b⟧` and is closed under the ground instances of the pure clauses (including table clauses), where a ground unification `v₁ = v₂` in a body holds iff `v₁` and `v₂` are the same value. Equivalently, `M_{Cls,Δ}` is the least fixpoint of the immediate-consequence operator of `Cls` over the base facts `⟦b⟧`. S-BUILTIN is the operational counterpart of `⟦b⟧`: the call is realized, so its inputs are values, and the rule produces exactly one branch per completion; the equations of the branch for `w̄ⱼ` hold under a grounding exactly when the grounding maps the call to the tuple of `⟦b⟧` with those outputs.

*Negated calls and aggregates: the perfect model.* For a program with negated calls or aggregates the model is built level by level (§1.6); the program is stratified, so the levels exist. Let `M⁻¹` be the set of the built-in atoms `b(v̄)`, `v̄ ∈ ⟦b⟧`. For `n ≥ 0`, `Mⁿ` is the least set of ground atoms that contains `Mⁿ⁻¹` and is closed under the ground instances of the clauses of the predicates of level `n` (the tables among them, at level 0), where in the body of an instance

- a negated atom `¬q(v̄)` holds iff `q(v̄) ∉ Mⁿ⁻¹`, and
- an aggregate `(v = agg{z̄:τ̄ | q(ū)})`, with values for its group and the value `v` for its destination, holds iff the set `S = { z̄γ | γ assigns values of Val_Δ(τ̄) to z̄, and q(ū)γ ∈ Mⁿ⁻¹ }` is finite, `agg(S)` is defined, and `v` is that value.

`M_{Cls,Δ}` is `Mⁿ` for the highest level `n`. In both conditions `q` is a built-in or has a level below `n`, so they are fixed before level `n` is built; the closure is then monotone and each `Mⁿ` is a least fixpoint, as before. `Mⁿ` adds atoms of predicates of level `n` only, so the two conditions may equally be read in `M_{Cls,Δ}` itself: a ground negated atom holds iff its atom is not in the model. This is the *perfect model* of a stratified program, and it is two-valued: every ground atom is in it or not. For a program without negated calls and aggregates every predicate has level 0 and `M⁰` is the least model defined above. An aggregate over an infinite `S` holds for no value, so its clause instance derives nothing; operationally the search for it diverges, and no wrong answer arises.

**Reference traversal (exhaustive iterator).** The depth-first enumeration of a query is defined independently of who consumes it. An *iterator configuration* is a pair `(Ξ, Y)` of a search stack and the finite sequence `Y` of answer substitutions yielded so far. Its steps are:

```
(D-STEP)    Ξ ⇝ Ξ',  head of Ξ is not an answer:     (Ξ, Y)  ↦  (Ξ', Y)
(D-YIELD)   (⟨r, 0⟩ :: Ξ, Y)  ↦  (Ξ, Y · η_r)          η_r = mgu(tup(ū), r) restricted to vars(ū)
```

A configuration `([], Y)` has no step. `↦` is deterministic up to variant equivalence of stacks, and the yielded sequence `Y` is determined uniquely (Lemma 6), so each query has exactly one **reference traversal**, up to `≐` on its stacks,

```
D₀ ↦ D₁ ↦ D₂ ↦ …        D₀ = ([⟨tup(ū), p(ū) . 0⟩], ε)
```

which is either finite, ending in some `([], Y)` (the iterator is *exhausted*), or infinite. `Dₖ = (Ξₖ, Yₖ)` denotes its k-th configuration. The exhaustive iterator is the object that Theorem 5(c) describes; `all` runs it to exhaustion, while `once` and `if` consume only its first answer and then discard it (§3.5).

### 3.5 Queries from effectful code

Let `H` be one of `once p(ū) . P`, `if p(ū) then P₁ else P₂`, or `(d = all(t : p(ū))) . P`. In all three cases the search starts from the root of `𝒯(p(ū))`, with `r₀ = tup(ū)`. For `all`, the template `t` is not part of the search; it is applied to each answer substitution when the answer is collected.

```
(R-QUERY)      ⟨H, run⟩ → ⟨H, srch([⟨r₀, p(ū) . 0⟩], ∅)⟩

(R-SEARCH)     Ξ ⇝ Ξ',  head of Ξ is not an answer:  ⟨H, srch(Ξ, A)⟩ → ⟨H, srch(Ξ', A)⟩

(R-ONCE-YES)   θ = mgu(tup(ū), r):  ⟨once p(ū) . P, srch(⟨r, 0⟩ :: Ξ, A)⟩ → ⟨Pθ, run⟩
(R-ONCE-NO)    ⟨once p(ū) . P, srch([], A)⟩ raises fail

(R-IF-YES)     θ = mgu(tup(ū), r):  ⟨if p(ū) then P₁ else P₂, srch(⟨r, 0⟩ :: Ξ, A)⟩ → ⟨P₁θ, run⟩
(R-IF-NO)      ⟨if p(ū) then P₁ else P₂, srch([], A)⟩ → ⟨P₂, run⟩

(R-ALL-ANS)    η = mgu(tup(ū), r):
               ⟨(d = all(t : p(ū))) . P, srch(⟨r, 0⟩ :: Ξ, A)⟩ → ⟨(d = all(t : p(ū))) . P, srch(Ξ, A ∪ {tη})⟩
(R-ALL-DONE)   θ = mgu(d, A):  ⟨(d = all(t : p(ū))) . P, srch([], A)⟩ → ⟨Pθ, run⟩
(R-ALL-FAIL)   d, A not unifiable:  ⟨(d = all(t : p(ū))) . P, srch([], A)⟩ raises fail
```

In R-ALL-DONE, `mgu(d, A)` is `[d ↦ A]` if `d` is a variable and the identity if `d` is a set value equal to `A`; if `d` is a different set value, R-ALL-FAIL applies. In R-ONCE-YES and R-IF-YES the mgu always exists, because `r` is an instance of `tup(ū)` whose fresh variables are disjoint from the task's.

**What leaves a search.** Bindings made during a search to variables that do not occur in `ū` stay inside the search. `once` and `if` export the first answer substitution (`θ` above). `all` does not export its answer substitutions: no binding made by any answer is applied to the continuation (as in Prolog's `findall`). The continuation is affected in exactly one way, through the unification of the destination `d` with the collected set. That unification is an ordinary one and may bind any variable occurring in `d`, including a variable that also occurs in `ū`; the destination is allowed to be, or to alias, a query variable. For a predicate `p : −set(int)` with no clauses, `x = all(0 : p(x))` collects `A = {}` and binds `x` to `{}`. So the guarantee is "no answer substitution escapes", not "the variables of `ū` are unchanged". The same holds for `tabled all` and `@gpu all`.

**Collected sets.** By well-modedness every answer `r` is ground on the output positions, and (all) requires the variables of `t` to be ground after the query, so every `tη` collected by R-ALL-ANS is a value and `A` is a set of values. Distinct answers may project to the same `tη`; `A` is a set, so it records the value once. This matches R-TAB-ALL and R-GPU-ALL, which also compute `{ tη | … }`.

`if` commits to the **first** answer, like Prolog's soft-cut-free if-then-else (`->`). If the depth-first search diverges before finding an answer, the task keeps taking R-SEARCH steps forever.

### 3.6 GPU bulk queries

A pure predicate `p` is **GPU-eligible** if `p` is a table, or `p` is declared by `pred` and `p` and every `pred` reachable from it are *flat*; *reachable* is through the atoms of clauses, in calls, negated calls and aggregates. Three notions come first.

- A **row type** is a closed type that is a base type; or an *enumeration*, a data type all of whose constructors are constants; or a *record type*, an instance of a data type each of whose constructors is a constant or takes arguments of base types and enumerations only. `pair(node, int)` and `option(int)` are record types; `list(int)` and `pair(node, set(int))` are not. Row types are name-free.
- A **relation position** of a signature is a `+` position whose type is `set(ρ)` for a row type `ρ`. In a clause, the parameter at a relation position is a **relation parameter**.
- A **computing built-in** is a built-in other than `member` that has an output and whose types, at the instance of the call, are all base types: the arithmetic of `int` and `rat`, and whatever else the table of §1.8 has between base types.

A `pred` is **flat** if its signature is closed, each of its `+` positions is a relation position, and each of its clauses is built from the following goals and no others. A *simple term* is a constant, or a variable that is not a relation parameter.

1. `∃`, and equations between simple terms;
2. a call of a table or of a flat `pred`, in which every relation position holds a relation parameter of the clause and every other position a simple term;
3. a call of a test whose arguments are simple terms;
4. `member(t, s)`, where `s` is a relation parameter and `t` is a **row pattern**: a simple term if the element type of `s` is a base type or an enumeration; a constant, or a constructor applied to simple terms, if it is a record type;
5. a call of a computing built-in whose arguments are simple terms;
6. a negated call whose atom is one of 2 to 5;
7. an aggregate whose atom is one of 2 and 4 and whose destination is a simple term.

Goals of the forms 5 and 7 **create values**, and may occur only in the clauses of a predicate whose group (§1.9) is **not recursive**: a group of one predicate that does not use itself.

So a flat predicate has outputs, and relations as inputs. A relation parameter occurs only where the clause reads it as a table (4, and 6 and 7 over 4) or passes it on (2); it is never compared, measured or taken apart otherwise (§2.6, N55). No term of a flat clause builds a value: the constructors in a row pattern take the elements of a relation apart, and at a record type a pattern is required, so that the columns of a predicate hold constants only. A predicate that is GPU-eligible in v0.11 (all outputs, function-free, tests as its only built-ins) is flat, with no relation position and with goals of the forms 1 to 3 only. Negation needs no condition of its own here: (p-not) already requires every argument of a negated call to be ground (§2.4), which is the safety condition of Datalog with negation, and stratification (§1.6) puts the negated predicate in an earlier component. Nor does an aggregate: its atom is a negative use, so the relation it ranges over is complete before the clause is evaluated.

**Relation instances.** Fix a GPU-eligible `p` and set values `V̄` for its relation positions (the empty tuple if it has none). A **relation instance** is `q[W̄]`: a table or flat predicate `q` reachable from `p`, with set values `W̄` for its relation positions. `q[W̄]` *uses* `q'[W̄']` if a clause of `q` contains an atom of `q'`, in a call, a negated call or an aggregate, whose relation arguments become `W̄'` when the relation parameters of the clause are replaced by `W̄`. `Inst(p[V̄])` is the set of relation instances reachable from `p[V̄]` through *uses*. It is finite: the relation arguments of an atom are relation parameters of its clause, so every `W̄` that occurs consists of components of `V̄`. A **component** is a strongly connected component of `Inst(p[V̄])`. The predicates of a component lie in one group of the program, so no member of a component uses a member negatively, and a clause with a goal that creates values belongs to a component of one instance that does not use itself.

**Extensions.** The components are taken in an order in which each comes after those it uses. For a component `C`, let `E` be the set of atoms `q'[W̄'](ā)` with `ā ∈ Rel(q'[W̄'])` for the instances of the components that `C` uses, which are defined already. The **immediate-consequence operator** `T_C` maps a set `I` of atoms of the instances of `C` to the set of atoms `q[W̄](ōγ)` such that `q[W̄] ∈ C`, `q(ȳ) :- G` is a clause of `q` (for a table, a row clause), `ō` are its parameters at the output positions, `γ` maps the relation parameters to `W̄` and every other variable of the clause, parameters and `∃`-variables, to a value of its type that contains no name, and every goal of `Gγ` holds:

- an equation holds iff it relates identical values;
- an atom `q'[W̄'](ā)` of a call holds iff it is in `I`, if `q'[W̄'] ∈ C`, and iff it is in `E` otherwise;
- an atom `b(ā)` of a test or a computing built-in holds iff `ā ∈ ⟦b⟧`;
- `member(tγ, W)` holds iff `tγ ∈ W`;
- a negated call holds iff its atom does not; the atom is never one of `C`, so this is read in `E`, in `⟦b⟧` or in `W`;
- an aggregate `(d = agg{z̄:τ̄ | A})` holds iff, for `S = { z̄γ' | γ' agrees with γ outside z̄, and Aγ' holds }`, `agg(S)` is defined and is `dγ`; again `A` is not an atom of `C`, and `S` is finite because `E` and `W̄` are.

`T_C` is monotone in `I`, since `I` is consulted positively only. Its least fixpoint is finite and is reached after finitely many rounds (Lemma 7). Define

```
Rel(q[W̄]) = { ā | q[W̄](ā) ∈ lfp(T_C) }   for q[W̄] ∈ C            ext(p)(V̄) = Rel(p[V̄])
```

and write `ext(p)` when `p` has no relation position. `ext(p)(V̄)` is finite and computable bottom-up, every element of it is a tuple of constants, and it agrees with the reference model of §3.4 in every world `Δ`: `ā ∈ ext(p)(V̄)` iff the atom of `p` with `V̄` at the relation positions and `ā` at the others is in `M_{Cls,Δ}` (Lemma 7, §4.2). For a predicate that is GPU-eligible in v0.11 the definition gives the `ext(p)` of v0.11: its instances are its reachable predicates, and `T_C` is the operator `T_p` of v0.11 taken one component at a time.

*Why the extensions are finite.* A recursive component creates no value: its clauses have goals of the forms 1 to 4 and 6 only, so every value in an atom it derives is a constant of its clauses, a value of an atom of `E`, or a component of an element of a relation argument. These form the finite **domain** of the component, the active domain of v0.11 taken per component, and the fixpoint is reached within the atoms over it. A component that creates values consists of one instance that does not use itself, so `T_C` does not consult `I` and `lfp(T_C) = T_C(∅)`: each clause is applied once to finite relations, a computing built-in has finitely many completions at each input (B2), and an aggregate has one value. The example that kept arithmetic out of eligible predicates until v0.11, `n(x) :- n(y) . int::add(y, 1, x) . 0`, creates a value in a recursive group and stays excluded (§2.6, N52).

*Variables whose sort has no constant.* In `T_C`, a clause instance needs a value for every variable. Because locals must be grounded (§2.4), each variable of a well-moded flat clause is pinned, in any instance whose body holds, to a value of a call atom, to a component of an element of a relation, to a constant written in the clause, or to the one result of a computing built-in or of an aggregate at values pinned before it; a test and a negated call bind nothing. No variable is ever free to range over a sort. If nothing can pin a variable of a clause, the clause has no instance and contributes nothing, which is correct: the same clause has no successful derivation in §3.4 either. Equality-only existential variables, the one case where the two readings could differ, are excluded statically.

```
(R-GPU-ALL)    A = { tη | ā ∈ ext(p)(in(ū)),  η = mgu(out(ū), ā) exists },  θ = mgu(d, A)
               ⟨(d = @gpu all(t : p(ū))) . P, run⟩ → ⟨Pθ, run⟩
(R-GPU-FAIL)   A as above,  d, A not unifiable:  ⟨(d = @gpu all(t : p(ū))) . P, run⟩ raises fail

(R-TAB-ALL)    A = { tη | ā ∈ ext(p)(in(ū)),  η = mgu(out(ū), ā) exists },  θ = mgu(d, A)
               ⟨(d = tabled all(t : p(ū))) . P, run⟩ → ⟨Pθ, run⟩
(R-TAB-FAIL)   A as above,  d, A not unifiable:  ⟨(d = tabled all(t : p(ū))) . P, run⟩ raises fail
```

In both rules `in(ū)` are the relation arguments of the query. They are values, because the query is realized (§3.4), and they are the `V̄` at which the extension is taken; `out(ū)` are the other arguments. For a predicate without relation positions `in(ū)` is empty, `out(ū)` is `ū`, and the rules are those of v0.11. A relation argument is an ordinary set value: a task may have received it on a channel, collected it with a query, or changed it with `set::insert` and `set::diff`, and two queries with two different sets are two unrelated questions. This is how a program holds knowledge that changes. There is no fact store, and nothing that one task does can change the answer to a query of another (§6, item 4).

`tabled all` and `@gpu all` have identical rules: both are defined by the model of §3.4, not by its search, and both complete in one step. They differ only in where the implementation evaluates them (§5). The name "GPU-eligible" is kept for the fragment, but it is equally the precondition of `tabled all` on the CPU.

**Backend obligation (GPU soundness axiom).** The rules above define what `@gpu all` *means*. They are not a description of any engine, and nothing in this specification proves that an engine satisfies them. The obligation on an implementation is end to end: for every well-typed task at `d = @gpu all(t : p(ū))`, the step the implementation performs is the one R-GPU-ALL / R-GPU-FAIL prescribes. That comprises four things, each of which a backend can get wrong independently:

1. the table it computes for `p` at the relation arguments of the query equals `ext(p)(V̄)` (compiling clauses into relational kernels: joins, selections, semi-naive iteration within a component, anti-joins for negated calls, grouped reductions over sets of tuples for aggregates, and exact arithmetic for computing built-ins, §5), where a test, `min` and `max` select by the canonical order `≺` of the constants themselves and not by an order of their internal codes, unless the two agree;
2. rows are matched against the query arguments by unification, so constants select and a repeated variable such as `p(x, x)` selects only rows with equal components;
3. the result is the *set* `{ tη | … }`: distinct rows with the same projection contribute one element, and the set is a canonical set value (§1.3);
4. the destination is unified with that set: a fresh variable is bound, an equal set value succeeds without effect, and any other value makes the task raise `fail`, with all the consequences of R-ERROR (the `err(fail)` label and the poisoning of the futures the task owns).

The same obligation applies to `tabled all` on the CPU. §5.1 states how conformance is tested.

### 3.7 Fairness

Fairness is a property of executions with actors (§3.1), stated per task occurrence. Executions are the paths of identified configurations of §3.1, in which an identity is never reused, so an identity `i` denotes one task occurrence for the whole execution; the definition is given on those and is invariant under a renaming of identities applied to the whole execution. An execution is **fair** if for every identity `i`:

- **(i) weak fairness for running tasks.** It is not the case that from some point on, `i` is present in every state with status `run` or `srch`, has in every one of those states an enabled transition with actor `i` other than an environment input `c?v`, and no later step has actor `i`. (A task whose only transitions are inputs waits on the environment, which has no obligation to act.)
- **(ii) strong fairness for waking.** It is not the case that from some point on, `i` is present and suspended in every state, R-WAKE for `i` is enabled in infinitely many of those states, and no later step is R-WAKE with actor `i`. (Strong fairness is needed because a resource can become available and be taken by a competing task repeatedly.)

- **(iii) eventual notice.** No channel is the target of infinitely many R-SEND steps that are taken while it is abandoned. (At an abandoned channel that is not plainly abandoned, R-SEND and R-SEND-GONE are both enabled, §3.3; a sender that keeps sending there eventually takes the second.)

All three clauses constrain infinite executions only. A finite maximal execution (§3.2) is fair: a halted one because R-HALT applies only when nothing else is enabled, a waiting one because its last state has only input transitions, so no task has an enabled non-input step and no R-WAKE instance is enabled. Fairness never forces an input, so a waiting execution is a legitimate fair behaviour, and so is an infinite execution in which the environment is silent from some point on. The clauses are vacuous for an identity that eventually disappears. Liveness statements in §4 are about fair executions. Rules themselves make no fairness choices. Fairness is nevertheless not optional for an implementation: a conforming implementation must produce only fair executions, and §5 states what its scheduler must do for that.

**Why occurrences.** Fairness cannot be read from the sequence of states and labels. Take two tasks with the same process `spin(0) . 0` (§4.3). Every R-PROC step of either one leads from the state back to itself, so the execution that alternates between the two tasks and the execution that only ever runs the first produce the same infinite sequence of states, taken as multisets, and of `τ` labels. The first is fair and the second is not: in the second, the other occurrence stays in `run` with an enabled step and never acts. With identities the two executions differ in their actors, and only in those.

**What fairness does and does not give.** Clause (ii) guarantees *waking*: the task returns to status `run`. It does not guarantee *service*. A woken task must still take its own R-RECV or R-SEND step, and between the wake and that step a competitor may take the message or the mailbox slot; the task then re-suspends by R-RECV-EMPTY or R-SEND-BLK. Clause (i) does not help, because it only covers an occurrence that *stays* in status `run` or `srch`, and this one does not. A fair execution can therefore wake a receiver or a blocked sender infinitely often without it ever receiving or sending: fairness as defined here does **not** exclude starvation on channels. Wait queues are not FIFO either; R-WAKE may pick any eligible task. Starvation in this sense is a property of infinite fair executions and is the subject of §6, item 1b. It is unrelated to deadlock (§4.4), which is a reachable state with a finite witnessing execution; no fairness assumption, however strong, removes or adds a deadlock.

Futures are different because their condition is stable. Once `Φ(φ) ≠ None` it stays so, so R-WAKE for a `waitf(φ)` task stays enabled until taken, the woken task's R-WAIT-READY or R-WAIT-ERR step stays enabled until taken, and no competitor can consume a future's value. In a fair execution every waiter on a resolved future therefore proceeds; this is the only liveness fact used in §4 (Theorem 3(c)). It says nothing about whether an unresolved future will be resolved. No theorem or remark in this specification claims that a suspended receiver or sender is eventually served.

Three conditions added in v0.13 are stable in the same way, and are used in the same way. A channel that is **closed** stays closed (Lemma 11), so R-WAKE for a task in `waitc(c)` stays enabled until taken, and the woken task then receives a message that was left, or takes R-RECV-END, R-ON-END or R-ON-ERR; it cannot suspend again, because R-RECV-EMPTY needs a channel that is not closed. A channel that is **abandoned** stays abandoned, so a blocked sender is woken and then fails by R-SEND-GONE. A task that is **doomed** stays doomed, so it is woken if it is suspended and then removed by R-KILL, its only step. In a fair execution, therefore, every receiver at a closed channel, every sender at an abandoned one and every member of a failed group proceeds; and a group that has failed ends, and reports, once its members have been removed. Nothing is claimed about how soon.

### 3.8 Example 1: futures and channels

```
data atom = done
Ext: out : ch(pair(int, atom))          pair is the prelude type (§1.9)

P₀ = (νφ:int)(νc:atom, 2)( (φ! := 42) . c⟨done⟩ . 0
                          | wait φ(x) . c(y) . out⟨pair(x, y)⟩ . 0 )
```

Typing: (newf) puts `φ!` into `Π`, and (par) gives it to the left component, which uses it exactly once.

```
⟨∅, ∅, {⟨P₀, run⟩}⟩
→ R-NEWF       Φ = {φ ↦ None}
→ R-NEWC       M = {c ↦ (ε, 2)}
→ R-PAR        T₁ = (φ! := 42) . c⟨done⟩ . 0      T₂ = wait φ(x) . c(y) . out⟨pair(x,y)⟩ . 0
→ R-WAIT-SUSP  T₂ : waitf(φ)
→ R-BIND       Φ(φ) = Some(42)
→ R-WAKE       T₂ : run
→ R-WAIT-READY T₂ = c(y) . out⟨pair(42, y)⟩ . 0
→ R-RECV-EMPTY T₂ : waitc(c)
→ R-SEND       M(c) = (done, 2)
→ R-END        T₁ removed
→ R-WAKE       T₂ : run
→ R-RECV       T₂ = out⟨pair(42, done)⟩ . 0
—out!pair(42,done)→ (R-OUT)   T₂ = 0
→ R-END        T = ∅
—✓→ (R-HALT-✓) ⊥        completed trace: out!pair(42,done) ✓, no err label, so the execution is successful
```

### 3.9 Example 2: search and bulk queries

```
data node = a | b | c | d
Ext: report : ch(set(node))

table edge : −node × −node          rows (a,b), (b,c), (c,d)
pred  path : −node × −node
path(x, y) :- edge(x, y) . 0
path(x, y) :- (∃z:node) edge(x, z) . path(z, y) . 0

P₀ = (∃s:set(node)) (∃y:node) (s = @gpu all(y : path(a, y))) . report⟨s⟩ . 0
```

`path` is GPU-eligible (all-output, function-free, depends only on a table). `ext(path) = {(a,b),(a,c),(a,d),(b,c),(b,d),(c,d)}`, so R-GPU-ALL unifies `s` with `{b, c, d}` in one step, and the program emits `report!{b,c,d}`. Replacing `@gpu all` by `all` produces the same output after a finite depth-first search (Theorem 4).

### 3.10 Example 3: a server that spawns a handler per request

```
data req = get(ch(int))
Ext: out : ch(int)

proc handle : +req × +int
handle(m, n) :- (∃r:ch(int)) (m = get(r)) . r⟨n⟩ . 0

proc server : +ch(req) × +int
server(inbox, n) :- inbox(m) . spawn handle(m, n) . server(inbox, n) . 0

proc client : +ch(req)
client(inbox) :- (νreply:int, 1) inbox⟨get(reply)⟩ . reply(v) . out⟨v⟩ . 0

P₀ = (νinbox:req, 4) spawn server(inbox, 7) . spawn client(inbox) . spawn client(inbox) . 0
```

Typing. In `server`, the receive makes `m` ground, so both actuals of `spawn handle(m, n)` are ground and (spawn) applies; the recursive call is typed by (proc) under the unchanged context. In `handle`, unifying the ground `m` with `get(r)` grounds `r`, which the send needs. No promise occurs, so every `Π` is empty. A request carries its reply channel as an ordinary ground value; channel names can be sent, write capabilities cannot.

Execution. After R-NEWC, three R-SPAWN steps leave four tasks: the server, two clients, and the initial task, now `0`, which ends by R-END. Each client creates its reply channel and sends a request. For each request the server takes R-RECV, then R-SPAWN, which creates a handler task, then R-PROC for the recursive call, and is back at `inbox(m)`. Each handler sends `7` on its reply channel and ends; each client receives it, emits `out!7` and ends. Six tasks exist in the course of the run (the initial task, the server, two clients and two handlers), and only one of them, the initial task, is written as a process in `P₀`; no `|` occurs anywhere. Every run has the visible events `out!7 out!7`.

The server then suspends on its empty inbox by R-RECV-EMPTY. It is the only task left, nothing can wake it, and the state is deadlocked in the sense of §4.4: the completed trace of every run is `out!7 out!7 δ`, error-free and not successful. An idle server whose clients are gone is not distinguishable from a deadlock under the present definitions; telling the two apart, or shutting the server down when its last client ends, needs channel closing (§6, item 2). Until then a server must be stopped by a message.

Two variations show what `spawn` does and does not add.

- *Unbounded population.* If the requests come from the environment, as in `pump(k) :- src(x) . spawn work(x) . pump(k) . 0` for an `Ext` channel `src`, the number of tasks created is determined by the input, not by the program text.
- *Results through futures.* A task can delegate the obligation to resolve a future when it creates the delegate: `(νφ:int) spawn fill(φ!) . wait φ(r) . out⟨r⟩ . 0` (§2.6, N9). Until v0.12 it could not hand `φ!` to the server above, which is already running, and that is why the clients of this example send a reply channel. Since v0.13 the request channel may have the type `ch(req ; prom(int))` and a client may send `φ!` with its request (§1.2; §5.3, B38). The difference is what the client is told: a reply channel gives no guarantee that a reply ever comes, whereas an unresolved future always has a live owner: the task that holds its capability must bind it or move it on before it can end, the future is poisoned if that task fails, and it is poisoned as well if the capability is left in a mailbox that nobody will read (Theorem 3(c)). That is absence of orphaned promises, not a promise of an answer; an owner that waits or runs forever resolves nothing.

---

## 4. Metatheory

**Standing hypotheses.** Every lemma and theorem of this section is about a fixed program `⟨D, Cls, Tab, P₀⟩` that is **well-formed and well-typed** in the sense of §1 and §2: the declarations `D` are well-formed (symbol classes disjoint, handwritten clauses headed by `pred` and `proc` symbols only, reserved words respected, set element types name-free, type parameters and recursive groups as §1.9 requires, stratification as §1.6 requires, `Ext` payload types external), every pure clause is well-typed and well-moded (§2.4), every procedure clause is well-typed under `Δ₀` (§2.5), every table row consists of constants of the declared column types, and `P₀` is well-typed. These hypotheses are not repeated in the individual statements, but the statements are false without them: the rules look clauses up in `Cls` and `Tab` and trust them. Statements about *steps and executions* additionally assume a well-typed state (§4.1), and say so: a typing judgment for a process constrains that process only, whereas what a step delivers to it comes from the mailboxes, the future store and the environment.

**Type parameters.** The statements below were written for programs without type parameters and are read as follows. A state, its world `Δ`, the contexts under which its tasks and search branches are typed, and the types written in the binders of its processes and search goals contain **closed** types only (§4.1). Wherever a statement or a proof uses "the signature" of a predicate, procedure, constructor or built-in at a call or in a term, it means the instance at which that call or term is typed; and wherever it uses the fact that a clause is well-typed, it means the clause at that instance, with the instance substitution applied to its context and to the types in its binders, which is well-typed by Lemma 10(a). A fresh variant in R-PROC or S-CALL is a variant of that instance. With this reading the lemmas and theorems hold as stated, by the proofs given: no proof uses that a term has only one type, which `{}` already did not have in v0.9, and no rule of §3 has a premise about a type. Lemma 10 is the only addition. As everything in this section it is a sketch and not mechanized.

**Proof order.** The lemmas are numbered by topic, not by dependency. The order in which they are proved, each step using only earlier ones, is:

1. Lemma 10(a) to (c), which concern types and declarations only; then the static lemmas: 1, 2, 3, 4(i), 4(ii), 4(iv) and 9 (among them 4(ii) first, then Lemma 1, which uses it, then 4(i), which uses both), together with their analogues for the pure judgment `⊢ₚ`, which have the same proofs without `Π`, with one exception: composition for pure goals is Lemma 2ₚ, proved separately (its part (o) first), because (p-exists) adds the bound variable to the obligation and (exists) does not;
2. Lemma 5, the branch invariant for every node (by its finite path) and for *any* finite sequence of search moves from a realized root, where a search move is an S-rule step or the removal of a top answer. It uses step 1 only; in particular it does not assume that the traversal is unique, and its inductions are on the length of a path or of a finite sequence of moves, never on the search tree, which may be infinite;
3. Lemma 6(a) and (b), determinism up to variants, from Lemma 5 and disjoint dispatch;
4. only now is the reference traversal well-defined (§3.4), and Lemma 8 (I1 to I3, frontier and enumeration) is proved for it, using Lemmas 5 and 6(a), (b). With the traversal, **configuration typing is well-defined** (§4.1): its search invariant says that a search status is a prefix of the reference traversal, so no statement that assumes a well-typed state can come before this step;
5. Lemma 4(iii). It is the one part of Lemma 4 that is not static: it is about a step of a task in a well-typed state, so it needs step 4 for its hypothesis to make sense, and it uses Lemma 5 for the rules R-ONCE-YES and R-IF-YES;
6. Lemma 6(c) and Theorem 5, from Lemma 8; Lemma 7 is independent of 2 to 5 (it is about the model);
7. subject reduction (Theorem 1), then the results about executions, which use it along the execution (Corollary 1.1 on procedure return, Theorems 2 and 3), and Theorem 4.

In particular procedure *expansion* (Lemma 4(iv)) is a static fact used by Theorem 1, and procedure *return* (Corollary 1.1) is a consequence of Theorem 1; expansion does not need the return result.

**By levels.** In a program with negated calls or aggregates, steps 2 to 6 are carried out by induction on the level (§1.6). The search relation for the queries of level `n` is defined from the reference traversals of the levels below (§3.4), and the cases of S-NOT and S-AGG in the round for level `n` use Lemma 6(c) and Theorem 5 for those levels. Each round is the argument given below, with the two rules added where the statements say so. Steps 1 and 7 are not affected. Among the static lemmas, (p-not) and (p-agg) are treated like (p-call): neither changes `O`, (p-not) continues under its own context, and (p-agg) continues under `Γ ⊕ g(t)`, the context of an equation with a ground side. Lemma 10(a) has one more rule with a side condition on a type, (p-agg), and `int`, `rat` and the name-free types stay what they are under an instance substitution.

**Ends, capabilities in messages and groups.** The statements below were written for states without these and are read as follows. A *name* at a channel position is `c`, `c⁺` or `c⁻` (Lemma 9: a ground value of type `snd(μ)` is `c⁺` and one of type `rcv(μ)` is `c⁻`, for a `c : ch(μ) ∈ Δ` outside `Ext`). The *owners* of capabilities are the tasks, the messages in the mailboxes and the groups (§4.1), where earlier text says "owner task". A *step* is a rule of §3 followed by settling (§3.1). With this reading:

- *Static lemmas.* (send), (group) and the capability binders of (recv) and (on) are treated as (spawn) and as the parameters of a clause are: a send or a group moves entries of `Π` out of the continuation, and a receive adds promise variables that are fresh for both contexts, so mixed contexts stay well-formed (§2.1). Capability substitution (Lemma 2(i)) now also replaces the binders of a receive, at R-RECV; it is injective on them because the capabilities of one message are pairwise distinct (§4.1). Lemma 2(iii) holds with the extended `fwc` of §3.3: in a task of a state, `fwc(P) = dom Π`.
- *Theorem 1.* R-SEND moves `Π_msg` from the task to the mailbox and R-RECV moves the capabilities of the first message to the receiver, at the types that `Δ ⊢ M` records; R-GROUP moves one capability to the new group. In each case the owners stay pairwise disjoint with the same union. Settling keeps the equation: a group that ends resolves the future whose capability it held, and an emptied queue poisons exactly the futures whose capabilities it held, so both sides lose the same entries. R-ERROR and R-KILL poison `fwc(P) = dom Πᵢ`, as before. The else-branch of `on` is typed by the second premise of (on), and a value `std::done` or `std::failed(⌜e⌝)` has the type `std::outcome` that `Δ` gives the future of a group. Marks on mailboxes and on groups carry no type.
- *Theorem 2.* A task at a send or a receive on `c ∈ dom M` has a step in every case: the queue is full or not, empty or not, and the channel is abandoned or not, closed or not, marked or not; the rules R-SEND, R-SEND-BLK, R-SEND-GONE, and R-RECV, R-RECV-EMPTY, R-RECV-END (for `on`: R-ON-RECV, R-ON-EMPTY, R-ON-END, R-ON-ERR) cover the cases. They exclude one another except in one place: at an abandoned channel that is not plainly abandoned, R-SEND and R-SEND-GONE both apply (§3.3). `group` has R-GROUP, which like R-SPAWN has no premise but a fresh `h`. A doomed task in status `run` or `srch` has R-KILL. So the statement holds as it stands, with `caught(e)` among the program labels.
- *Corollary 1.1* is about a call that returns normally and is not affected: a task that is killed, or that fails at the end of a stream, does not return.
- *Theorem 4.* The three designated tasks have the same free names, so the same channels are closed and abandoned on all sides, and the auxiliary task `Ω` of part (c) keeps the free names of the task it replaces, as it keeps its capabilities, and its place in its group: a divergent search holds its ends for ever, and its group never ends unless a member fails, in which case `Ω` is killed like the task it stands for.
- *Theorem 5(e).* A search reads no shared state. Whether a channel is closed is not something a pure goal can ask.

### 4.1 Configuration typing

- `Δ ⊢ Φ` iff `dom Φ ⊆ dom Δ`, every `φ ∈ dom Φ` has `φ : fut(τ) ∈ Δ`, and every `Φ(φ) = Some(v)` has `·;Δ ⊢ v : τ`.
- `Δ ⊢ M` iff every `M(c) = (q, κ)` has `c : ch(τ ; prom(σ₁),…,prom(σₙ)) ∈ Δ` (`n ≥ 0`), `|q| ≤ κ`, and every message of `q` is `⟨v ; φ₁!,…,φₙ!⟩` with `v` a value, `·;Δ ⊢ v : τ`, pairwise distinct `φᵢ`, and `φᵢ : fut(σᵢ) ∈ Δ`. The **capabilities of `M`** are the `φᵢ! : prom(σᵢ)` of all messages of all queues.
- `Δ ⊢ 𝔾` iff `𝔾` is finite; following parents from any group reaches `⊤`; every group has at least one member task or lies above one that has; every `𝔾(h) = (·, φ!, ·)` has `φ : fut(std::outcome) ∈ Δ`; `grp(i) ∈ dom 𝔾 ∪ {⊤}` for every task; and every group below a marked group is marked. The **capabilities of `𝔾`** are these `φ! : prom(std::outcome)`.
- A task `⟨P, s⟩` is typed under `Δ` with promise context `Π` iff all of the following hold:
  1. *Process.* `∅;Γ;Δ;Π ⊢ P` for some `Γ` that maps every variable of `P` to a `ᵘ` type, where **every type is closed**: the types in `Γ` and `Π`, and every type written in `P` (in `(∃x:τ)`, `(νc:τ,κ)` and `(νφ:τ)`). A process with a type parameter in a binder is the body of a clause, not the process of a task.
  2. *Status coherence.* The status matches the head of `P`:
     - `s = waitf(φ)` only if `P = wait φ(x) . P'`;
     - `s = waitc(c)` only if `P = k(x ; ȳ) . P'` or `P = on k(x ; ȳ) then P' else Q`, with `base(k) = c` and `c ∈ dom M`;
     - `s = blk(c)` only if `P = k⟨t ; w̄⟩ . P'` with `base(k) = c` and `c ∈ dom M`;
     - `s = srch(Ξ, A)` only if `P` is a query form `H` of §3.5 (`once`, `if` or `all`; never `tabled all` or `@gpu all`, which have no search state).
  3. *Search invariant.* If `s = srch(Ξ, A)` and `H` has query `p(ū)` (and, for `all`, template `t`), then the status is a **finite prefix of the reference traversal** of `p(ū)` (§3.4): there is a `k` such that, up to variant equivalence `≐` of stacks (§3.4),
     - for `all`: `Ξ = Ξₖ` and `A = { tη | η occurs in Yₖ }`;
     - for `once` and `if`: `Ξ = Ξₖ`, `Yₖ = ε` and `A = ∅` (these forms leave the search at the first answer, so no answer has been yielded yet).

     The query of a task typed as in 1 is realized under a closed context, and the traversal takes its clause variants at closed instances (§1.7), so every type written in a goal of `Ξₖ` is closed; no separate condition on `Ξ` is needed.

  The invariant relates a search status to its issuing query *and* to the work the search has actually done. It excludes `⟨once one(1) . 0, srch([⟨tup(2), 0⟩], ∅)⟩`, because `⟨tup(2), 0⟩` occurs in no configuration of the traversal of `one(1)`. It also excludes `⟨once loop(x) . P, srch([], ∅)⟩` for `loop(x) :- loop(x) . 0`: the traversal of `loop(x)` is infinite and never has an empty stack, although that status has no stack entries and no success leaf unaccounted for. Describing a status by its frontier and its collected answers alone cannot distinguish an exhausted subtree from an unvisited divergent one; requiring a traversal prefix can.

  *The invariant is declarative, not a decision procedure.* "Agrees with some configuration `Dₖ` of the reference traversal" quantifies over `k`, and whether a given candidate status has such a `k` is not decidable in general (§4.5, R19). The invariant is used in proofs about reachable states, and source type checking never sees a search status. A validator of states uses the witnessed form that follows.

  *Witnessed search statuses.* A validator therefore does not search for `k`; it carries the answer. A **witnessed** status is `srch(Ξ, A)` together with a proof-only component, the configuration `D = (Ξ_D, Y_D)` of the reference traversal that justifies it (equivalently the index `k`, from which `D` is recomputed). R-QUERY creates the witness `D₀ = ([⟨tup(ū), p(ū) . 0⟩], ε)`. R-SEARCH advances it by D-STEP and R-ALL-ANS by D-YIELD; the rules that leave status `srch` (R-ONCE-YES, R-ONCE-NO, R-IF-YES, R-IF-NO, R-ALL-DONE, R-ALL-FAIL) discard it. The check after a transition is local and total: one step of the reference traversal from the previous witness, then a comparison of `Ξ` with `Ξ_D` up to `≐` and of the collected answers with `Y_D` in the way the invariant prescribes for the query form. It needs no search and always terminates. A step by S-NOT or S-AGG is the one exception: its premise is about the traversal of another query. Its first two cases have a finite certificate, the prefix of that traversal up to its first answer or up to its exhaustion, and a validator replays the certificate step by step, each step being checked as above; certificates nest to a depth of at most the number of levels. The third case has no finite certificate and needs none: a search that is inside a sub-traversal that does not end stands, at every moment, at the configuration that the step to itself keeps, and an executable model that runs the sub-traversal one step at a time may count each of those steps as one such step. In R19, the witness of `once probe(c₀)` after `k` steps has a non-empty stack as long as the simulation has not halted, so the candidate `srch([], ∅)` is a failed comparison at once. The witness is bookkeeping in the sense of the tracked call of Corollary 1.1: it does not influence any rule, and erasing it gives an ordinary execution. Uniqueness needs a **starting condition**. An execution that starts in a state with no task in status `srch`, in particular an execution of a program from its initial state, has exactly one witnessed lifting: every witness is created by an R-QUERY step of the execution, and from there the traversal is deterministic up to `≐` (Lemma 6). The same holds for an execution that starts in a witnessed state, that is, with an initial witness supplied for each search status. It does **not** hold for an arbitrary state that is already searching: a status can agree with several configurations of the traversal, since the collected answers are compared as a set while `Yₖ` is a sequence with multiplicity (§4.5, R21). The declarative invariant is not affected, as it asks only that some `k` exist. A witnessed state is well-typed iff its erasure is well-typed **with that `k`**; so the witnessed check is sound for the declarative invariant, and on states reached by execution from a state without search statuses it is also complete. A validator that is handed a searching state without a witness cannot recover one in general (R19) and need not find a unique one (R21); it must be given the witness.

  Three facts about every configuration `Dₖ = (Ξₖ, Yₖ)` of a reference traversal follow by induction on `k` and are used below (Lemma 8). Stack entries are node *occurrences* of `𝒯(p(ū))`, identified by their paths (§3.4); two entries may show the same label `⟨r, G⟩` and are still different nodes. **(I1)** every entry of `Ξₖ` is a node of `𝒯(p(ū))` and is a well-moded branch in the sense of Lemma 5(d); so its first component is a well-typed instance of `tup(ū)`, a ground one if the entry is an answer, and a call at the head of its goal has values in its input positions. **(I2)** the entries of `Ξₖ` are pairwise distinct occurrences, none an ancestor of another (no path is a prefix of another), listed in left-to-right order (increasing lexicographic order of paths). **(I3)** every node of `𝒯(p(ū))` to the left of `Ξₖ` (smaller than the first entry in that order and not an ancestor of an entry) has a finite subtree that the traversal has completely visited, `Yₖ` lists the answer substitutions of the success leaves to the left of `Ξₖ` in left-to-right order, one entry per leaf occurrence (so the same substitution may be listed more than once), and every other success leaf is an entry of `Ξₖ` or a descendant of one. **Exhausted case.** If `Ξₖ = []` there is no first entry, and by definition *every* node of `𝒯(p(ū))` is to the left of the stack. (I3) then says: the whole tree is finite and has been completely visited, and `Yₖ` lists the answer substitution of every success leaf of the tree, in left-to-right order and with multiplicity, one entry per leaf occurrence; the last clause is vacuous. Even a one-row query ends in a configuration `([], Y)` with `Y` nonempty. This is the case in which `all` exposes its result (R-ALL-DONE fires on the empty stack, after R-ALL-ANS has consumed the yields), and in which `once` and `if` report that there is no answer, so it is the case of (I3) that the results about query forms actually use (Lemma 6(c), Theorem 5).
- `S = ⟨Φ, M, T⟩` is **well-typed** under `Δ`, written `Δ ⊢ S`, iff `Φ`, `M` and `Δ` are **finite maps**, every type in `Δ` is closed, `dom Δ = dom Φ ∪ dom M ∪ Ext`, `dom M ∩ Ext = ∅`, `Δ` agrees with `Δ₀` on `Ext`, `T` is finite, `Δ ⊢ Φ`, `Δ ⊢ M`, `Δ ⊢ 𝔾`, every task `Tᵢ` is typed under `Δ` with some `Πᵢ`, the `Πᵢ`, the capabilities of `M` (one set for each message) and the capabilities of `𝔾` are pairwise disjoint, and their union is exactly `{φ! : prom(τ) | Φ(φ) = None and Δ(φ) = fut(τ)}` (**ownership invariant**: every unbound future has exactly one owner, which is a task, a message in a queue, or a group, and the owner holds the capability at the **payload type** that `Δ` gives the future. The second condition is part of the equation and is not implied by the rest: `Δ ⊢ Φ` constrains only the bound entries of `Φ`, so without it a state in which `Δ(φ) = fut(int)` and a task holds `φ! : prom(string)` would count as well-typed, and that task could bind `φ` to a string which a waiter then reads as an integer. No execution of a program reaches such a state, since (newf) introduces both entries with one type, but Theorem 1 ranges over all well-typed states.)

**Finite allocation.** The stores and the world of a well-typed state are finite: `Φ` and `M` are partial maps with finite domain, `Ext` is finite because a program declares finitely many environment channels, and so `dom Δ` is finite; the contexts `Γ` and `Π` of a task are finite as well. Names and variables are drawn from countably infinite sets, so a fresh name and a fresh variable always exist. This is a condition, not a remark, because Theorem 1 ranges over all well-typed states and not only over reachable ones. If infinite maps were admitted, let `M` contain every channel name but one, and let two tasks have the process `(νc:int,1) 0`. Both type-check, each using the remaining name for its binder. After one of them has allocated it by R-NEWC, the other has no name left with which to derive (newc), which requires `c ∉ dom Δ`, and no rule applies to it, so both preservation and progress fail. No execution of a program constructs that state, since each step allocates at most one name; finiteness is what excludes it from the statement.

The GPU engine contributes no component to `S`: R-GPU-ALL is atomic and `ext(p)(V̄)` is a function of the (immutable) program and of the relation arguments of the query, which are values. A batch pending in the implementation (§5) corresponds to tasks that are still in status `run` at an `@gpu all` head, so there is no GPU runtime state to constrain.

`Δ₀ ⊢ ⟨∅, ∅, {⟨P₀, run⟩}⟩` holds for every well-typed program, with `Π = ∅` (P₀ creates its futures itself).

### 4.2 Lemmas

**Mixed contexts.** A judgment `O;Γ;Δ;Π ⊢ P` has a *mixed context*: value variables in `Γ`, promise variables in `pv(Π)`, disjoint (§2.1). Every lemma below that changes a context must produce a well-formed mixed context again, so each states its compatibility condition. The conditions are of two kinds. A **value substitution** (Lemmas 1, 3 and 4(i)) is the identity on `pv(Π)` and its range mentions value variables only: if the result is typed under `Γ'`, then `dom Γ' ∩ pv(Π) = ∅`. A **capability substitution** (Lemma 2(i)) is the identity on value variables, and the promise variables in its range are not value variables of `Γ`. In a runtime task `pv(Π) = ∅`, because R-PROC has replaced every promise variable by a concrete `φ!`, and all these conditions hold trivially; they matter for the open judgments of clause bodies, which is where Lemma 4(iv) and Corollary 1.1 use the lemmas.

**Definition (Action of a substitution on a context).** Lemma 1 and every later use of `Γθ` and `Oθ` refer to this definition and to nothing else.

*Admissible substitutions.* Let `Γ` be a value context and `Δ` a name context. A substitution `θ` is **admissible for `Γ`** (under `Δ`) if

- (A1) `dom θ ⊆ dom Γ`;
- (A2) `θ` is idempotent and introduces no variable: `vars(xθ) ⊆ dom Γ ∖ dom θ` for every `x ∈ dom θ`;
- (A3) `θ` is type-preserving: if `Γ(x) = τᵐ` then `Γ;Δ ⊢ xθ : τ`.

`mgu(t₁, t₂)` always denotes an idempotent most general unifier whose variables are among those of `t₁` and `t₂`. For `Γ;Δ ⊢ t₁ : τ` and `Γ;Δ ⊢ t₂ : τ` it satisfies (A1) and (A2) by this convention and (A3) by the standard argument for many-sorted unification with occurs-check, so it is admissible for `Γ`. A value substitution `[x ↦ v]` with `·;Δ ⊢ v : τ` and `Γ(x) = τᵐ` is admissible as well. Write `xθ = x` for `x ∉ dom θ`.

*The context `Γθ`.*

- **Domain.** `dom Γθ = dom Γ ∖ dom θ`: the *residual variables*. A variable that `θ` eliminates has no entry; by (A2) every variable in the image of `θ` is residual, so no variable of `Pθ` is left untyped.
- **Type.** A residual variable keeps its type: if `Γ(z) = τᵐ` then `Γθ` assigns `z` the same `τ`. By (A3), wherever `z` occurs in an image `xθ` it occurs at a position of its own type.
- **Mode.** Groundness propagates forward through images: `z` is `ᵍ` in `Γθ` iff there is an `x ∈ dom Γ` that is `ᵍ` in `Γ` with `z ∈ vars(xθ)`. Taking `x = z` shows that a residual variable that was ground stays ground. A residual variable is `ᵘ` only if it is `ᵘ` in `Γ` and occurs in the image of no ground variable.
- **Obligation.** `Oθ = ⋃ { vars(xθ) | x ∈ O }`, as in Lemma 4(i). By (A2), `Oθ ⊆ dom Γθ`.

For `Γ = {x : intᵍ, y : intᵘ}` and `θ = [x ↦ y]`, a representative of `mgu(x, y)`, this gives `Γθ = {y : intᵍ}`: `y` is in the image of the ground `x`. Keeping the mode `ᵘ` that `Γ` attached to `y` would be wrong, because `out⟨x⟩ . 0` is typable under `Γ` and its image `out⟨y⟩ . 0` needs `y` ground. The other representative, `θ' = [y ↦ x]`, gives `Γθ' = {x : intᵍ}`; the two results differ by the renaming that relates the representatives, in line with tasks being identified up to renaming of their variables (§3.1).

*Facts (each by unfolding the definition).* For `θ` admissible for `Γ`:

- (F1) *Terms.* If `Γ;Δ ⊢ t : τ` then `Γθ;Δ ⊢ tθ : τ`. By induction on `t`, the variable case being (A3) together with the Type clause.
- (F2) *Groundness.* If `gr_Γ(t)` then `gr_Γθ(tθ)`: a variable of `tθ` lies in `vars(xθ)` for some `x ∈ vars(t)`, and `x` is ground in `Γ`.
- (F3) *Marking commutes.* `(Γ ⊕ g(t̄))θ = Γθ ⊕ g(t̄θ)`: on both sides `z` is ground iff it lies in the image of a variable that is ground in `Γ` or occurs in `t̄`. Hence `(Γ ⊕ g(out(ū)))θ = Γθ ⊕ g(out(ūθ))` for (query), (proc) and the `all` forms.
- (F4) *Unification marking is monotone, not equal.* `Γθ ⊕ [t₁θ = t₂θ]` marks at least the variables that `(Γ ⊕ [t₁ = t₂])θ` marks. If one side is ground under `Γ`, its image is ground under `Γθ` by (F2), so both contexts are the `g`-marked ones and are equal by (F3). If neither side is ground under `Γ`, the second context is `Γθ`, and the first is `Γθ` or more. It can be strictly more: for `Γ = {x : intᵘ, z : intᵘ}` and `θ = [x ↦ 0]`, the side `x` of `x = z` is not ground under `Γ`, but its image `0` is ground under `Γθ`, so the first context marks `z` and the second does not.
- (F5) *Binders.* If `x ∉ dom Γ` is not in `dom θ` and not in the image of `θ`, then `θ` is admissible for `Γ, x:τᵐ` and `(Γ, x:τᵐ)θ = Γθ, x:τᵐ`.
- (F6) *Obligations.* If `O ⊆ {x | Γ(x) = τᵍ}` then `Oθ ⊆ {z | Γθ(z) = τᵍ}`, by the Mode clause; and `(O ∪ {x})θ = Oθ ∪ {x}` for `x` as in (F5).
- (F7) *Mixed contexts.* `dom Γθ ⊆ dom Γ`, so `dom Γθ ∩ pv(Π) = ∅` whenever `dom Γ ∩ pv(Π) = ∅`.

*Relation to all-`ᵘ` contexts.* Configuration typing (§4.1) and the branch invariant (Lemma 5) require contexts that assign only `ᵘ`. By the Mode clause:

- (U1) `Γθ` is all-`ᵘ` iff `θ` maps every `ᵍ` variable of `Γ` to a variable-free term. In particular, if `Γ` is all-`ᵘ`, so is `Γθ`, for every admissible `θ`.
- (U2) If `Γ` is all-`ᵘ` and `θ = mgu(t₁, t₂)`, then `(Γ ⊕ [t₁ = t₂])θ` is all-`ᵘ`. If neither side is ground under `Γ`, the context is `Γθ` and (U1) applies. Otherwise one side, say `t₁`, is ground under the all-`ᵘ` context `Γ`, hence variable-free; then `t₂θ = t₁θ = t₁` is variable-free, so `θ` maps every variable of `t₂` to a variable-free term. These are exactly the variables that `⊕` marked ground, so (U1) applies. This is the step that returns a runtime task to an all-`ᵘ` context after R-UNIFY and a branch after S-UNIFY, and it holds for either representative of the mgu.
- (U3) The same holds for a continuation context of the form `Γ ⊕ g(t̄)` when `t̄θ` is variable-free, which covers the destination of the `all` forms (unified with a set value) and the outputs of `once` and `if` (matched against a ground answer instance, Lemma 5).

In terms of realizations: if `ρ : Γ ⇒ Γ'` and a step applies a substitution `θ` admissible for the residual context `Γ'`, the residual context after the step is `Γ'θ`, which is all-`ᵘ` by (U1), and `ρ ; θ` realizes the continuation context over `Γ'θ` (Lemma 4(iii)). Lemma 3 is the same construction for a single parameter, `θ = [y ↦ t]`, with the variables of `t` added to the context first.

**Lemma 1 (Substitution).** If `O;Γ, x:τᵐ;Δ;Π ⊢ P` and `·;Δ ⊢ v : τ`, then `O∖{x};Γ;Δ;Π ⊢ P[x ↦ v]`. More generally, if `θ` is admissible for `Γ` (definition above; in particular `θ = mgu(t₁, t₂)` for `Γ;Δ ⊢ t₁ : τ` and `Γ;Δ ⊢ t₂ : τ`), then `O;Γ;Δ;Π ⊢ P` implies `Oθ;Γθ;Δ;Π ⊢ Pθ`, with `Γθ` and `Oθ` as defined above, the binders of `P` being chosen apart from `dom θ` and from the image of `θ`. The first statement is the case `θ = [x ↦ v]`: `v` has no variables, so the modes of the remaining variables are unchanged and `Oθ = O ∖ {x}`. The same holds for the pure judgment: `O;Γ;Δ ⊢ₚ G` implies `Oθ;Γθ;Δ ⊢ₚ Gθ`.

*Proof.* Induction on the typing derivation, generalized over `O` and `Γ`; each case uses only the facts (F1) to (F7) and, in one place, Lemma 4(ii), whose proof does not use this lemma. Term premises `Γ;Δ ⊢ t : τ` carry over by (F1) and groundness premises `gr_Γ(t)` by (F2). Then, by the last rule:

- (end), (p-end): the premise `O ⊆ {x | Γ(x) = τᵍ}` carries over by (F6).
- (send), (bind): the context of the continuation is `Γ`; apply the induction hypothesis.
- (recv), (wait), (exists), (p-exists): the continuation is typed under `Γ, x:τᵐ` with `x` fresh, chosen apart from `θ`; by (F5) the induction hypothesis gives the premise under `Γθ, x:τᵐ`, and the freshness condition `x ∉ dom Γθ ∪ pv(Π)` holds by (F7). For (p-exists) the obligation is `Oθ ∪ {x}` by (F6).
- (unify), (p-unify): the induction hypothesis types the continuation under `(Γ ⊕ [t₁ = t₂])θ`. The rule asks for it under `Γθ ⊕ [t₁θ = t₂θ]`. By (F4) the second context marks at least as much as the first, and sometimes more, so this is the only case that is not a plain commutation. If one side is ground under `Γ`, the two contexts are equal. If neither is, the induction hypothesis is under `Γθ`, and Lemma 4(ii) lifts it to `Γθ ⊕ [t₁θ = t₂θ]`, which only marks more.
- (query), and with it (once), (if), (p-call): `Γθ;Δ ⊢q p(ūθ) ⇒ Γθ ⊕ g(out(ūθ))`, and that context is `(Γ ⊕ g(out(ū)))θ` by (F3); the else-branch of (if) continues under `Γθ`.
- (all), (gpu): the query as before; the template is ground under `Γ₁θ` by (F2); the continuation context is `(Γ ⊕ g(d))θ = Γθ ⊕ g(dθ)` by (F3).
- (proc), (spawn): value actuals by (F1) and (F2), promise actuals untouched; the continuation context of (proc) is `(Γ ⊕ g(out(ē)))θ = Γθ ⊕ g(out(ēθ))` by (F3), that of (spawn) is `Γθ`.
- (par), (newc), (newf): the same `Γ` in the premises; `ν`-bound names are chosen apart from the names in the image of `θ`.

Value substitutions do not touch `Π`: `θ` is the identity on `pv(Π)` because `dom θ ⊆ dom Γ`, and the result is a well-formed mixed context by (F7). *Closure:* the grammar of §1.5 is closed under substitution of well-typed terms for variables, because every position where a free variable may occur admits an arbitrary term of the variable's type: term positions (`t`, `ū`, templates, destinations `d`) trivially, and channel/future positions `k` because the only terms of type `ch(τ)` or `fut(τ)` are variables and names. The variables of `k(x)`, `wait k(x)` and `∃x` are binders and are never substituted; promise variables are not in `Γ`.

**Lemma 2 (Promise substitution and composition).** (i) Let `O;Γ;Δ;Π ⊢ B`, and let `ρ` be a *capability substitution for `Π`*: a function from `dom Π` to write capabilities that maps each promise variable of `dom Π` to a capability of the same type and is the **identity on the concrete capabilities** `φ!` of `dom Π`. If `ρ` is **injective on the whole of `dom Π`** and compatible with `Γ` (no promise variable in its range is in `dom Γ`: `pv(Πρ) ∩ dom Γ = ∅`), then `O;Γ;Δ;Πρ ⊢ Bρ`, where `Πρ = { ρ(w) : prom(τ) | w : prom(τ) ∈ Π }` has exactly as many entries as `Π`. Injectivity on the promise variables alone is not enough, because an image may collide with a capability that is already in the context (§4.5, R22). The call-site discipline of (proc) supplies the required injectivity: the body's context `Π₀` consists of promise variables only (clause bodies contain no literal names, and capabilities created by a `ν` inside the body are bound, not in `Π₀`), the actuals `wᵢ` are pairwise distinct, so `ρ = [ȳ ↦ w̄]` is injective on `dom Π₀`; and `Π_args` is disjoint from the continuation's `Π`, so the images do not collide with any capability the continuation holds, which is what (ii) needs. Compatibility with `Γ` holds because the actuals come from the caller's context, which is a well-formed mixed context.

(ii) *Composition.* Let `B` be a sequential body with a derivation of `O;Γ;Δ;Π_B ⊢ B`. Its **normal exits** are the (end) leaves of that derivation, one for each occurrence of `0` in `B`; let exit `l` be typed `O;Γ_l;Δ_l;∅ ⊢ 0`, where `Γ_l` extends `Γ` by the variables bound in `B` on the path to `l` and marks more variables ground, and `Δ_l` extends `Δ` by the names bound on that path. Different exits generally have different contexts: the branches of an `if` ground different variables and bind different locals, and nothing requires them to agree. Let `P` be a continuation whose free **value** variables are in `dom Γ`, whose **obligation set is in scope at entry**, `O_P ⊆ dom Γ`, and whose free **promise** variables are supplied by its own linear context, i.e. are in `pv(Π_P)`; they are not in `Γ`. The condition on `O_P` is not implied by the one on free variables, because an obligation need not occur in `P` (§4.5, R9). Requiring `O_P ⊆ dom Γ` excludes the case, and then no binder of `B` can be in `O_P`, since binders are fresh for `Γ` (§2.1). The use for procedure expansion satisfies the condition: there `O_P` is the obligation of the judgment for the call, which is well-formed. Let `dom Π_B ∩ dom Π_P = ∅`, let `pv(Π_P)` be disjoint from `dom Γ` and from the variables bound in `B` (so that `Γ_l` and `Π_P` form a mixed context at every exit), and assume the side conditions of §1.7 (after α-renaming `B`; `vars(P)` there includes the promise variables of `P`). If `P` is typable **at every normal exit**, i.e. `O_P;Γ_l;Δ_l;Π_P ⊢ P` for every `l`, then `O_P;Γ;Δ;Π_B, Π_P ⊢ B ▹ P`. The hypothesis is one typing of `P` per exit, each under that exit's own context; a single context "at the end of `B`" does not exist in general. A sufficient condition, and the one used for procedure calls, is `O_P;Γ';Δ;Π_P ⊢ P` for a `Γ'` that every `Γ_l` refines (same variables of `P`, at least as many marked ground): then each exit typing follows by Lemma 4(ii) and weakening of `Δ`. The hypothesis is syntactic: it covers every `0` of `B`, whether or not a run can reach it.

(iii) If `O;Γ;Δ;Π ⊢ P` (well-formed, so `dom Γ ∩ pv(Π) = ∅` and no binder of `P` shadows a variable of `Γ` or `Π`, §2.1), then the **free** write capabilities of `P` (`fwc(P)` of §3.3, together with its free promise variables) are exactly `dom Π`. Capabilities bound by a `(νφ:τ)` inside `P` are introduced by (newf) and are not in `Π`.

**Lemma 2ₚ (Pure obligations and pure composition).** The pure judgment needs its own composition lemma. Lemma 2(ii) does not carry over by deleting `Π`, because (exists) leaves `O` alone and (p-exists) adds the new variable to it: in `B ▹ G` the continuation `G` ends up *under* the pure existentials of `B`, so it must be typed with their variables as additional obligations. (§4.5, R14).

(o) *Obligations may be extended by ground variables.* If `O;Γ;Δ ⊢ₚ G` and `X ⊆ {x | Γ(x) = τᵍ}`, then `O ∪ X;Γ;Δ ⊢ₚ G`. *Proof.* Induction on the derivation, generalized over `O`, `Γ` and `X`. Every premise of a rule types its continuation under a context that has the same variables as `Γ` or more and marks at least as many of them ground (`⊕` only marks, and (p-exists) adds a variable), so `X` is still a set of ground variables there and the induction hypothesis applies; for (p-exists) it gives the premise with obligation `(O ∪ {x}) ∪ X`, which is the one required. At (p-end), `O ⊆ {x | Γ_l(x) = τᵍ}` holds by assumption and `X` consists of ground variables, so the union is included as well. (The converse direction, removing obligations, is immediate from (p-end).)

(p) *Pure composition.* Let `B` be a pure goal with a derivation of `O_B;Γ;Δ ⊢ₚ B`. Its **normal exits** are the (p-end) leaves, one for each `0` of `B`; let exit `l` have the context `Γ_l`, which extends `Γ` by the `∃`-variables `L_l` of `B` bound on the path to `l` and marks more variables ground. By (p-exists) and (p-end), every variable of `L_l` is ground in `Γ_l`. Let `G` be a continuation whose free variables are in `dom Γ`, with an obligation set `O_G ⊆ dom Γ`, and assume the side conditions of §1.7 (the `∃`-variables of `B` do not occur in `G`). If `O_G;Γ_l;Δ ⊢ₚ G` for every exit `l`, then `O_G;Γ;Δ ⊢ₚ B ▹ G`. *Proof.* Induction on `B`, generalized over `Γ` and `O_G`. `B = 0`: `B ▹ G = G`, and the only exit has `Γ_l = Γ`. `B = (t₁ = t₂) . B'` and `B = q(ū') . B'`: the exits of `B` are those of `B'`, whose derivation starts under the continuation context of the rule, which extends nothing and only marks; the induction hypothesis for `B'` and the same rule give the claim. `B = (∃z:τ) B'`: `B ▹ G = (∃z:τ)(B' ▹ G)`, and (p-exists) requires `O_G ∪ {z};Γ, z:τᵘ;Δ ⊢ₚ B' ▹ G`. Apply the induction hypothesis to `B'` with the obligation `O_G ∪ {z}`, which is in scope in `Γ, z:τᵘ`. Its premise is `O_G ∪ {z};Γ_l;Δ ⊢ₚ G` at every exit `l` of `B'`; the assumption gives `O_G;Γ_l;Δ ⊢ₚ G`, the variable `z` is in `L_l` and therefore ground in `Γ_l`, and (o) with `X = {z}` gives exactly the typing required. The obligation `O_B` of the body does not appear in the conclusion: it is discharged at the exits of `B`, which is what makes the exit contexts ground enough for `G`.

As in Lemma 2(ii), a sufficient condition is one typing `O_G;Γ';Δ ⊢ₚ G` under a context that every `Γ_l` refines, by Lemma 4(ii). Lemma 5(b) uses (p) for S-CALL, with `B` the instantiated clause body and `G` the rest of the goal.

**Definition (Realization).** Let `Γ`, `Π` be a mixed context. A realization is a **context-indexed map**: a finite map `ρ` whose domain is exactly `dom Γ`, assigning a term to each variable of `Γ`. It has no action outside `dom Γ`; `Pρ` replaces the free occurrences of the variables of `dom Γ` in `P` and nothing else, so promise variables, which are not in `dom Γ`, are untouched. The application is **capture-avoiding**: before `ρ` is applied, the value binders of `P` (`∃`, receive and `wait`) are α-renamed apart from the variables in the range of `ρ`, hence, for `ρ : Γ ⇒ Γ'`, apart from `dom Γ'`. The typing of `P` only keeps its binders apart from `dom Γ` and `pv(Π)`; it says nothing about the residual context, so this renaming is a separate step. Statements about `Pρ` below refer to a representative of `P` whose binders are fresh for `dom Γ ∪ dom Γ' ∪ pv(Π)`. `ρ` *realizes* `Γ` over a residual context `Γ'` (under `Δ`, for `Π`), written `ρ : Γ ⇒ Γ'`, iff `Γ'` assigns only `ᵘ` modes, **`dom Γ' ∩ pv(Π) = ∅`**, and for every `x ∈ dom Γ`: if `Γ(x) = τᵍ` then `xρ` is a value with `·;Δ ⊢ xρ : τ`; if `Γ(x) = τᵘ` then `Γ';Δ ⊢ xρ : τ`. The condition on `Γ'` is what makes `Γ'`, `Π` a mixed context again. Without it a variable could be at once a value variable and a promise variable (§4.5, R6). When `Π` is not mentioned, as for runtime tasks, `pv(Π) = ∅`.

*Composition is domain-restricted.* A realization is not an ordinary substitution, and realizations are not closed under ordinary composition of substitutions: a runtime step applies a substitution `θ` to the residual variables, which are outside `dom Γ`. For `ρ : Γ ⇒ Γ'` and a substitution `θ` on the variables of `Γ'`, define

```
ρ ; θ   =   the map with domain dom Γ,   x ↦ (xρ)θ
```

i.e. `(ρθ)` restricted to `dom Γ`. The ordinary composite `ρθ` would also act on residual variables that the updated context does not contain (§4.5, R5). When a rule extends the context by a binder `y`, the map is extended by an entry for `y`. What `θ` does to variables outside the context is recorded in the process it was applied to, not in the realization. Intuitively `Γ` is the static view of a program point, `ρ` is what the run so far has substituted, and `Γ'` types the variables that are really still unbound.

**Lemma 3 (Parameter instantiation).** Let `O;Γ_B, y:τᵐ;Δ;Π ⊢ B` and let `t` be a term with `Γ;Δ ⊢ t : τ`, where `Γ` extends `Γ_B` by the variables of `t`, `dom Γ ∩ pv(Π) = ∅` (the variables of `t` are value variables, distinct from the promise variables of the body; at a call this holds because the clause is a fresh variant), and, if `m = g`, `gr_Γ(t)`. Then `O[y := vars(t)];Γ;Δ;Π ⊢ B[y ↦ t]`, where `O[y := vars(t)]` replaces `y` in `O` by the variables of `t`. In the instantiated derivation, every context that marked `y` ground marks all variables of `t` ground. *Sketch.* Induction on the derivation. A rule marks `y` ground only through `⊕ g(u)` or `⊕ [u₁ = u₂]` for terms containing `y`; after substitution the same rule instance marks every variable of `t`. Side conditions `gr(u)` with `y ∈ vars(u)` held because `y` was ground and hold afterwards because the variables of `t` are. This is a statement about typing derivations only: it does not say that `t` *is* ground.

**Lemma 4 (Mode soundness, relative to a realization).** The static judgment says nothing about an open process by itself: `x : intᵍ` types `out⟨x⟩ . 0` although `x` occurs in it. Groundness assumptions are always relative to the realization *at the program point where they are used*:
(i) *Instantiation at a program point, with residual obligation.* For a substitution `ρ` and an obligation set `O`, the **residual obligation** is `Oρ = ⋃ { vars(xρ) | x ∈ O }`: a variable that `ρ` maps to a value contributes nothing, and one that `ρ` maps to a term with variables contributes those variables. If `O;Γ;Δ;Π ⊢ P` and `ρ : Γ ⇒ Γ'` for `Π` (so `dom Γ' ∩ pv(Π) = ∅`), then `Oρ;Γ';Δ;Π ⊢ Pρ`, a judgment over the mixed context `Γ'`, `Π`. The case `O = ∅` gives `∅;Γ';Δ;Π ⊢ Pρ`, which is the form used for runtime tasks; the general form is the one used for the residual body of a procedure (Corollary 1.1), whose output obligation shrinks as the body binds its outputs: for `O = {x, y}` and `ρ = [x ↦ 7, y ↦ s(z)]`, `Oρ = {z}`. The same notation is used in Lemma 1 (`Oθ`) and Lemma 3 (`O[y := vars(t)]` is `Oρ` for `ρ = [y ↦ t]`). The side conditions `gr_Γ(t)` of the **last rule** of the derivation, i.e. those about the head action of `P`, which are checked under `Γ` itself, become "`tρ` is a value". (With `ρ = [x ↦ 5]`, the example gives `out⟨5⟩ . 0`.) Side conditions further inside the derivation are checked under the later contexts of the continuations (`Γ ⊕ g(…)`, and so on). They are **not** discharged by `ρ`; each is discharged by the realization at its own program point, which exists only once the run has reached that point, by (iii), (iv) and Lemma 5. For example, in `(∃x:int) once p(x) . out⟨x⟩ . 0` the condition `gr(x)` of the send belongs to the point after the query; at entry `x` is unbound and no realization of the entry context grounds it.
*Proof of (i).* This is not a direct instance of Lemma 1: a realization need not be admissible for its source context. `ρ = [x ↦ z]` realizes `{x : intᵘ}` over `{z : intᵘ}`, but it introduces `z`, which (A2) forbids, and when `Γ` and `Γ'` share a variable, as for `[x ↦ s(x)]`, it is not idempotent either. The bridge has three steps.

1. *Rename the source apart.* Choose for every `x ∈ dom Γ` a fresh copy `x̂`, distinct from all variables of `Γ`, `Γ'`, `pv(Π)` and the binders of `P`, and let `Γ̂`, `Ô`, `P̂` be `Γ`, `O`, `P` with each `x` replaced by `x̂`. Typing is invariant under a bijective renaming of free value variables, so `Ô;Γ̂;Δ;Π ⊢ P̂`.
2. *Weaken into the union.* `Γ̂` and `Γ'` have disjoint domains, and no variable of `Γ'` occurs in `P̂`. By (ii), `Ô;Γ̂, Γ';Δ;Π ⊢ P̂`. The union is a mixed context with `Π`, because `dom Γ' ∩ pv(Π) = ∅` is part of the definition of a realization.
3. *Substitute simultaneously.* Let `θ = [x̂ ↦ xρ | x ∈ dom Γ]`. It is admissible for `Γ̂, Γ'`: its domain is `dom Γ̂` (A1); its image mentions only variables of `Γ'`, which are outside its domain, so it is idempotent and introduces nothing (A2); and `Γ̂, Γ';Δ ⊢ xρ : τ` by the definition of a realization, with weakening for the values assigned to ground variables (A3). Lemma 1 gives `Ôθ;(Γ̂, Γ')θ;Δ;Π ⊢ P̂θ`. Here `P̂θ = Pρ` and `Ôθ = Oρ`. The context `(Γ̂, Γ')θ` has domain `dom Γ'` and the types of `Γ'`, and it is all-`ᵘ` by (U1): the ground variables of `Γ̂` are mapped to values, and `Γ'` has no ground variable. So it is `Γ'`, and the result is `Oρ;Γ';Δ;Π ⊢ Pρ`.

The claim about the head conditions is (F2) for this `θ`: a term that is ground under `Γ` has an image that is ground under the all-`ᵘ` context `Γ'`, hence variable-free. The dependencies are (ii), then Lemma 1, then (i); (ii) is proved by induction on the derivation and uses neither of the others.
(ii) *Monotonicity and weakening.* If `O;Γ;Δ;Π ⊢ P` and `Γ⁺` is `Γ` with some `ᵘ` entries changed to `ᵍ`, possibly extended by variables not occurring in `P`, then `O;Γ⁺;Δ;Π ⊢ P`. (No rule requires a variable to be unbound; see the remark on destinations in §2.5.) The same holds for the name context: if `Δ⁺` extends `Δ` by names that are not bound in `P` (α-rename otherwise), then `O;Γ;Δ⁺;Π ⊢ P`. A realization under `Δ` is a realization under `Δ⁺`.
(iii) *Steps that realize their continuation context.* This part is about a step of a task in a **well-typed state** `Δ ⊢ S` (§4.1): the values that R-RECV and R-WAIT-READY deliver have the right type because `Δ ⊢ M` and `Δ ⊢ Φ` hold, and those of R-IN by the environment contract; the process typing alone does not guarantee it. For the rules whose runtime step itself applies the substitution that the typing rule anticipates, the step preserves realization: if the rule types its continuation under an updated context `Γ̂` and the step of `Pρ` applies `θ`, then the **domain-restricted composite** `ρ ; θ` realizes `Γ̂`, with domain `dom Γ̂`; where the step instead supplies a value or a new variable for a binder, `ρ` is extended by an entry for that binder. The exact form for each kind of step, and the residual context in each, is given in (iii-b) below. It is not the ordinary composite `ρθ`, which in general also acts on residual variables outside `dom Γ̂`. These rules are: (recv), (wait) and R-IN, which substitute a value for the binder; (unify) with one side ground under `Γ`, where after `ρ` that side is a value and the mgu maps every variable of the other side to a ground term; R-ALL-DONE, R-TAB-ALL and R-GPU-ALL, which unify the destination with a set value; R-ONCE-YES and R-IF-YES, by Lemma 5; and (exists), which adds a fresh unbound variable.
*Freshness and lifting for (iii).* The statement above is about a representative of the step, and not every representative will do: a step may introduce a variable, the rules only ask that it be fresh for the running process `Pρ` (§3.1), and the residual context `Γ'` may contain variables that do not occur in `Pρ` (§4.5, R1). Part (iii) is therefore a **lifting** statement, in two parts:

- (iii-a) *Lifting.* For every step of a task with process `Pρ` under one of the rules listed, leading to a task `Q'`, there is a representative of the same step, by the same rule instance and leading to the same task `Q'` up to renaming of free variables, in which every variable the step introduces is **fresh for the residual context**, i.e. outside `dom Γ'`. Since the range of `ρ` is typed under `Γ'`, such a variable is outside the range of `ρ` as well. Of the rules listed only R-EXISTS introduces a variable (an mgu introduces none, by the convention before Lemma 1, and the other rules substitute values), so the lifting amounts to this: if R-EXISTS chose `x'`, choose instead an `x''` outside `dom Γ'` and outside the process; `dom Γ'` is finite, so one exists, and the two successors differ by the renaming `x' ↦ x''` of a free variable and are the same task.
- (iii-b) *Realization.* For a representative as in (iii-a), the realization of the continuation context `Γ̂` is obtained as follows. The three kinds of step differ in what happens to the residual context, and only the second applies a substitution to it.
  - *A value for a binder* (R-RECV, R-IN, R-WAIT-READY). The head is `k(x)` or `wait k(x)` with continuation `P₁`, typed under `Γ̂ = Γ, x:τᵍ`; the binder `x` is not in `dom Γ`, so `ρ` leaves it alone, and, by the capture-avoiding convention of the definition of realization, the representative is chosen with `x` **also outside `dom Γ'`**; the step replaces `x` by the delivered value `v` in `P₁ρ`. The **residual context is unchanged**, `Γ'`, and the new realization is `ρ` extended by the entry `x ↦ v`: `P₁ρ[x ↦ v] = P₁(ρ, x ↦ v)`. No substitution acts on `Γ'`. The value has type `τ` because the state is well-typed, or by the environment contract for R-IN. The freshness of `x` for `Γ'` is needed for the displayed equation, and typing does not provide it (§4.5, R11). (Equivalently: first extend the residual context by a fresh runtime copy of the binder, as for R-EXISTS, then apply the value substitution to it, which removes it again.)
  - *A unifier* (R-UNIFY; R-ALL-DONE, R-TAB-ALL and R-GPU-ALL, which unify the destination with a set value; R-ONCE-YES and R-IF-YES). The step applies a substitution `θ` to the process `Pρ`, and `θ` is admissible for `Γ'`. The residual context becomes `Γ'θ` (definition before Lemma 1), which is all-`ᵘ` by (U1), and the new realization is `ρ ; θ`.
  - *A new variable* (R-EXISTS). The residual context becomes `Γ', x'':τᵘ`, which is a context because `x'' ∉ dom Γ'`, and the new realization is `ρ` extended by `x ↦ x''`.

Uses of (iii), in Theorem 1 and in Corollary 1.1, are uses of (iii-a) followed by (iii-b); this is sound because every conclusion drawn from them is about the successor task, which does not depend on the representative. Corollary 1.1 needs the same discipline for its tracked tuple and states it separately, since the tuple is not a realization. Procedure expansion (iv) needs no lifting: the variables and names of the clause variant are bound in the expanded process, and bound variables are α-renamed apart from `dom Γ` by the typing rules themselves.

(iv) *Procedure expansion is not procedure return.* R-PROC is **not** among the rules of (iii). Let `Δ` be a **world** (§2.1; finite, like every context) and `O` an arbitrary obligation set. If `O;Γ;Δ;Π ⊢ q(ē) . P`, then `O;Γ;Δ;Π ⊢ (B ▹ P)[ȳ ↦ ē]` under the **same** `O`, `Γ` and `Δ`, hence the same realization: the step applies only the parameter substitution, so **R-PROC itself establishes no new caller binding**: every caller variable is exactly as bound after the step as before it. For `make : −int` with `make(y) :- (y = 7) . 0`, the step `make(x) . out⟨x⟩ . 0 → (x = 7) . out⟨x⟩ . 0` leaves `x` unbound; the result is typable under `x : intᵘ` because the instantiated body now carries the obligation to ground `x` before the continuation is reached. The post-call context `Γ ⊕ g(out(ē))`, under which (proc) types `P`, is guaranteed to be realized **by** the time the body returns normally (Corollary 1.1). Normal return is the point by which the outputs are ground, not the first point at which they can be. They may be ground earlier, and they may be ground before the call (§4.5, R17); Corollary 1.1 gives an upper bound on when groundness is reached and no lower bound.
The world premise is sufficient uniformly: clause bodies are typed under `Δ₀`, so every expansion is typable when `Δ ⊇ Δ₀`, by weakening (Lemma 4(ii)). It cannot simply be dropped, and it is not necessary for each individual expansion (§4.5, R18). Every `Δ` of a well-typed state is a world (§4.1), so Theorem 1 uses (iv) only where it holds. The statement is for arbitrary `O` because it is also applied to calls inside a procedure body that still carries the output obligation of an enclosing call (Corollary 1.1).
Runtime tasks are always in the instantiated form of (i): §4.1 types a task's process under an all-`ᵘ` context, in which `gr_Γ(t)` for the head action holds only if `t` is variable-free.
*Sketch.* (i) by induction on the derivation, using Lemma 1 for the substitution and (ii) where instantiation makes more terms ground than the static analysis assumed. For the obligation: at an (end) leaf the rule requires every `x ∈ O` to be ground in the leaf context. Either `x` was ground in `Γ` already, then `xρ` is a value and contributes nothing to `Oρ`; or `x` was marked ground on the way by some `⊕ g(u)` or `⊕ [u₁ = u₂]` with `x ∈ vars(u)`, and the same rule instance in the instantiated derivation marks every variable of `uρ`, hence every variable of `xρ`. So every variable of `Oρ` is ground at the corresponding leaf, as (end) requires. (ii) by induction: `gr` side conditions are monotone and (end) only requires groundness. (iii) by cases, as listed. (iv): write the call's linear context as `Π = Π', Π_args` as in (proc), and take the clause typing `O_q;Γ₀;Δ₀;Π₀ ⊢ B` with `O_q` the output parameters. Because `Δ` is a world, `O_q;Γ₀;Δ;Π₀ ⊢ B` by (ii). By Lemma 3 (once per value parameter; `+` actuals are ground under `Γ` by (proc)) and Lemma 2(i) for promise parameters, `O';Γ;Δ;Π_args ⊢ B[ȳ ↦ ē]` with `O' = vars(out(ē))`. At every (end) leaf of this derivation the context `Γ_leaf` has `O'` ground, so `Γ_leaf` is `Γ ⊕ g(out(ē))` with possibly more variables ground and with the locals of `B` added. (proc) gives `O;Γ ⊕ g(out(ē));Δ;Π' ⊢ P`, hence `O;Γ_leaf;Δ_leaf;Π' ⊢ P` by (ii), where `Δ_leaf` extends `Δ` by the names bound in `B` on the way to that exit. The compatibility conditions hold throughout: the caller's `Γ` and `Π', Π_args` form a mixed context, the fresh variant keeps the parameters and locals of `B` apart from both, so Lemmas 3 and 2(i) apply, and the free promise variables of `P` are in `Π'`, not in `Γ`, which is the form of continuation Lemma 2(ii) admits. This holds at each normal exit separately, whatever the other exits look like. Replacing each (end) leaf by its derivation of `P` (Lemma 2(ii), with the ▹ side conditions, which the fresh variant of the clause guarantees, keeping the parameters, action binders, locals and bound names of `B` apart from `P`) yields `O;Γ;Δ;Π', Π_args ⊢ (B ▹ P)[ȳ ↦ ē]` (in Lemma 2(ii), the obligation of the result is that of the continuation), i.e. typing under the original `O`, `Γ`, `Δ` and `Π`.

**Lemma 5 (Branch invariant for pure search).** Let `p(ū)` be a realized query under `Δ`. A branch `⟨r, G⟩` is **well-moded** if there are an obligation set `O` and a context `Γ` that assigns only `ᵘ` modes such that `O;Γ;Δ ⊢ₚ G`, `r` is a well-typed instance of `tup(ū)` under `Γ;Δ`, and `vars(r) ⊆ O`. (Under an all-`ᵘ` context "ground" means variable-free, as for runtime tasks.)
(a) *Root.* The root branch `⟨tup(ū), p(ū) . 0⟩` is well-moded, with `O = vars(ū)`.
(b) *Preservation.* If `⟨r, G⟩` is well-moded and not an answer, then exactly one S-rule applies to `⟨r, G⟩ :: Ξ`, whatever `Ξ` is, and for every choice of mgu representative and of fresh names every branch that the step puts in its place is well-moded. In particular a call at the head of `G` has values in its input positions (it is a realized query), so the completions of a selected built-in call are defined and S-BUILTIN is never stuck. A negated call at the head of `G` is ground and the group of an aggregate at the head of `G` consists of values, by (p-not) and (p-agg), so the query in the premise of S-NOT or S-AGG is realized and its reference traversal is defined (by the round for the lower level); that traversal yields an answer, or is exhausted without one, or is infinite without one, so exactly one case of the rule applies and neither rule is ever stuck. The branch `⟨r, G'⟩` that S-NOT puts in place is typed by the continuation premise of (p-not), under the same `O` and `Γ`. The branch `⟨r, (t = v) . G'⟩` of S-AGG is typed by (p-unify): `v` is a value of the result type (a number of elements; a sum of integers or of rationals; or a first component of an answer of the sub-search, which is a value of its type by this lemma for that search), and `Γ ⊕ [t = v]` is `Γ ⊕ g(t)`, the context of (p-agg). A divergent branch is put back unchanged.
(c) *Nodes.* Every node of `𝒯(p(ū))` is well-moded, by induction on the length of its path: the root by (a), and a child's label is one of the branches that an S-rule puts in place of its parent's, so (b) applies. This covers every node, also in an infinite tree, because every path is finite; no stack and no traversal order is involved.
(d) *Finite iterator prefixes.* Call a **search move** either an S-rule step `Ξ ⇝ Ξ'` or the **removal of an answer** at the top of the stack, `⟨r, 0⟩ :: Ξ ⟶ Ξ`, which is what D-YIELD and the consumers of §3.5 do. Every entry of every stack reachable from `[⟨tup(ū), p(ū) . 0⟩]` by a **finite** sequence of search moves is well-moded. S-rule steps alone do not suffice as the induction domain: `⇝` cannot consume an answer at the top of the stack, so a stack beyond the first answer (for a table with rows `1` and `2`, the stack that explores the second row) is reached only after a removal. Removal preserves the invariant trivially, since the remaining entries are unchanged. For an answer `⟨r, 0⟩` among the entries, `r` is ground, the answer substitution `η_r` maps every variable of `ū` to a value, and every variable introduced along the derivation of that branch (clause parameters and `∃`-variables) has been instantiated to a value.
(e) *Path witnesses.* Parts (a) to (d) type the *current* goal and the *current* instance `r` of the query tuple. That does not record what became of a local variable once it has disappeared from the goal, and for a ground query it records nothing at all (§4.5, R12). Soundness needs exactly that witness. It is recorded by a proof-only component, as in Corollary 1.1. A **branch with history** is `⟨r ; h ; G⟩`, where the *history tuple* `h` has one term for every variable introduced on the path so far: the variables of `ū`, and the fresh variable of every S-EXISTS step. (Clause parameters are replaced by the actuals of their call and introduce no variable.) At the root `h = vars(ū)`. S-EXISTS appends its fresh variable `x'` to `h`. S-UNIFY applies its mgu to `r`, `h` and `G` together. S-CALL and S-BUILTIN leave `h` unchanged. Fresh variables are chosen outside the typing context of the branch, hence outside `h`, and branches with history are identified up to a joint renaming of `r`, `h` and `G`; every search step has such a representative with the same successor up to `≐`, by the argument of Lemma 4(iii-a).

Let `π` be **any** finite path of `𝒯(p(ū))` from the root to a node, whether or not a depth-first traversal ever visits that node. Then:

- (e1) *Invariant.* The node at the end of `π` has a history `h` with `O;Γ;Δ ⊢ₚ G` as in the definition of well-moded, `vars(r) ∪ vars(h) ⊆ O`, and every entry of `h` typed under `Γ;Δ` at the declared type of its variable.
- (e2) *Grounding at a success leaf.* If `π` ends in a success leaf `⟨r ; h ; 0⟩`, then `O = ∅`, so `h` is variable-free: **every introduction** on `π`, of a query variable or of a local, has received a value of its own type in `Val_Δ`. The *path grounding* `σ_π` is the final history itself, **indexed by introductions and not by variable names**: an introduction is a position of `h`, that is, one of the query variables in their fixed order or one S-EXISTS step of `π`, and `σ_π` assigns to it the entry of the final `h` at that position. The entries at the positions of the query variables form the answer substitution `η_r` of the leaf.

  Names cannot serve as keys, because a name may be introduced more than once on a path (§4.5, R13). Positions are stable: an entry is created once, at its introduction, and is thereafter only instantiated.

  *Final instances.* Fix one representative of the path: a sequence of branches with history in which each step starts from the representative that the previous step produced, so that the names chosen along the path are used consistently. Let `t` be a term at a step `j` of `π` **all of whose variables are free in the branch at that step**: they occur in `r`, in `h`, or free in `G`. This includes every term of the action at the head of the goal, since the binders enclosing the head have been executed by then, and it excludes a term that still lies under an `∃` that S-EXISTS has not yet executed. For such a `t`, its **final instance** `t↓` is `t` with the unifiers of the S-UNIFY steps from `j` onward applied in order. This is well-defined whatever names are reused later, because a unifier that eliminates a variable is applied before any later introduction of the same name. At a success leaf `t↓` is variable-free, and for the variable chosen at an introduction, `↓` taken from the S-EXISTS step is the entry of `σ_π` at its position.

  `↓` is deliberately not defined for a term under an unexecuted binder (§4.5, R15). The witness for such a binder is the history entry at the position of its S-EXISTS step, and that is how (e3) refers to it.
- (e3) *Clause instances.* For every S-CALL step on such a path, with the call `q(ū')` as it stands at that step and the clause variant `q(ȳ) :- G_q` selected by the path, the path supplies a **well-typed ground instance** of that clause over `Val_Δ`: the head is `q(ū'↓)`, where `ū'` is at the head of the goal at that step, so its variables are free and `↓` is defined; in the body each parameter is replaced by the corresponding term of `ū'↓`, and each `∃` binder of `G_q` by the entry of `σ_π` at the position of the S-EXISTS step that consumed that binder on `π`. Bound variables of the body are never given to `↓`. Each binder occurrence of the variant is consumed by exactly one step, so this is determined by the path and not by the names chosen. In this instance every equation of the body holds syntactically, every built-in atom holds in its `⟦b⟧`, and every **`pred` or `table` call atom** of the body is the head of the instance supplied for a later S-CALL step of `π`. The two conditions are separate because a built-in call is never the subject of an S-CALL step: it is discharged by S-BUILTIN and the S-UNIFY steps of the chosen completion, and its condition is membership in `⟦b⟧` (§4.5, R20).

The statement quantifies over all finite paths, all finite sequences of search moves and all choices made in them. It neither assumes nor implies that the search is deterministic, and it says nothing "at the limit". Nodes are covered by (c), through their finite paths; a node need not occur in any stack reachable by search moves (in an infinite tree, the nodes to the right of the leftmost infinite branch never do), which is why (c) is stated separately from (d). Only groundness is claimed. Nothing is claimed about the syntactic origin of the values: they are instances of clause terms, built up by unification, and need not be subterms of any source clause (`y = z` followed by `x = s(y)` produces `s(z)`). For the GPU-eligible fragment, where the values are constants, Lemma 7(a) gives the precise statement. (Ground outputs on normal return of a *procedure* call is a statement about executions and is Corollary 1.1 in §4.3.)
*Sketch.* The static lemmas hold for the pure judgment with the same proofs: substitution with residual obligation (Lemmas 1 and 4(i)), monotonicity (4(ii)), and parameter instantiation (3). Composition with `▹` is **not** among them: it is Lemma 2ₚ, which differs from Lemma 2(ii) because (p-exists) adds to the obligation. (a): the query is realized, so `gr(in(ū))` holds under the all-`ᵘ` context; (p-call) types the continuation `0` under `Γ ⊕ g(out(ū))`, where (p-end) holds for `O = vars(out(ū)) = vars(ū)`. (b) by cases on the head of `G`, which determines the rule (dispatch is disjoint, §3.4). *Equation:* S-UNIFY or S-FAIL according to whether the mgu exists; for S-UNIFY, (p-unify) and the substitution lemma give `Oη;Γη;Δ ⊢ₚ Gη`, and `vars(rη) ⊆ Oη`. *`∃`:* S-EXISTS; (p-exists) adds the fresh variable to `O`. *Call of a declared predicate:* (p-call) gives `gr(in(ū'))`, i.e. the inputs are values; each clause is well-moded by the standing hypotheses, so by parameter instantiation (Lemma 3) and **pure composition (Lemma 2ₚ(p))** `(Gᵢ ▹ G)[ȳᵢ ↦ ū']` is typed with the obligation `O` of the continuation, the body's own obligation `vars(out(ū'))` being discharged at its exits, which is where the continuation's assumption `Γ ⊕ g(out(ū'))` is met. *Call of a built-in `b(ū')`:* (p-call) gives `gr(in(ū'))`, so the inputs are values, `C_b` is defined at them and finite (B2), and S-BUILTIN applies; each new goal `(out(ū') = w̄ⱼ) . G` is typed by (p-unify), once per equation, each with the ground side `wⱼᵢ`, which is a value of the type of its position (B4) and is typable in every world (B1); together the equations mark the variables of `out(ū')` ground, as (p-call) did. For a test there is no equation and the goal `G` is typed as it was. For `member(u, V)` this is the case of the single equation `(u = vⱼ)`. (c) by induction on the length of the path, from (a) and (b). (d) by induction on the number of search moves, from (a) and (b): an S-rule step changes only the head branch, replacing it by branches that are well-moded by (b), and a removal deletes the head and leaves the other entries as they were. At an answer, (p-end) requires every variable of `O` to be ground under the all-`ᵘ` context, so `O = ∅`, hence `vars(r) = ∅`; locals were put in `O` by (p-exists) and parameters are instantiated by terms whose variables are in `O` or are values, so none is left. This is the standard well-modedness argument for logic programs, arranged as an invariant of finite derivations. (e1) by induction on the length of `π`, with the cases of (b): at the root `h = vars(ū)` and `O = vars(ū)`; S-EXISTS adds `x'` to `h`, and (p-exists) adds it to `O` and to `Γ` at its declared type; S-UNIFY turns `O` into `Oη`, which contains `vars(hη)` because `vars(h) ⊆ O`, and keeps the entries typed by (F1); S-CALL and S-BUILTIN keep `O` and `h`. This is (c) with one more component, and like (c) it concerns paths only. (e2): (p-end) at the leaf, under the all-`ᵘ` context, forces `O = ∅`. (e3): the goal of the child chosen at an S-CALL step is `(G_q ▹ G)[ȳ ↦ ū']`, and the path ends with the goal `0`, so every action of the body instance is the head of the goal at some later step of `π` and is consumed there, in order. An equation is consumed by an S-UNIFY step, at which it stands at the head of the goal as `t₁ = t₂` with all its variables free: the parameters have been replaced by the actuals and the binders above it by the variables their S-EXISTS steps introduced, both instantiated by the unifiers applied so far. The unifier of that step is the first one applied in forming `t₁↓` and `t₂↓`, and these two terms are the two sides of the equation in the ground clause instance; it makes the two sides equal, and later unifiers keep them equal, so `t₁↓ = t₂↓`. An `∃` is consumed by an S-EXISTS step, which creates a position of `h`; its entry in the final history is a value by (e2), of the declared type by (e1). A built-in call `b(ū')` is consumed by S-BUILTIN followed by the S-UNIFY steps of the equations of the chosen completion `w̄ⱼ`; the inputs are values, those steps make `out(ū')↓ = w̄ⱼ`, and so the atom of the ground instance is the tuple of `⟦b⟧` with inputs `in(ū')` and outputs `w̄ⱼ`. A call of a `pred` or `table` symbol is consumed by a later S-CALL step, whose instance has that atom as its head; built-in calls are the only other calls and were treated just before. The instance is well-typed because the clause is (standing hypotheses) and the entries of `σ_π` are typed. Nothing in the construction refers to the name of a variable. No traversal order enters the argument, so it holds for leaves that a depth-first search never reaches.

**Lemma 6 (Search determinism).** Most general unifiers are unique only up to renaming, and the choice can be visible in intermediate stacks: for query variables `X, Y`, the step for `X = Y` may leave `tup(X, X)` or `tup(Y, Y)` in the branch, and these differ by a renaming of *query* variables, not of fresh search variables. Determinism is therefore stated up to *variant equivalence* `≐` (§3.4). Throughout, `p(ū)` is a realized query (§3.4) and stacks consist of well-moded branches (Lemma 5); the reference traversal is not presupposed in (a) and (b), which are what make it well-defined:
(a) *Steps.* If `Ξ₁ ≐ Ξ₂`, `Ξ₁ ⇝ Ξ₁'` and `Ξ₂ ⇝ Ξ₂'`, then `Ξ₁' ≐ Ξ₂'`; and the head of `Ξ₁` is an answer iff the head of `Ξ₂` is. In particular, from one stack all successors are `≐`-equivalent, whatever mgu representatives and fresh names are chosen.
(b) *Answers.* At an answer `⟨r, 0⟩` the term `r` is ground (Lemma 5), and `≐` is the identity on ground first components. So along any two `↦`-sequences from the root, the sequences of yielded answer substitutions agree step for step: the sequence `Y` of the reference traversal, each entry a ground substitution on `vars(ū)`, is determined **uniquely**, not merely up to `≐`.
(c) *What depends on what.* For a fixed program, determinism holds at three levels, each with its own parameters. None of them depends on the state, the schedule, the choice of mgu representatives or the implementation's storage order for tables and sets.
   - *Traversal: a function of the realized query `p(ū)`.* The search tree `𝒯(p(ū))` has a unique shape and left-to-right order, and the reference traversal has a unique answer sequence `Y` and is finite or infinite. This fixes the outcome of the search under `once p(ū)` and `if p(ū) …`: the first answer substitution, exhaustion, or divergence.
   - *Collection: a function of the query and the template `t`.* If the traversal is finite, `all(t : p(ū))` collects `A = { tη | η ∈ Y }`. The same query gives different sets for different templates: for a table `one` with the single row `(1)`, `all(x : one(x))` collects `{1}` and `all(0 : one(x))` collects `{0}`.
   - *Success of the action: a function of the query, the template and the destination `d`.* `d = all(t : p(ū))` continues with `mgu(d, A)` if `d` and `A` unify and raises `fail` otherwise (R-ALL-DONE / R-ALL-FAIL): `{1} = all(x : one(x))` succeeds and `{1} = all(0 : one(x))` fails. For `once`, exhaustion raises `fail`; for `if`, it selects the else-branch.
   The same three levels apply to `tabled all` and `@gpu all`, with `ext(p)` in place of the traversal (Theorem 4).
*Sketch.* (a): exactly one S-rule applies to each well-moded non-answer branch (Lemma 5(b)), because the inputs of a selected built-in call are values and dispatch on the head of the goal is disjoint (§3.4; in particular S-CALL is guarded to declared predicates and built-in symbols are reserved for S-BUILTIN), and which rule applies is invariant under renaming. If two branches are variants, their mgus exist together and the results are variants (any two mgus of the same problem differ by a renaming, and unification commutes with renaming); S-CALL and S-BUILTIN enumerate in the fixed order of §3.4, which is well-defined because `≺` is total on the name-free values of each type, table rows consist of constants (name-free values, whatever the column type), and the completions of a built-in are tuples of name-free values (B1) that depend on the input values only (B3), which a renaming of variables does not change. For S-NOT and S-AGG, which case applies and which value results are properties of the reference traversal of a query that has no variables except the bound tuple; that traversal is unique by (c) for the lower level, the set `S` depends only on the answers it yields, and renaming the branch changes none of this. Branches below the head are untouched. (b) follows from (a) and Lemma 5(d), by induction on the number of steps of `↦`, which are search moves. With (a) and (b) the reference traversal of §3.4 is well-defined. (c) is proved after Lemma 8, which uses (a), (b) and Lemma 5 but not (c): the shape of the tree and the finite-or-infinite alternative are Lemma 8, and the rest reads off the rules of §3.5. No canonical mgu representative is fixed: nothing that leaves a search depends on the choice, and prescribing a binding direction would constrain implementations for no observable benefit.

**Lemma 7 (Extensions: finiteness and adequacy).** Let `p` be GPU-eligible and `V̄` set values for its relation positions, and let `C` range over the components of `Inst(p[V̄])` (§3.6). (a) *Finiteness.* `lfp(T_C)` is finite, it is reached after finitely many rounds of `T_C` from `∅`, it is computable, and the arguments of its atoms are constants. (b) *Adequacy.* For every relation instance `q[W̄]` of `Inst(p[V̄])`, every name context `Δ` and every tuple `ā` of values of `Val_Δ` for the output positions of `q`: `ā ∈ Rel(q[W̄])` iff the atom of `q` with `W̄` at the relation positions and `ā` at the others is in `M_{Cls,Δ}`. In particular the right-hand side does not depend on `Δ` and holds for constants only, although the universes `Val_Δ(τ)` of the column types may contain names. (c) *Relative form.* `lfp(T_C)` depends on the components that `C` uses only through their extensions `E`, and on `W̄` only through its elements: tables, extensions of earlier components and relation arguments enter `T_C` in the same way, as given finite sets of rows. *Sketch.* By induction along the order of the components. (a) For a component that creates no value, follow the mode derivation of a clause from left to right in an instance whose body holds: a variable is marked ground by a call atom, whose arguments are constants of `I` or of `E`; by `member` with a row pattern, which binds it to an element of a relation or to a component of one, a constant because the element type is a row type; or by an equation with a side that is ground already. Tests and negated calls mark nothing. All parameters at output positions and all locals are so marked, so every value of a derived atom lies in the domain of the component (§3.6), which is finite; `T_C` is monotone on the finite set of atoms over that domain, and the fixpoint is reached within as many rounds as there are such atoms. For a component that creates values, `C` is one instance that does not use itself, so `lfp(T_C) = T_C(∅)`; following the mode derivation again, each goal extends finitely many partial assignments in finitely many ways (finitely many rows of `E` and elements of `W̄`; finitely many completions, by (B2); one value of an aggregate, whose set `S` is finite because `E` and `W̄` are), and every value so bound is a constant. (b) `⊆`: an instance of `T_C` is a ground instance of a clause of `Cls`. Its call atoms are in the model by the induction on rounds or on components, and its built-in atoms are base facts. The atom of a negated call is in `E` iff it is in the model, by (b) for the earlier component, which speaks about all value tuples, those with names included: `E` has none of them, and so the model has none either. For the same reason the set `S` of an aggregate in `T_C` is the set `S` of §3.4. `⊇`: by induction on the stage at which the atom enters the model at its level, take the ground clause instance that derives it; its conditions are those of `T_C` by the same use of (b) for earlier components, and by the marking argument of (a) its variables have name-free values, so it is an instance of `T_C`. The model is built by levels and the extensions by components; the two orders agree, because a negative use leads to an earlier component and to a lower level. (c) is read off the definition of `T_C`. The predicates reachable from `p` depend on no clause outside those of `Inst(p[V̄])`, and on built-ins only through `⟦b⟧`, which is the same in every world (B1).

**Lemma 8 (Traversal prefixes).** Every configuration `Dₖ` of the reference traversal of a realized query `p(ū)` satisfies (I1)–(I3) of §4.1. Moreover, for a node `N` of `𝒯(p(ū))`: if the subtree of `N` is finite with success leaves `l₁, …, lₘ` in left-to-right order, then `(N :: Ξ, Y) ↦* (Ξ, Y · η_{l₁} ⋯ η_{lₘ})` in finitely many steps; if the subtree of `N` is infinite, no configuration reachable from `(N :: Ξ, Y)` has stack `Ξ` or a proper suffix of `Ξ`. *Sketch.* The traversal is well-defined by Lemma 6(a), (b). (I1) is Lemma 5(d): D-STEP is an S-rule step and D-YIELD is the removal of a top answer, so the stack of every `Dₖ` is reached from the root stack by a finite sequence of search moves; that its entries are nodes of the tree is part of the induction for (I2). (I2) and (I3) by induction on `k`, on paths: D-STEP replaces the first entry, with path `π`, by its children `π1, …, πm` in order, which are pairwise distinct, not prefixes of one another, greater than everything to the left of `π` and smaller than the remaining entries, none of which has `π` as a prefix (an S-rule computes exactly the children; S-FAIL, S-CALL with no clauses, S-BUILTIN with no completion, S-NOT in its first case and S-AGG without a value remove a failure leaf; S-NOT and S-AGG in their last case replace a divergent node by its one child), D-YIELD removes the leftmost success leaf occurrence and appends its answer. When a step removes the last entry, the stack becomes empty and the exhausted case of (I3) must hold: every node is then to the left of the stack by definition, and the induction hypothesis gives it, because before the step everything except the last entry and its ancestors was to the left and completely visited, the last entry was a failure leaf or a success leaf whose answer the step appends, and its ancestors have no other unvisited descendants. The finite case of the second part, applied to the root with `Ξ = []`, gives the same conclusion directly: `([root], ε) ↦* ([], η_{l₁} ⋯ η_{lₘ})`. Nothing in the argument compares labels, so entries with equal labels cause no difficulty. The finite case of the second part is by induction on the size of the subtree. For the infinite case, `N` has a leftmost child `N'` with an infinite subtree (finite branching: a predicate has finitely many clauses and a built-in finitely many completions, by (B2), and S-NOT and S-AGG put at most one branch in place); the children to its left are traversed by the finite case, after which the stack is `N' :: … :: Ξ`, and the claim follows coinductively: the stack below the current node on the leftmost infinite branch is never popped.

**Lemma 9 (Canonical forms).** If `·;Δ ⊢ v : ch(τ)` and `v` is ground, then `v = c` for some `c` with `c : ch(τ) ∈ Δ`; the same for `fut(τ)` and `set(τ)`; and a ground `v` with `·;Δ ⊢ v : snd(μ)` is `c⁺`, one with `·;Δ ⊢ v : rcv(μ)` is `c⁻`, for some `c : ch(μ) ∈ Δ` outside `Ext`.

**Lemma 10 (Type parameters).** Let `σ` be an instance substitution for the type parameters that occur in a judgment: it maps every name-free parameter to a name-free type (§1.9).

- **(a) Instantiation.** If `τ` is name-free, so is `τσ`. If `Γ;Δ ⊢ t : τ`, then `Γσ;Δσ ⊢ t : τσ`; and likewise `Γσ;Δσ ⊢q p(ū) ⇒ Γ₁σ`, `O;Γσ;Δσ ⊢ₚ Gσ` and `O;Γσ;Δσ;Πσ ⊢ Pσ`, where `Gσ` and `Pσ` apply `σ` to the types written in binders and nowhere else. Modes and obligations are unchanged. In particular a clause that is well-typed with its parameters (§2.4, §2.5) is well-typed at every instance of its signature.
- **(b) Closed states.** If a call is typed under contexts of closed types, it is typed at a closed instance, and the clause variant taken by R-PROC or S-CALL at that instance contains closed types only. Hence closedness in the sense of §4.1 (the world, the contexts of the tasks, and the types written in their processes and search goals) holds in the initial state and is preserved by every step. It is a **condition** of `Δ ⊢ S` and not a consequence of the other conditions: without it on the processes, Theorem 1 fails (§4.5, R30).
- **(c) Finitely many instances.** Let `Inst` be the least set of pairs of a declaration and a closed instance substitution for it that contains every pair used in an admissible typing of `P₀` (§2.7), in a table or in `Ext`, and that contains, with `(d, σ)`, every `(d', σ'σ)` such that `d` uses `d'` at `σ'` (§1.9). `Inst` is finite.
- **(d) Types are not observed.** The transitions of a state are determined by the state alone: no rule of §3 has a premise about a type, about an instance or about the type written in a binder. Two variants of a clause at different instances differ only in those written types. With (B4) for the built-ins, the executions and traces of a program do not depend on which instances are chosen in typing it, and in particular not on the reading of an integer literal.

*Sketch.* (a) By induction on the derivation. The rules relate types by equality only, never by inequality, and equal types stay equal under `σ`. Three rules have a side condition on a type: (set), the instances of a built-in in (query), and the instance substitutions of (const), (con), (query), (proc) and (spawn), all of which require certain types to be name-free. A name-free type contains no `ch`, no `fut` and no unrestricted parameter, in itself or in a reachable data instance; putting name-free types for its marked parameters keeps that, since the instances reachable from `τσ` are those reachable from `τ` under `σ` and those reachable from the range of `σ`. An instance substitution `σ'` used in the derivation becomes `σ'σ`, which is again one. (lit) is unaffected: a literal has a base type, and a parameter is not a base type, so no step of the derivation gave a literal the type `⋄α`. (b) By (a) an instance substitution can be composed with one that maps the remaining parameters to `int`, which is name-free, so a closed instance exists whenever an instance does; a variant at a closed instance has closed types by construction; preservation (Theorem 1) then never needs a type with a parameter. (c) The groups of §1.9 are the strongly connected components of the dependency graph, so they form a finite acyclic graph. A use inside a group maps the parameters of the used declaration to parameters of the using one, so every pair reachable inside a group from `(d, σ)` has its types among the finitely many types in the range of `σ`: finitely many pairs. A use of another group leads to a group that is strictly later in the acyclic order, at finitely many pairs, one for each use. Induction along that order. The bound is finite and not small (§4.5, R28). (d) By inspection of the rules of §3 and of S-BUILTIN, which uses `C_b` and by (B4) no instance.

**Lemma 11 (Reachable names only shrink).** If `Δ ⊢ S` and `S —ℓ→ S'` with `S'` a state, then every name of `reach(S')` is in `reach(S)`, or is a name allocated by the step (the `c` of R-NEWC with its two ends, or the `φ` of R-NEWF), or is a name of `Ext`. A channel of `Ext` has no mailbox and is neither closed nor abandoned in any state (§3.1), so the third case does not concern what follows. Hence a channel that is closed in `S` is closed in `S'`, and one that is abandoned in `S` is abandoned in `S'`; and a closed channel with an empty queue keeps an empty queue. *Sketch.* By cases on the rule, for the names of the actor's new process, the stored values and the queues. A process gets names from its previous process; from a message it receives, which lies in the queue of a channel `c` of which the process held `c` or `c⁻`, so the names of the message were in `reach(S)` by its third clause; from the value of a future `φ` it waits on, where it held `φ`, by the second clause; from an environment input, which has no names (§3.2); from the answer of a search, whose names are those of the query's arguments, which the process held (the fact *names come from the inputs*, Theorem 5(f)); from the result of a bulk query or of a group, which has none; and from the body of a clause by R-PROC, which has no free name but those of `Ext`; such a name need not have been held by any task before (§4.5, R40), and it is the third case of the statement. A value stored by R-BIND and a message stored by R-SEND consist of names the actor's process held, and they become reachable only through a future or a channel that was reachable. R-PAR, R-SPAWN and R-GROUP distribute the names of one process over two. Settling adds no name anywhere. For the last claim: a message enters a queue only by R-SEND, whose actor holds `c` or `c⁺`, which a closed channel excludes.

### 4.3 Theorems

**Theorem 1 (Subject reduction).** If `Δ ⊢ S` and `S —ℓ→ S'`, then either `S' = ⊥` (and `ℓ` is `✓` or `δ`), or `Δ' ⊢ S'` for some `Δ' ⊇ Δ`.

*Sketch.* Case analysis on the rule. Every rule adds at most one entry to `Φ`, `M` and `Δ` and at most one task, so finiteness of the stores, the world and `T` is preserved. R-NEWC/R-NEWF pick a name outside `dom Δ`, which exists because `dom Δ` is finite, and the binder of the residual process can be α-renamed to it; they extend `Δ` (and, for R-NEWF, move `φ!` from the typing derivation into the task's `Πᵢ`, preserving the ownership invariant). R-IN substitutes a value typed in the empty world, which is typed in every `Δ` by weakening and adds no name, so `dom Δ` and the ownership invariant are unchanged. R-SEND/R-RECV/R-OUT preserve `Δ ⊢ M` because (send) requires a ground term of the channel's type, which under the task's all-`ᵘ` context means a variable-free term, i.e. a value (Lemma 4). R-BIND moves `φ!` out of the binder's `Π` and sets `Φ(φ) = Some(v)`, preserving the ownership invariant. R-UNIFY, R-ONCE-YES, R-IF-YES and R-GPU-ALL use Lemma 1 and Lemma 4(iii); the context of the continuation after the step is all-`ᵘ` again by (U2) and (U3) of the definition before Lemma 1, which is what task typing requires. R-PROC is one-step preservation of expansion, Lemma 4(iv): the expanded process is typed under the same context as the call, by parameter instantiation (Lemma 3), continuation threading (Lemma 2(ii)) and the ▹ side conditions; (proc) guarantees that the promise actuals are pairwise distinct and disjoint from the continuation's `Π`, so the promise substitution is injective (Lemma 2(i)). The step does not ground the call's outputs, and the proof does not need it to: until the body returns, the continuation sits behind the residual body, and what holds at return is derived afterwards from this theorem (Corollary 1.1). Nothing in this proof uses the return property. The task's `Πᵢ` is unchanged by the step. R-ALL-DONE and R-GPU-ALL produce set values of the template type (Lemma 5; for the tabled and GPU rules, because `ext(p)` consists of tuples of constants). R-PAR splits `Π` as (par) does. R-SPAWN: the spawner is typed by (spawn) with `Πᵢ = Π, Π_args`; afterwards it is typed with `Π` by the rule's last premise, and the new task with `Π_args`, because the premises of (spawn) are those of (proc) for `q(ē) . 0` with no output position, followed by (end). Its value actuals are ground under the spawner's all-`ᵘ` context, hence variable-free, so the new task is typed under the empty value context, and its promise actuals are concrete capabilities. `Π` and `Π_args` are disjoint and their union is the old `Πᵢ`, so the ownership invariant is preserved with the capabilities of `Π_args` moved to the new task; `Δ`, `Φ` and `M` are unchanged, both tasks are in status `run`, and `T` stays finite. *Status coherence* is immediate: every rule that sets a suspended status leaves the matching head in place, and R-QUERY sets `srch` on a query head. *Search invariant:* R-QUERY establishes it with `k = 0` (`Ξ = Ξ₀`, `A = ∅`). R-SEARCH is a D-STEP of the reference traversal and R-ALL-ANS a D-YIELD followed by projection of the new answer into `A`, so each moves the status from the prefix ending at `Dₖ` to the one ending at `Dₖ₊₁`; for `once` and `if` only D-STEPs occur before the search is left, so `Yₖ = ε` is preserved. The remaining rules leave `srch` or do not touch it. R-ERROR removes the task and poisons exactly `fwc(P) = dom Πᵢ` (Lemma 2(iii)), the futures the task owns, so the invariant still holds (their entries are no longer `None`).

**Corollary 1.1 (Ground outputs on normal return).** Let `Δ ⊢ S` (the **entry configuration**: `Δ` is a world, and the future store, the mailboxes and every task with its status are typed under it, §4.1), and let a task with identity `i` of `S` be in status `run` with process `q(ē) . P`; by task typing, `∅;Γ;Δ;Π ⊢ q(ē) . P` for an all-`ᵘ` context `Γ`. Let `x̄ = x₁,…,xₘ` enumerate `dom Γ`, the **entry variables**, in a fixed order.

*Tracking the entry variables.* Runtime tasks are identified up to renaming of their free variables (§3.1), so an entry variable has no identity of its own after the first step: the task `(x = 7) . 0` reached from `make(x) . 0` is the same task as `(z = 7) . 0`, whose next unifier is written `[z ↦ 7]` and says nothing about `x` when read literally. A statement about "what the entry variables have become" must therefore transport every renaming along with every substitution. It does so with a proof-only component, in the way a search branch `⟨r, G⟩` carries the instance `r` of the query's argument tuple (§3.4). A **tracked call** is a pair

```
⟨r̄ ; B⟩        r̄ = r₁,…,rₘ terms, one per entry variable;  B a sequential body
```

which *represents* the process `B ▹ P[x̄ ↦ r̄]`. Here `P` is the continuation of the call as written in the entry configuration; it is fixed for the whole execution, and its free variables are among `x̄`. A substitution or a renaming of free variables is applied to `r̄` and `B` **together**, and tracked calls are identified up to such a joint renaming; the represented process is then renamed accordingly, so a tracked call determines a task in the sense of §3.1, and one task step determines the next tracked call up to joint renaming. The tuple is not part of the state and no rule reads it.

Consider a finite **execution prefix** from `S` (§3.2), with arbitrary steps of other tasks and of the environment interleaved, in which the steps with actor `i` are R-PROC followed by a *returning execution* of the body, tracked as follows:

- before R-PROC the process of `i` is `q(ē) . P = (q(ē) . 0) ▹ P[x̄ ↦ x̄]`; after R-PROC the tracked call is `⟨r̄₀ ; B₀⟩` with `r̄₀ = x̄` and `B₀ = B[ȳ ↦ ē]`, for a fresh variant of the clause;
- each later step of `i` acts on the head of `Bₖ₋₁` and leads from `⟨r̄ₖ₋₁ ; Bₖ₋₁⟩` to `⟨r̄ₖ ; Bₖ⟩`: if the step applies a substitution `θ'` to the process (a unifier, the value of a receive, wait or input, the fresh variable of R-EXISTS), then `r̄ₖ = r̄ₖ₋₁θ'` and `Bₖ` is the residual body under `θ'`; otherwise `r̄ₖ = r̄ₖ₋₁`. This is well-defined because every rule rewrites the head and applies its substitution to the whole process, `(B ▹ P')θ' = Bθ' ▹ P'θ'` under the conditions of §1.7, and binders of the body are fresh for the continuation. A step that expands a call `q'(ē') . B'` at the head gives `(B_{q'}[ȳ ↦ ē'] ▹ B') ▹ P' = B_{q'}[ȳ ↦ ē'] ▹ (B' ▹ P')` by associativity (§1.7), so the new body is `B_{q'}[ȳ ↦ ē'] ▹ B'` and the tuple is unchanged; a nested call is spliced into the body and needs no notion of its own return;
- at the end `Bₙ = 0`, the tracked call is `⟨r̄ₙ ; 0⟩`, and the process of `i` is `P[x̄ ↦ r̄ₙ]`.

The prefix ends there. **No maximality assumption is made.** Usually the prefix is not maximal: the task `i` can go on with `P[x̄ ↦ r̄ₙ]` (for `make(x) . 0`, with R-END), and other tasks may have steps enabled. It can also happen to be maximal: with `skip(n) :- 0` for `proc skip : +int`, and `skip(0) . src(z) . 0` as the only task, for `src ∈ Ext`, R-PROC returns directly to `src(z) . 0`; that state is quiescent, so the one-step return prefix is a maximal waiting execution (§3.2). The statement holds in both situations, and none of the notions tied to maximal executions, fairness and outcome, enters it.

*Freshness for the tracked call.* Joint renaming settles the choice of a unifier representative. It does not settle the choice of a *new* variable: the rules ask for a variable that is fresh for the task (§3.1), that is, for its process, and the tuple may contain variables that the process does not (§4.5, R2).

A tracked execution therefore obeys the **freshness convention**: every variable that a step of `i` introduces must be fresh for the whole tracked call, `vars(r̄) ∪ vars(B)`, and not merely for the represented process. This concerns the new variable of R-EXISTS, the parameters and bound variables of the clause variant taken by R-PROC, and every α-renaming of a binder of the body. Variable-introducing steps are the only ones affected; the tracked calls above are to be read with this convention.

*Lifting.* The convention restricts the bookkeeping, not the executions: every ordinary execution of the kind considered has a tracked execution, and only one.

- (L1) *Existence.* Let `⟨r̄ ; B⟩` represent the process of `i` before a step of `i`, and let the step lead to a task `Q'` (a class up to renaming of free variables, §3.1). Then there is a tracked call `⟨r̄' ; B'⟩`, obtained from `⟨r̄ ; B⟩` by the same rule instance under the freshness convention, that represents `Q'`. For a step that introduces no variable this is the definition. For one that does, the ordinary step chose some variable `y` fresh for the process; choose instead `y'` fresh for `vars(r̄) ∪ vars(B)`, which is possible because that set is finite and variables are countably many. The process obtained with `y'` is the one obtained with `y` renamed by `y ↦ y'`, a renaming of a free variable of the result, so it is the same task `Q'`. If `y` was itself fresh for the tuple, nothing changes.
- (L2) *Uniqueness.* Two tracked calls obtained from `⟨r̄ ; B⟩` by the same rule instance under the convention are joint renamings of each other. Two admissible choices `y'`, `y''` of a new variable are both outside `vars(r̄) ∪ vars(B)`, so exchanging them maps one result to the other and is the identity on `r̄`. Two representatives of an mgu differ by a renaming of the variables of the unified terms, which is applied to the tuple as well. A delivered value is the same in both.
- (L3) By induction on the number of steps of `i`: an execution prefix as in the corollary has a tracked execution from `⟨x̄ ; B₀⟩`, the tracked call after `k` steps represents the process of `i` after `k` steps, and it is determined up to joint renaming by the sequence of rule instances. In particular `r̄ₙ` is determined up to a renaming of its variables.

In the example, the tracked execution of `k(0) . 0` under `Γ = {x : stringᵘ}` is `⟨x ; (∃z:int) (z = 0) . 0⟩`, `⟨x ; (z' = 0) . 0⟩`, `⟨x ; 0⟩`, whichever variable the ordinary execution chose: the return map is the identity on `x`.

Let `S'` be the final state and `Δ'` its world, `Δ' ⊢ S'` with `Δ'` extending `Δ` (Theorem 1). Write `θ = [x̄ ↦ r̄ₙ]`, the **return map**; its domain is exactly `dom Γ`. Then every term `uθ` for `u ∈ out(ē)` is a value with `·;Δ' ⊢ uθ : τ`, and `θ` realizes the post-call context `Γ ⊕ g(out(ē))` under the **return world** `Δ'`, over the all-`ᵘ` context that types the variables left in `r̄ₙ`. The conclusion does not depend on the representatives chosen along the way: a joint renaming changes only the residual variables of `r̄ₙ`, the output terms `uθ` are variable-free and so the same for every choice, and the realization is determined up to a renaming of its residual context. For `make(x) . 0` with `make(y) :- (y = 7) . 0`: the tracked calls are `⟨x ; (x = 7) . 0⟩`, which is also `⟨z ; (z = 7) . 0⟩`, and then `⟨7 ; 0⟩` from either representative, so `θ = [x ↦ 7]`. (The fresh locals of the body and of nested calls never enter `r̄` unless an entry variable is bound to a term that contains them; they do not occur in `P`.) `Δ'` cannot be `Δ` in general, because an output may be a name allocated on the way: for `proc mk : −ch(int)` with `mk(y) :- (νc:int,1) (y = c) . 0`, the call `mk(x)` returns with `x ↦ c` for a channel `c` that exists only in the return world. Nothing is claimed for a call that fails, diverges or stays suspended: it never reaches `⟨r̄ₙ ; 0⟩`.

The premise `Δ ⊢ S` cannot be weakened to typability of the process. For `c : ch(int)`, `y : intᵘ` and `O = {y}`, the body `c(r) . (y = r) . 0` type-checks. If the mailbox of `c` held the string `"bad"`, R-RECV would deliver it without a dynamic check and the body would return with `y ↦ "bad"`, which no extension of the world makes an integer. `Δ ⊢ M` excludes that mailbox, and Theorem 1 keeps it excluded along the execution; it is not a counterexample to safety of a well-typed program, only to the statement without its configuration premise.

*Sketch.* By Theorem 1, every state of the execution is well-typed under a world extending `Δ`; write `Δₖ` for the world at the state after the k-th step of `i`, and `ūₖ = out(ē)[x̄ ↦ r̄ₖ]` for the current instance of the output actuals. The invariant, for every such `k`, is a statement about the tracked call:

```
Oₖ;Γₖ;Δₖ;Πₖ ⊢ Bₖ      with  Oₖ = vars(ūₖ),  Γₖ all-ᵘ,
Γₖ;Δₖ ⊢ rⱼ : τⱼ        for every entry variable xⱼ : τⱼ of Γ
```

so in particular `ūₖ` is typed under `Γₖ;Δₖ` at the types of the signature, and `vars(r̄ₖ) ∪ vars(Bₖ) ⊆ dom Γₖ`. The freshness convention is what keeps the two lines compatible: a variable introduced by a step is added to `Γₖ` by (exists) or by the typing of the clause variant, which requires it to be outside `dom Γₖ`, hence outside the tuple. Without the convention the first line would survive, being about the process, and the second would fail (§4.5, R2). Both lines are invariant under a joint renaming of `r̄ₖ`, `Bₖ` and `Γₖ`, so the invariant is a property of the tracked call and not of a representative. *Start (k = 0, after R-PROC):* `r̄₀ = x̄`, and the first line is the typing of the instantiated body from the sketch of Lemma 4(iv), with `O₀ = vars(out(ē))`, in the entry world `Δ`. *Steps of other tasks and inputs to other tasks* do not change the tracked call; the world may grow, and the invariant is kept by weakening (Lemma 4(ii)). *A step of `i` on a head that is not a call:* the typing rule of the head, Lemma 1 for the step's substitution `θ'` (admissible for `Γₖ`, extended by the binder where there is one) and the facts (U1) to (U3) give the typing of the residual body under the all-`ᵘ` context `Γₖθ'` with obligation `Oₖθ' = ⋃ { vars(xθ') | x ∈ Oₖ }`. Since `r̄ₖ₊₁ = r̄ₖθ'`, this is `vars(ūₖ₊₁)`: the obligation follows the tuple, which is why both are substituted together. The typing of `r̄ₖ₊₁` is (F1). This is the point that needs the well-typed state: a value delivered by R-RECV or R-WAIT-READY is typed in `Δₖ` because the state is, a value delivered by R-IN is typed in the empty world, and unifiers are type-preserving. R-NEWC and R-NEWF extend the world, R-EXISTS extends `Γₖ`, an `if` selects a branch typed with the same obligation, R-SPAWN removes the head and leaves context and obligation unchanged (the spawned task is one of the other tasks from then on, and nothing is claimed about it), and status-only steps (suspension, waking, R-QUERY, R-SEARCH) leave the tracked call unchanged. *A step of `i` that expands a call at the head:* Lemma 4(iv) for the obligation `Oₖ` in the world `Δₖ` types the spliced body `B_{q'}[ȳ ↦ ē'] ▹ B'` with the same obligation and context; the tuple is unchanged. *End:* `Bₙ = 0`, so (end) requires every variable of `Oₙ` to be ground under the all-`ᵘ` context `Γₙ`; hence `Oₙ = ∅`, i.e. `ūₙ = out(ē)θ` is variable-free, and by the second line of the invariant each of its terms is a value of its signature type in `Δₙ = Δ'`. For the realization claim: `θ = [x̄ ↦ r̄ₙ]` has domain `dom Γ`, maps each entry variable to a term of its type under `Γₙ;Δ'` by the second line, and maps every variable that `Γ ⊕ g(out(ē))` marks ground, that is, every variable of `out(ē)`, to a value, by what was just shown; `Γₙ` restricted to the variables of `r̄ₙ` is the residual context. `∅;Γ';Δ';Π' ⊢ P[x̄ ↦ r̄ₙ]` is the task typing of `i` in `S'`.

The proof uses Theorem 1 and Lemmas 1 to 5; Theorem 1 uses Lemma 4(iv) for R-PROC and does not use this corollary, so there is no circularity.

**Theorem 2 (Progress).** If `Δ ⊢ S` and `T` contains a task in status `run` or `srch`, then `S —ℓ→ S'` for some state `S'` and some program label `ℓ` (`τ`, `c!v`, `c?v`, `err(e)` or `caught(e)`; not an outcome label). (A well-typed state is closed in the sense of §3.1: every free name of a task, a search status or a stored value is typed in `Δ`, and `dom Δ = dom Φ ∪ dom M ∪ Ext`. Closedness is therefore not a separate hypothesis.) Hence R-HALT-δ applies only when every task is suspended and no R-WAKE instance is enabled.

*Sketch.* Take such a task. For `srch(Ξ, A)`: by status coherence `P` is a query form `H`. If `Ξ = []`, R-ONCE-NO, R-IF-NO, or R-ALL-DONE / R-ALL-FAIL applies. If the head of `Ξ` is an answer `⟨r, 0⟩`: for `all`, R-ALL-ANS applies; for `once` and `if`, (I1) of Lemma 8 gives that `r` is a ground instance of `tup(ū)`, so matching `tup(ū)` against `r` yields the mgu required by R-ONCE-YES / R-IF-YES, and one of them applies; otherwise one of S-UNIFY, S-FAIL, S-EXISTS, S-CALL, S-BUILTIN, S-NOT, S-AGG applies (Lemma 5(b)), so R-SEARCH does (S-BUILTIN is a single step: `C_b` is computable by (B2); S-NOT and S-AGG always have a step, in their last case the step to the same stack, so a task whose search cannot decide a negated call or an aggregate has an infinite run and is never a task without a step, §4.5, R31). For `run`, by cases on `P`: `0` (R-END), `|` (R-PAR), `ν` and `∃` (R-NEWC, R-NEWF, R-EXISTS), queries (R-QUERY; R-TAB-ALL or R-TAB-FAIL; R-GPU-ALL or R-GPU-FAIL), unification (R-UNIFY or R-UNIFY-FAIL), procedure call (R-PROC), `spawn` (R-SPAWN, which has no premise). The freshness premises of R-NEWC, R-NEWF, R-EXISTS and R-PROC can always be met, because the state is finite (§4.1) and names and variables are countably many. For send, receive and wait, the channel or future position is ground by typing, hence a name by Lemma 9, and in `dom M ∪ Ext` or `dom Φ`: the name is free at the head of the process, hence typed in `Δ`, and `dom Δ = dom Φ ∪ dom M ∪ Ext`. The sent term is variable-free, because (send) requires `gr_Γ(t)` and the task's context is all-`ᵘ` (Lemma 4). For a receive on `c ∈ Ext`, the payload type is external, hence inhabited by a name-free value `v` with `·;· ⊢ v : τ`, so R-IN has an instance; this is the only step that depends on the environment contract (§3.2). Then R-SEND, R-SEND-BLK or R-OUT; R-RECV, R-RECV-EMPTY or R-IN; R-WAIT-READY, R-WAIT-ERR or R-WAIT-SUSP applies. For `w := t`, `w` is `φ!` at runtime (procedure parameters are substituted by R-PROC), `t` is ground, and `Φ(φ) = None` by Theorem 3(a), which is a consequence of the ownership invariant alone and does not depend on Theorem 2, so R-BIND applies.

**Corollary (No runtime type errors).** From a well-typed program, no reachable task sends or binds a non-ground term, uses an unallocated name, or binds a future twice.

*Progress is not a liveness statement.* Theorem 2 says that a transition is available, not that execution approaches an outcome, and no classification of the fate of a task is claimed. Besides terminating (R-END), failing (R-ERROR) and staying suspended forever, a task can run forever: with

```
proc spin : +int
spin(n) :- spin(n) . 0
```

the task `spin(0) . 0` takes R-PROC steps forever, in every execution, fair or not. A task can also stay in status `run` to the end of a maximal execution without taking a step: a task whose head is a receive on an empty environment channel has only the input transition R-IN, which fairness does not force (§3.7) and the environment need not supply (§3.2). A search can likewise take R-SEARCH steps forever (§3.5). Termination of procedures is not addressed by the type system.

**Theorem 3 (Single assignment and no orphaned promises).**
(a) In every reachable state, a task whose process has a bind `φ! := t` at its head owns `φ!`, and `Φ(φ) = None`. This is a property of well-typed states, not of the rule: it does not presuppose the premise `Φ(φ) = None` of R-BIND, it establishes it, which is what Theorem 2 needs. Consequently no future is ever bound twice.
(b) In every reachable state, each `φ` with `Φ(φ) = None` has exactly one owner holding `φ!`: a task, a message in the queue of a channel that is not abandoned, or a group that has a member.
(c) If a task occurrence (an identity `i`, §3.1) stays in status `waitf(φ)` from some point of a fair maximal execution in all later states (to the end of the execution if it is finite and waiting, forever if it is infinite), then at every later point `Φ(φ) = None` and exactly one task owns `φ!`. (Ownership may pass from an occurrence to one of its two successors by R-PAR, or from a spawner to the task it creates by R-SPAWN; a procedure call keeps the capability inside the same occurrence. Since v0.13 a capability also passes from a sender to a mailbox by R-SEND, from a mailbox to a receiver by R-RECV, and from a task to a new group by R-GROUP, so the owner may for a time be a message in a queue, or a group, and "task" in the rest of this part is read accordingly. These are the only transfers: a capability is never stored in a future or inside a value.) Nothing is claimed about what the owner does. It may be suspended, run forever, or sit in status `run` without ever taking a step (§4.5, note on Theorem 3(c)). What does follow is the **absence of orphaned unresolved promises**: in every reachable state, each unresolved future has an owner among the tasks that exist in that state, so a future is never left unresolved because the task holding its write capability ended. This is not eventual completion, and it is not a statement about the task that created the future. A creator, or a task that held `φ!` for a while, may terminate normally while `φ` is still unresolved, provided it has first moved `φ!` to another task, by R-PAR or by R-SPAWN (§5.2, cases S1 and S4); the guarantee then rests on the new owner. What cannot happen is that the *current* owner disappears with the capability: it cannot end by R-END while holding `φ!`, and if it fails, the future is resolved with an error. Whether a live owner ever binds the future is not guaranteed.

*Sketch.* (b) is the ownership invariant, preserved by Theorem 1. (a): a head bind `φ! := t` is typed by (bind), so `φ!` is in the task's promise context `Πᵢ` (Lemma 2(iii)); by the ownership invariant the union of the `Πᵢ` is exactly `{φ! : prom(τ) | Φ(φ) = None and Δ(φ) = fut(τ)}` (§4.1), hence `Φ(φ) = None`. No second bind is possible: no task holds `φ!` after the bind, because `Π, φ!:prom(τ)` in (bind) is a disjoint union, so the continuation is typed without `φ!`, and the same disjointness in (proc), (spawn) and (par) means a capability is never held twice, within one task or across tasks. For (c), suppose `Φ(φ) ≠ None` at some later point. Resolution of a future is stable, so R-WAKE for `i` is enabled in every state from then on and clause (ii) of fairness, applied to the identity `i`, makes it fire (§3.7), contradicting that the waiter stays in `waitf(φ)`; if the execution is finite and waiting, an enabled R-WAKE contradicts that its last state has only input transitions. Hence `Φ(φ) = None` throughout, and (b) gives the unique owner at each point. For the last sentence: the owner cannot terminate by R-END while holding `φ!`, because (end) requires `Π = ∅`; if it fails, R-ERROR sets `Φ(φ) = Err(e)`; in both cases the future is resolved or the step is impossible. This argument does not extend to channels, where availability is not stable.

**Theorem 4 (@gpu transparency and the relation to depth-first `all`).** Let `p` be GPU-eligible, and let `A_fix = { tη | ā ∈ ext(p)(in(ū)), η = mgu(out(ū), ā) }`, where `in(ū)` are the relation arguments of the query, which are values in a well-typed state, and `out(ū)` its other arguments (§3.6).
Fix `Φ`, `M`, a set of tasks `T`, a destination `d`, a template `t`, a query `p(ū)`, a continuation `P` and an identity `i`, and consider the three configurations that differ only in the operator of one **designated task, which is in status `run`**:

```
S_all = ⟨Φ, M, T ⊎ {⟨(d = all(t : p(ū))) . P,        run⟩ᵢ}⟩
S_tab = ⟨Φ, M, T ⊎ {⟨(d = tabled all(t : p(ū))) . P, run⟩ᵢ}⟩
S_gpu = ⟨Φ, M, T ⊎ {⟨(d = @gpu all(t : p(ū))) . P,   run⟩ᵢ}⟩
```

Assume one of them is well-typed; then all three are, under the same `Δ`, because (all) and (gpu) have the same premises for a GPU-eligible `p`. The designated task has not started its query. The theorem does not compare states obtained by swapping the keyword of a task that is already searching: an `all` task may be in status `srch(Ξ, A)`, whereas a `tabled all` or `@gpu all` task in that status violates status coherence (§4.1) and has no rule. States in which the `all` task is in the middle of its search do occur, but only inside the proof of (b), on the `all` side of the relation.
(a) *Transparency (unconditional).* `S_gpu ∼ S_tab`: the two variants are strongly bisimilar, and in fact have the same transitions up to the keyword. Both unify `d` with `A_fix` in one step, or raise `fail`. `@gpu` is a placement annotation and nothing else. This is a statement about the rules of §3.6, which were written to coincide; it holds by construction and validates no backend. That an implementation realizes R-GPU-ALL / R-GPU-FAIL is the backend obligation of §3.6, which is assumed here, not proved, and is tested end to end as described in §5.1.
(b) *Agreement with depth-first search.* If the depth-first search for `p(ū)` terminates (the search tree `𝒯(p(ū))` is finite), then `S_all ≈ S_tab` (weak bisimilarity), and therefore `S_all ≈ₜᵣ S_tab`: the two have the same observable traces after hiding internal steps. The search ends with `A = A_fix`, so R-ALL-DONE / R-ALL-FAIL applies exactly when R-TAB-ALL / R-TAB-FAIL does, with the same unifier; the only difference is the number of `τ` steps.
(c) *Non-agreement.* If that search diverges, then `S_all ≈ S_Ω`, where `S_Ω` is `S_all` with the designated task replaced by a **silent, store-preserving self-loop that keeps the task's ownership**:

```
S_Ω = ⟨Φ, M, T ⊎ {⟨Ω, run⟩ᵢ}⟩        (R-Ω)   ⟨Φ', M', T' ⊎ {⟨Ω, run⟩ᵢ}⟩ —τ→ᵢ ⟨Φ', M', T' ⊎ {⟨Ω, run⟩ᵢ}⟩
```

`Ω` is an auxiliary task form used only in this statement, not a process of the language. R-Ω is its only rule: the step changes neither the future store nor any mailbox nor any other task, and `Ω` never terminates, suspends, fails or emits a visible label. For configuration typing, `Ω` holds the promise context `Πᵢ` of the designated task (and, since v0.13, its free names and its group), i.e. it owns the futures in `fwc((d = all(t : p(ū))) . P)`, and never binds or poisons them; they stay `None` forever, so their waiters stay suspended, exactly as in `S_all`. It is not enough to say that the task "only performs `τ` steps": binding a future, sending into a mailbox and receiving from one are `τ` steps too, and each can enable a visible output of another task. A divergent search is of the precise kind above, since R-QUERY, R-SEARCH and R-ALL-ANS change only the task's own status. So the task never reaches its continuation, and the program never halts. Hence `Tr(S_all) = Tr(S_Ω) ⊆ Tr(S_tab)`. The inclusion is not an instance of a general fact about divergence (there is none, §3.2); it has its own justification. The divergent query makes only internal steps, reads and writes no shared state, and never reaches its continuation, so every finite trace of `S_all` is produced by the other tasks alone, with the designated task contributing `τ` steps only. `S_tab` can reproduce each such execution prefix by delaying its designated task and letting the other tasks take the same steps; the prefix is finite, so no fairness constraint is violated. `Tr(S_Ω)` contains no outcome label, since the designated task never terminates and never suspends. The inclusion is strict, i.e. `S_all ≉ₜᵣ S_tab`, exactly when `S_tab` has a trace that `S_Ω` lacks. A sufficient condition is that `S_tab` can halt: its completed traces end in `✓` or `δ`, and no trace of `S_all` does. For example, a left-recursive query followed by an output, as the whole program, has the traces `ε`, `out!v`, `out!v ✓` under `tabled all` and only `ε` under `all`. It is **not** sufficient that the continuation after the query can perform a visible action, because another task may be able to produce the same trace. Let `loop : −int` with `loop(x) :- loop(x) . 0` (GPU-eligible, `ext(loop) = ∅`), let one task emit `out!0` forever, and let the compared task be `(∃s:set(int)) (∃x:int) (s = all(x : loop(x))) . out⟨0⟩ . 0` or its `tabled all` variant. Depth-first `all` diverges; `tabled all` returns `{}` and its continuation can emit `out!0`. Yet neither state can halt, and both have exactly the traces `{ (out!0)ⁿ | n ≥ 0 }`, so here `S_all ≈ₜᵣ S_tab` (§3.2, "What traces do and do not show"). Where the two variants do differ, the difference is part of the semantics, not an implementation freedom.

*Sketch.* (a) holds by construction: R-TAB-ALL / R-TAB-FAIL and R-GPU-ALL / R-GPU-FAIL have identical premises and conclusions, so the abstract systems coincide. Nothing about an engine enters the argument; an implementation inherits (a) only to the extent that it meets the backend obligation of §3.6. For (b): by Theorem 5(c) and (d), a terminating `all` search ends with `A = { tη | η ∈ Ans(p(ū)) }`, every element ground (Lemma 5). By soundness and completeness (Theorem 5; completeness applies because a finite tree has no divergent node) and groundness of all answers, an instance `ūγ` is a computed answer iff `p(ūγ) ∈ M_Cls`, i.e. (Lemma 7(b)) iff `out(ū)γ ∈ ext(p)(in(ū))`; "more general than" collapses to equality on ground instances. The witnessing weak bisimulation for (b) is `𝓡 ∪ 𝓡⁻¹ ∪ Id`, where `𝓡` relates

```
⟨Φ', M', T' ⊎ {⟨(d = all(t : p(ū))) . P, s⟩ᵢ}⟩    𝓡    ⟨Φ', M', T' ⊎ {⟨(d = tabled all(t : p(ū))) . P, run⟩ᵢ}⟩
```

for every `Φ'`, `M'`, `T'` and every status `s` that is either `run` or `srch(Ξₖ, Aₖ)` for a configuration of the reference traversal of `p(ū)` (`Ξₖ` its stack, `Aₖ` the projections `tη` of the answers yielded so far). So each DFS search prefix, including the unstarted one, is paired with the **still-unstepped** tabled task in `run`, in the same surroundings. The transfer conditions: (1) a step of another task is matched by the same step on the other side, since a search reads and writes no shared state (Theorem 5(e)) and the designated tasks are otherwise identical; the pair stays in `𝓡`. (2) R-QUERY, R-SEARCH and R-ALL-ANS of the `all` task are `τ` steps to the next search prefix; the tabled side answers with no step, and the pair stays in `𝓡`. (3) At the exhausted prefix `srch([], A_fix)`, R-ALL-DONE leads to `⟨Pθ, run⟩` with `θ = mgu(d, A_fix)`, and R-ALL-FAIL emits `err(fail)` and poisons `fwc(P)`; the tabled side answers with R-TAB-ALL, respectively R-TAB-FAIL, which give the same task, the same label and the same store, and the pair is in `Id`. (4) Conversely, R-TAB-ALL or R-TAB-FAIL of the tabled task is answered on the `all` side by the finitely many remaining `τ` steps of the search (it is finite by hypothesis and deterministic by Lemma 6) followed by R-ALL-DONE or R-ALL-FAIL, reaching the identical state. `S_all 𝓡 S_tab` with `s = run`. (c) follows from R-SEARCH and Lemma 6: a divergent search only ever takes `τ` steps that change the task's own status and nothing else (the witnessing bisimulation for `S_all ≈ S_Ω` relates every search prefix of the designated task to `Ω`, in the same store and surroundings, and both sides hold the same capabilities), and `Tr(S_Ω) ⊆ Tr(S_tab)` by the delaying argument given in the statement: the other tasks reproduce any finite trace of `S_Ω` in `S_tab` while the tabled task has not yet stepped.

*Which operator to use.* Depth-first search diverges on left-recursive Datalog where bottom-up evaluation terminates, for example `path(x, y) :- (∃z:node) path(x, z) . edge(z, y) . 0`. A program that needs a termination guarantee for an all-solutions query over a GPU-eligible predicate must write `tabled all` (or `@gpu all`); these always terminate, in one step. A negated call or an aggregate inside a depth-first search is decided depth-first as well (S-NOT, S-AGG), also when its predicate is GPU-eligible: `¬reach(a, c)` diverges under `all` and is decided under `tabled all` (§5.1, G24). `all` is always depth-first: an implementation may not substitute tabling for it where the search of §3.4 diverges, and conversely may not diverge on `tabled all`. 

**Per-query obligation.** How far an implementation may deviate from the literal search is decided **query by query**, not by comparing the traces of the whole program. Whole-program trace equivalence is the wrong criterion: in the example of (c), replacing the divergent `all` by `tabled all` leaves `Tr` unchanged and still changes whether the issuing task returns, which is observable as soon as the program is put in a different context, and it changes who holds the task's capabilities and for how long. An implementation may use any evaluation strategy for a query `p(ū)` of a query form, provided that for that query, with `Y` the answer sequence of its reference traversal (§3.4):

- *divergence is preserved*: the issuing task stays in the query forever iff the form diverges under the rules, i.e. for `all` iff the traversal is infinite, and for `once` and `if` iff the traversal is infinite and `Y = ε`;
- *`once` and `if`* continue with the **first** entry of `Y` if there is one, and take the failure rule (R-ONCE-NO) or the else-branch (R-IF-NO) iff the traversal is finite with `Y = ε`;
- *`all`* continues, when the traversal is finite, with exactly the collected set `{ tη | η ∈ Y }` unified with the destination, or raises `fail` if they do not unify;
- the evaluation performs no effect and touches no shared state; and `tabled all` and `@gpu all` always complete with the result of R-TAB-ALL / R-TAB-FAIL.

The traversal meant here is that of §3.4 with S-NOT and S-AGG: a negated call or an aggregate may be decided by any strategy when the rule decides it, and the query must diverge when the rule steps to itself. In particular an engine that explores branches in parallel must not let a negated call fail on an answer that lies to the right of an infinite branch of its sub-search (§4.5, R32).

Within these bounds the strategy is free. For instance, an `all` query whose depth-first search is known to terminate may be answered from a table, since the collected set does not depend on the order of enumeration; an `all` query whose search diverges may not.

**Theorem 5 (Soundness and completeness of the pure fragment).** Let `p(ū)` be a realized query (§3.4): well-typed, with every input argument a value. (A query that is only statically well-moded, such as `member(x, s)` under `s : set(int)ᵍ`, is covered through its instances under a realization, which is how it occurs in a well-typed state.) The query is realized under a world `Δ`: its arguments are typed in `Δ`. Let `Ans(p(ū))` be its set of answer substitutions on `vars(ū)` (§3.4), and `M_Cls = M_{Cls,Δ}` the model of §3.4 **for that world** (the least model, and the perfect model if the program has negated calls or aggregates); "ground instance" and "grounding substitution" below range over the universes `Val_Δ(τ)`.
(a) *Soundness.* For every `η ∈ Ans(p(ū))`, every ground instance of `p(ū)η` is in `M_Cls`.
(b) *Completeness, up to divergent nodes.* For every grounding substitution `γ` of `vars(ū)` with `p(ū)γ ∈ M_Cls`, there is an `η ∈ Ans(p(ū))` that is more general than `γ` on `vars(ū)`, **or `𝒯(p(ū))` has a divergent node** (§3.4). The second alternative does not arise in a program without negated calls and aggregates, for which completeness is unconditional as in v0.11, and it does not arise when `𝒯(p(ū))` is finite. So for a finite tree `Ans(p(ū))` is exactly the set of the `γ` with `p(ū)γ ∈ M_Cls`. Soundness (a) is unconditional in every program.
(c) *Enumeration by the exhaustive iterator.* Let `D₀ ↦ D₁ ↦ …` be the reference traversal of `p(ū)` (§3.4).
   - If `𝒯(p(ū))` is finite, the traversal is finite and ends in `([], Y)`, where `Y` lists the answer substitutions of all success leaves in left-to-right order, one entry per leaf; so the entries of `Y` are exactly `Ans(p(ū))`.
   - If `𝒯(p(ū))` is infinite, it has a leftmost infinite branch (it is finitely branching), the traversal is infinite and never reaches an empty stack, and the answers it yields are exactly those of the success leaves to the left of that branch, in left-to-right order, each after finitely many steps. Success leaves to the right of the branch are never yielded.
(d) *Consumers and projection.* The query forms of §3.5 simulate the reference traversal step for step (R-SEARCH is D-STEP; R-ALL-ANS is D-YIELD followed by projection). Hence:
   - `all(t : p(ū))` reaches R-ALL-DONE / R-ALL-FAIL iff the traversal is finite, i.e. iff `𝒯(p(ū))` is finite, and then with `A = { tη | η ∈ Ans(p(ū)) }`; otherwise it diverges.
   - `once p(ū)` and `if p(ū) …` take the YES rule with the first answer the traversal yields, if it yields one; take the NO rule iff the traversal is finite with `Y = ε`; and diverge iff the traversal is infinite and yields nothing. They never observe more than the first answer, so they can succeed on a query whose traversal is infinite.
   - Templates are projections of answers and play no role in (a)–(c). The projection may identify distinct answers (a constant template maps every answer to the same value), which is why soundness, completeness and enumeration are stated for `η`, not for `tη`.
(e) *Scheduling independence.* A search is internal to its task and reads no shared state, so the answers it produces are independent of the interleaving with other tasks.
(f) *World independence.* The search rules do not consult `Δ`, so `𝒯(p(ū))` and `Ans(p(ū))` are the same in every world in which the query is typed. Consequently the models agree on common atoms: if `Δ ⊆ Δ'` and `q(v̄)` is a ground atom over `Val_Δ`, then `q(v̄) ∈ M_{Cls,Δ'}` iff `q(v̄) ∈ M_{Cls,Δ}`. Names allocated later, by this task or another, never change the truth of an atom that does not mention them, which is why a search may be read against the world of the state that issued it although the world grows while it runs.

*Sketch.* (a), explicitly, for **every** success leaf, including those to the right of a divergent branch, which no traversal visits. Let `π` be the path to the leaf and `σ_π` its path grounding (Lemma 5(e2)). By Lemma 5(e3) every S-CALL step of `π` comes with a well-typed ground clause instance over `Val_Δ`. By induction over the S-CALL steps of `π` from the last to the first, the head of each instance is in `M_{Cls,Δ}`: its body consists of equations that hold, built-in atoms that hold in their `⟦b⟧`, which are base facts of the model, and `pred` or `table` call atoms that are heads of instances of later steps, in the model by the induction hypothesis; the witnesses of its `∃`-variables are the values of `σ_π`, which exist and lie in the universes `Val_Δ(τ)` of the query's world. The last point is where a possibly empty sort would matter, and the path provides the witness, so no inhabitation assumption is used. The model is closed under `T_{Cls,Δ}`, so the head is in it. The first S-CALL step is the query itself, whose head is `p(ū)↓ = p(ū)η`; since `η` grounds `vars(ū)`, this is the only ground instance of `p(ū)η`. (If the query is itself a call of a built-in there is no S-CALL step; its success paths are an S-BUILTIN step followed by one S-UNIFY per output, and the claim is the correspondence between S-BUILTIN and `⟦b⟧` stated in §3.4.) (b) is the classical completeness of SLD-resolution with a fixed left-to-right computation rule, here for ground answers, and is proved by the lifting argument given after this sketch; (a) and (b) both rest on renaming apart (S-CALL uses fresh variants) and occurs-check unification, with respect to the least model `M_{Cls,Δ}` of §3.4, whose universes are those of the query's world; the built-ins are covered by the correspondence between S-BUILTIN and `⟦b⟧`. They are statements about answer substitutions on the query variables; (d) follows from (c) by the step-for-step simulation, which is exactly what the search invariant of §4.1 maintains. The computation rule is fixed, so no switching lemma is needed. (c) is Lemma 8: the finite case gives the complete enumeration, and the infinite case shows that the traversal descends the leftmost infinite branch forever after yielding exactly the answers to its left. (e) holds because S-rules touch neither `Φ` nor `M`. (f): the S-rules mention no `Δ`, and the traversals in the premises of S-NOT and S-AGG are the same in both worlds by (f) for the lower level. For the models of a program without negated calls and aggregates, `⊇` is monotonicity. For `⊆`, `q(v̄)` is a realized query in both worlds, with all arguments values; if it is in `M_{Cls,Δ'}`, completeness (b) in `Δ'` gives a success leaf of `𝒯(q(v̄))`; the tree is the same in `Δ`, where every branch is well-moded and typed in `Δ` (Lemma 5), so soundness (a) in `Δ` gives `q(v̄) ∈ M_{Cls,Δ}`. Well-modedness is what makes this work: every local is computed from the query's arguments and the program's constants, so no derivation needs a witness from outside the world of its query. With negated calls or aggregates this argument is not available, because (b) is conditional and the model is not monotone in its lower levels; the statement is proved directly (below).

*Completeness by lifting, explicitly.* The argument starts from a finite ground proof and constructs a success path of `𝒯(p(ū))`. It does not ask whether a depth-first traversal ever visits that path, and it assumes no sort to be inhabited.

*Ground proofs.* Let `G` be a pure goal and `δ` a well-typed assignment of values of `Val_Δ` to the free variables of `G`. A **ground proof** of `G` under `δ` is defined by recursion on `G`: for `0`, nothing; for `(t₁ = t₂) . G'`, the fact that `t₁δ` and `t₂δ` are the same value, and a proof of `G'` under `δ`; for `(∃x:τ) G'`, a value `v ∈ Val_Δ(τ)` and a proof of `G'` under `δ, x ↦ v`; for `b(t̄) . G'` with `b` a built-in, the fact `t̄δ ∈ ⟦b⟧`, and a proof of `G'` under `δ`; for `q(t̄) . G'` with `q` a `pred` or `table` symbol, a clause `q(ȳ) :- G_q` of `q` with a proof of `G_q` under `ȳ ↦ t̄δ`, and a proof of `G'` under `δ`. Its *size* is the number of these items, a built-in item counting one plus the number of its `−` positions. Since `M_{Cls,Δ}` is the least fixpoint of the immediate-consequence operator over the base facts (§3.4) and clause bodies are finite, a ground atom `q(v̄)` of a `pred` or `table` symbol is in the model iff the goal `q(v̄) . 0` has a ground proof, by induction on the stage at which the atom enters; a built-in atom `b(v̄)` is in the model iff `v̄ ∈ ⟦b⟧`. A proof contains the witness of every `∃` it passes. If some sort `τ` has `Val_Δ(τ) = ∅`, a goal that needs a witness of that sort has no proof, and the argument has nothing to lift.

*Lifting step.* Let `⟨r, G⟩` be a well-moded branch (Lemma 5) that is a node of the tree, and let `δ` assign values to its free variables such that `G` has a ground proof under `δ` of size `n`. Then there is a path of `𝒯(p(ū))` from this node to a success leaf `⟨r', 0⟩` with `r' = rδ`. By induction on `n`, by cases on `G`:

- `0`. The node is the leaf. `r` is variable-free (Lemma 5(e2), which covers every leaf), so `r = rδ`.
- `(t₁ = t₂) . G'`. Let `V` be the finite set of variables free in the branch; `δ` is a map from `V` to values. `δ` unifies `t₁` and `t₂`, so the mgu `η` exists, and S-UNIFY applies and not S-FAIL. `η` is idempotent with `dom η ⊆ vars(t₁) ∪ vars(t₂) ⊆ V` and introduces no variable (convention before Lemma 1), and, as everywhere, `xη = x` for `x ∉ dom η`. *Factorization:* **for every `x ∈ V`, `(xη)δ = xδ`**, where both applications are ordinary applications of substitutions to terms. Indeed `η` is most general, so there is a substitution `λ` with `xδ = (xη)λ` for all `x ∈ V`; applying this to the variables of `xη`, which are in `V`, gives `(xη)δ = ((xη)η)λ`, and `(xη)η = xη` by idempotence, so `(xη)δ = (xη)λ = xδ`. Hence `tηδ = tδ` for every term `t` over `V`. The free variables of the child `⟨rη, G'η⟩` are in `V' = V ∖ dom η`, again by idempotence; let `δ'` be the **restriction of `δ` to `V'`**. Then `(G'η)δ' = G'δ` and `(rη)δ' = rδ`, so the remaining proof serves for the child under `δ'`, with size `n − 1`, and the leaf reached has `r' = rδ`. A variable of `V` that the equation does not mention keeps its value: for `0 = 0` the mgu is empty, `V' = V` and `δ' = δ`. No composition operator is used here; in particular this is not the domain-restricted composite `;` that §4.2 defines for realizations. The argument is the same for every idempotent representative of the mgu, with `V'` and `δ'` determined by it.
- `(∃x:τ) G'`. S-EXISTS chooses a fresh `x'`; extend `δ` by `x' ↦ v` with the witness `v` of the proof. The child `⟨r, G'[x'/x]⟩` has the remaining proof, of size `n − 1`, and `r` is unchanged.
- `q(t̄) . G'`, with `q` a `pred` or `table` symbol. S-CALL puts one child in place of the branch for every clause of `q`; take the child of the clause the proof uses, with goal `(G_q ▹ G')[ȳ ↦ t̄]` for a fresh variant. The proof of `G_q` under `ȳ ↦ t̄δ` followed by the proof of `G'` under `δ` is a ground proof of that goal under `δ`: the binders of `G_q` scope over `G'` after threading, but they are fresh for `G'`, so their witnesses do not affect it. Its size is `n − 1`.
- `b(t̄) . G'`, with `b` a built-in with `m` output positions. The inputs `in(t̄)` are values when the call is selected (Lemma 5(b)), so `δ` does not change them, and the fact `t̄δ ∈ ⟦b⟧` says that `out(t̄)δ` is a completion of `b` at `in(t̄)`, say `w̄ⱼ`; in particular `C_b(in(t̄))` is not empty. S-BUILTIN puts one child per completion; take the `j`-th, with goal `(out(t̄) = w̄ⱼ) . G'`, whose `m` equations hold under `δ`. Its proof consists of those `m` facts and the proof of `G'`, and has size `n − 1`; continue with the equation case, `m` times. For a test, `m = 0` and the child is `⟨r, G'⟩`. For `member(u, V)` the completion is the element `uδ` of `V`.

Every child chosen is well-moded by Lemma 5(b) and is a node of the tree, so the induction constructs a finite path of `𝒯(p(ū))`. The choices are dictated by the proof; no stack and no traversal order occurs.

*Conclusion.* Let `γ` ground `vars(ū)` with `p(ū)γ ∈ M_{Cls,Δ}`. Then the root goal `p(ū) . 0` has a ground proof under `γ` (if `p` is a built-in, the proof is the base fact), and the lifting step applied to the root `⟨tup(ū), p(ū) . 0⟩` gives a success leaf with `r' = tup(ū)γ`. Its answer substitution is `γ` on `vars(ū)`. So (b) holds with `η = γ`: answers of a realized query are ground (Lemma 5(e2)), and "more general than `γ`" is equality on `vars(ū)`. Together with (a), `Ans(p(ū))` is exactly the set of `γ` with `p(ū)γ ∈ M_{Cls,Δ}`. Whether the reference traversal *yields* that answer is the separate statement (c).

*Negated calls and aggregates.* The argument above is the round for one level (§4, proof order), and it is complete for a program without the two goals. With them it uses (a) and (b) for the levels below, and the conclusion just drawn holds up to divergent nodes. *Ground proofs* get two items: for `¬q(t̄) . G'`, the fact that `q(t̄δ)` is not in the model; for `(t = agg{z̄:τ̄ | q(ū)}) . G'`, the fact that the set `S` of §3.4, for the values that `δ` gives the group, is finite with `agg(S) = tδ`; each together with a proof of `G'` under `δ`. An atom of a predicate of level `n` is in the model iff it has a ground proof, as before, because both facts are fixed below level `n`. *Soundness.* A path to a success leaf passes a negated call only by the second case of S-NOT. The traversal of `q(v̄)` is then exhausted with no answer, so `𝒯(q(v̄))` is finite and has no success leaf, and by (b) for the lower level, which is unconditional for a finite tree, `q(v̄)` is not in the model. The path passes an aggregate only by the exhausted case of S-AGG: `𝒯(q(ū))` is finite, so by (a) and (b) for the lower level its answers are exactly the `γ` with `q(ū)γ` in the model, the set computed is the `S` of §3.4, and the equation that the rule leaves in place holds for `agg(S)` and for nothing else. So the ground clause instances that the path supplies (Lemma 5(e3)) have bodies that hold, and the induction of (a) goes through. *Lifting.* At a node `¬q(t̄) . G'`, with the fact that `q(t̄)` is not in the model (the arguments are values, Lemma 5(b)): the traversal of `q(t̄)` yields no answer, by soundness for the lower level. So either it is exhausted, S-NOT puts `⟨r, G'⟩` in place and the lifting continues with a proof of size `n − 1`; or it is infinite and the node is divergent. At an aggregate, with the fact `agg(S) = tδ`: if the traversal of its atom is exhausted, its answers give `S` as above, the child is `⟨r, (t = agg(S)) . G'⟩`, whose equation holds under `δ`, and the lifting continues with the equation case; otherwise the node is divergent. The lifting therefore ends at a success leaf or at a divergent node, which is (b). A divergent node yields nothing, so it never produces a wrong answer. It is not confined to goals that are false: `¬q(1)` is divergent when `q(1)` is not in the model and its tree is infinite, which loses an answer (§4.5, R31), and when `q(1)` is in the model but every success leaf of its tree lies to the right of an infinite branch, which loses only termination (R32).

*World independence of the model, directly.* Let `Δ ⊆ Δ'`. The claim of (f) is that a ground atom over `Val_Δ` is in `M_{Cls,Δ'}` iff it is in `M_{Cls,Δ}`. It rests on a fact about ground clause instances, **names come from the inputs**: in a ground instance of a pure clause whose body holds in a model, every name that occurs in the instance occurs in the arguments at the input positions of its head. This follows the mode derivation of the clause from left to right. A variable is marked ground by an equation with a side that is ground already, whose names are among those seen so far, since a pure goal has no names as literals; by a call atom, whose outputs have only the names of its inputs, by the same fact for the instance that derives that atom, one stage or one level earlier; by a built-in, whose values are name-free (B1); or by an aggregate, whose result is a number or a name-free value. Every local and every output parameter is so marked (§2.4). Now by induction on the level, and inside a level on the stage: an instance over `Val_Δ'` that derives an atom over `Val_Δ` is an instance over `Val_Δ`, by the fact; its call atoms are over `Val_Δ` and are in both models or in neither, by induction; its negated atoms likewise; and the set `S` of an aggregate is the same in both worlds, because the atoms `q(ū)γ` in the model have, at the tuple, only names of the group, which are in `Δ`. Hence the two models have the same instances deriving atoms over `Val_Δ`, and agree on those atoms.

Note that v0.1's confluence claim is not made: different clause choices yield different answers by design. What is invariant is the *set* of computed answers, and that is what (a)–(c) characterize.

### 4.4 Termination, success and deadlock

- `S` is **terminal** if it has no *program* transition, i.e. none labelled `τ`, `c!v`, `c?v`, `err(e)` or `caught(e)`. A terminal state has exactly one transition, the outcome label of R-HALT.
- `S` is **quiescent** if it has at least one transition and all its transitions are environment inputs `c?v`: the program is waiting for its environment. Because `Ext` payload types are inhabited, a task receiving on an environment channel always has an input transition, so a state with such a task and nothing else to do is quiescent, not terminal, even if all its other tasks are suspended. Whether it ever moves on is up to the environment (§3.2, item 4). A quiescent state has no outcome transition.
- `S` is **empty** if `T = ∅`. An empty state is terminal and emits `✓`. Emptiness says only that no task remains; it does not say how the tasks ended.
- `S` is **deadlocked** if it is terminal and `T ≠ ∅`; it emits `δ`. By Theorem 2 every task of a deadlocked state is suspended (`waitf`, `waitc` or `blk`), and no R-WAKE instance is enabled.

Whether a run went well is a property of the **execution**, not of its final state: both `0` and `(1 = 2) . 0` end in the empty state `⟨∅, ∅, ∅⟩`, but the second emits `err(fail)` on the way. A maximal execution is infinite, halted or waiting (§3.2). A halted execution has the form `S₀ —ℓ₁→ … —ℓₙ→ Sₙ —o→ ⊥` with `Sₙ` terminal and `o ∈ {✓, δ}`; a waiting execution has the form `S₀ —ℓ₁→ … —ℓₙ→ Sₙ` with `Sₙ` quiescent. For a halted execution:

- it is **completed** if `Sₙ` is empty (`o = ✓`), and **deadlocked** if `Sₙ` is deadlocked (`o = δ`);
- it is **error-free** if no `ℓᵢ` is an `err(e)` label, and **failed** otherwise;
- it is **successful** if it is completed and error-free.

So there are four outcomes of a halted run: successful; completed with errors (every task ended, at least one by R-ERROR); deadlocked and error-free; deadlocked with errors. Error-freedom is a property of the program labels alone. Completion is not: the closed program

```
(νc:int,1)( c⟨0⟩ . 0  |  (c(x) . c⟨0⟩ . 0  |  c(y) . 0) )
```

has a completed run (the forwarding receiver `c(x)` gets the message first and sends it back) and a deadlocked run (`c(y)` gets it first), and both perform only `τ` steps. Completion depends on the final state. The outcome labels of R-HALT expose exactly that bit of the final state through the formal interface, so the two runs have the completed traces `✓` and `δ`. With them, the outcome of a run is a function of its completed trace: **successful** iff the trace ends in `✓` and contains no `err`; the other three outcomes likewise. An implementation's exit status is defined by this: it reports success iff the run is successful, and the four outcomes have distinct statuses (§5, *Exit status*). **Failures in groups.** `caught(e)` is not an `err` label, and a run in which the only failures are those of group members is error-free. A group exists to hand a failure to the task that reads its outcome, and that task decides: it may carry on, start the work again, or fail itself, and if it is in no group its failure is an `err`. A caught failure is still visible in the trace. Outside groups nothing has changed: errors cannot be caught, and a task that waits on a poisoned future, or reads to the end of a stream that a failed task could have written, fails itself (R-WAIT-ERR, R-RECV-END, R-ON-ERR). What a failed member leaves behind is poisoned in the same way, so a task outside the group that depends on it fails with an `err`, and the failure is not masked. Infinite and waiting executions are neither completed nor deadlocked; they are error-free or failed by the same criterion.

**Waiting is not an outcome.** A waiting execution has not ended in the sense of the program: tasks remain, at least one can still receive from the environment, and the implementation is still running. It emits no outcome label and the implementation reports no exit status for it, exactly as for an infinite execution (§5, X2 and X3; what is reported when such a run is ended from outside is X4). The difference from a deadlock is who could unblock the program: in a deadlocked state nobody can, in a quiescent state the environment can. For `P₀ = src(x) . 0` the maximal executions are the waiting execution of length zero and, for each integer `v`, the halted execution `src?v ✓`. In the forwarding-receiver example above no `Ext` channel occurs, so no execution is waiting. Since waiting leaves no mark on the trace (§3.2), a client that needs to distinguish "will never answer" from "has not answered yet" cannot do so through the formal interface; that is a property of the open-system model, not an omission.

v0.13 proves no general deadlock-freedom. Theorem 3(c) rules out one class: a deadlock never involves an orphaned future. Every unresolved future that a task of a deadlocked state waits on has its owner among the tasks of that state; the owner is then itself suspended, and the tasks that created the future or passed its capability on may long have ended. Since v0.13 two classes of states that were deadlocks have steps: a receiver whose channel is closed, for instance because every task that held a send end has ended, and a sender whose channel is abandoned (§3.3). This holds for channels whose ends were handed out separately; a receiver that holds the name `c` keeps its own channel open and waits as before. Deadlocks through channels (a receiver that waits while live tasks hold send ends and never send, or a cycle of full mailboxes) remain possible; see §6, item 1a. Deadlock-freedom in this sense is a safety property, the absence of a reachable `δ`, and has nothing to do with fairness: the execution that reaches a deadlocked state is finite and fair. Whether a task that is *not* deadlocked is eventually served is a different question (§3.7; §6, item 1b).

### 4.5 Metatheory regression cases

The cases below are small configurations that a formalization of §4 can easily get wrong; most were found as errors in earlier wordings of this specification. None of them is a program that misbehaves; each is a statement that a formalization must get right, and a mechanization of §4 (§6, item 8) should contain each as a test of its definitions before any proof is attempted. They play for §4 the role that §2.6 plays for the type checker.

| # | Configuration | What must hold | What goes wrong otherwise |
| --- | --- | --- | --- |
| R1 | `P = (∃z:int) (z = 0) . 0`, `Γ = {a : stringᵘ}`, `Γ' = {r : stringᵘ}`, `ρ = [a ↦ r]`; step R-EXISTS | The step has a representative whose new variable is outside `dom Γ'`, and for it the realization extends, e.g. to `[a ↦ r, z ↦ z']` over `{r : stringᵘ, z' : intᵘ}` (Lemma 4(iii-a), (iii-b)) | Choosing `r`, which is fresh for the process `Pρ = P` only, gives `a ↦ r` and `z ↦ r`: `r` would be both `string` and `int` |
| R2 | `Γ = {x : stringᵘ}`, `k(0) . 0` with `k(n) :- (∃z:int) (z = 0) . 0`; tracked call of Corollary 1.1 | The tracked execution is `⟨x ; (∃z:int) (z = 0) . 0⟩`, `⟨x ; (z' = 0) . 0⟩`, `⟨x ; 0⟩`; the return map is the identity on `x` | Choosing `x` as the new variable turns the tracked `string` entry into `0` |
| R3 | `make(x) . 0` with `make(y) :- (y = 7) . 0`; intermediate task written `(x = 7) . 0` or `(z = 7) . 0` | Both representatives give the tracked call `⟨7 ; 0⟩` and the return map `[x ↦ 7]` | Restricting the unifier `[z ↦ 7]` literally to `x` loses the binding |
| R4 | `Γ = {x : intᵍ, y : intᵘ}`, `P = out⟨x⟩ . 0`, `θ = [x ↦ y]` | `Γθ = {y : intᵍ}`, and `out⟨y⟩ . 0` is typed under it (definition before Lemma 1) | Keeping `y`'s old mode `ᵘ` makes the image untypable |
| R5 | `ρ = [x ↦ z]` from `{x : intᵘ}` to `{z : intᵘ}`, `P = (x = 0) . 0`, step with `θ = [z ↦ 0]` | `ρ` is a realization but is not admissible for its source context; Lemma 4(i) goes through the renamed copy; after the step `ρ ; θ = [x ↦ 0]` with domain `{x}` | Applying Lemma 1 to `ρ` directly violates (A2); the ordinary composite `ρθ` also binds `z`, outside the context |
| R6 | `Γ = {x : intᵘ}`, `Π = {u : prom(int)}`, `P = (x = 0) . (u := 0) . 0`, `Γ' = {u : intᵘ}`, `ρ = [x ↦ u]` | `ρ` is **not** a realization for `Π`: `dom Γ' ∩ pv(Π) ≠ ∅` | `(u = 0) . (u := 0) . 0` uses `u` as a value variable and as a promise variable |
| R7 | A world containing every channel name, `alloc(0) . 0` with `alloc(n) :- (νc:int,1) 0`; or `M` defined on every channel name but one and two tasks `(νc:int,1) 0` | Neither is a context or a state of this specification: contexts and stores are finite (§2.1, §4.1) | Lemma 4(iv), preservation and progress fail for lack of a fresh name |
| R8 | The traversal of a query with one table row, ended at `([], Y)` | (I3), exhausted case: the whole tree is visited and `Y` lists its one success leaf | "To the left of the first entry" is undefined for the empty stack |
| R9 | `Γ = ∅`, `B = src(z) . 0` with `src : ch(int)`, `P = 0`, `O_P = {z}`; Lemma 2(ii) | The lemma does not apply: `O_P ⊄ dom Γ`, and `{z};∅;Δ;∅ ⊢ src(z) . 0` is not a well-formed judgment (§2.1) | The exit context has `z : intᵍ`, so `P` passes the exit test, and a body-local binder discharges an obligation by its spelling; with `src(w) . 0` the same test fails |
| R10 | `Γ = Γ' = ∅`, empty realization, `src(z) . out⟨z⟩ . 0`, input `7`; Lemma 4(iii-b) | The residual context stays `∅`, and the realization of `{z : intᵍ}` is `[z ↦ 7]` | Describing the residual context as `Γ'θ` with `θ = [z ↦ 7]` is undefined: `z ∉ dom Γ'`, against (A1) |
| R11 | `Γ = {x : stringᵘ}`, `Γ' = {z : stringᵘ}`, `ρ = [x ↦ z]`, `P = src(z) . (x = "ok") . 0` with `src : ch(int)`, input `7`; Lemma 4(iii-b) | The realized process is `src(w) . (z = "ok") . 0` with the binder renamed apart from `dom Γ'`; the successor is `(z = "ok") . 0`, the residual context stays `{z : stringᵘ}`, and the realization is `[x ↦ z, w ↦ 7]` | With the source spelling of the binder, `P₁ρ[z ↦ 7]` is `(7 = "ok") . 0`: the value is substituted for a residual variable. R10 cannot show this, its residual context being empty |
| R12 | `pred p : +int` with `p(n) :- (∃m:int) item(m) . 0`, table `item` with the row `1`, query `p(0)`; Lemma 5(e), Theorem 5(a) | The success path has history `h = (1)` at its leaf and supplies the ground clause instance `p(0) :- item(1)`; soundness follows from the path, also for a leaf that depth-first search never reaches | The query tuple is `tup(0)` at every node, so an invariant on `r` alone says nothing about the witness for `m` |
| R13 | `pred p : +int` with `p(n) :- (∃u:int) (u = 1) . (∃v:int) (v = 2) . 0`, query `p(0)`, both S-EXISTS steps choosing the name `z`; Lemma 5(e2) | The path grounding is the final history `(1, 2)`, indexed by the two introductions; the clause instance takes `1` for the binder `u` and `2` for the binder `v` | A grounding keyed by variable names would have to map `z` to both `1` and `2`. The second choice of `z` is legal: after the first unifier `z` occurs nowhere |
| R14 | `B = (∃z:int) (z = 1) . 0`, a continuation `G` with `O_G;Γ_l;Δ ⊢ₚ G` at the exit of `B`; Lemma 2ₚ | `B ▹ G = (∃z:int) (z = 1) . G` is typed with obligation `O_G`: (p-exists) needs `G` under `O_G ∪ {z}`, which follows because `z` is ground at the exit (Lemma 2ₚ(o)) | Copying Lemma 2(ii) without `Π` supplies `G` under `O_G` only, and the premise of (p-exists) is not derived |
| R15 | `p(n) :- (∃m:int) (m = 1) . 0`, query `p(0)`, S-EXISTS renaming `m` to `z`; Lemma 5(e2) | `↓` is defined for terms whose variables are free at their step; the witness for the binder `m` is the history entry of its S-EXISTS step, `1` | Applying the later unifier `[z ↦ 1]` to the bound occurrence spelled `m` does not give `1` |
| R16 | A state with `Δ(φ) = fut(int)`, `Φ(φ) = None` and a task holding `φ! : prom(string)`; §4.1 | Not well-typed: the ownership equation requires the capability at the payload type of `Δ(φ)` | The task binds `φ` to a string, and a waiter typed by `Δ` reads it as an integer |
| R17 | `proc q : −int`, `q(y) :- (y = 7) . src(z) . 0`, `src ∈ Ext`; the calls `q(x) . P` and `q(7) . P`; Lemma 4(iv), Corollary 1.1 | Both typable and both expansions typable under the same `O`, `Γ`, `Δ`. In the first the tracked output is `7` after one step of the body, before any return and in an execution that may never return; in the second it is ground before R-PROC | A formalization that states "outputs are unbound until return" or "ground only at return" proves a false lemma; either call refutes it |
| R18 | `proc skip : +int`, `skip(n) :- 0`, `Ext: out : ch(int)`; the call `skip(1) . 0` under the empty `Δ`; Lemma 4(iv) | The call and its expansion `0` are both typable although `Δ` does not extend `Δ₀`: the world premise is sufficient, not necessary. Contrast `emit(1) . 0`, whose expansion is not typable under the empty `Δ` | A formalization that states (iv) as an equivalence, typable exactly when `Δ ⊇ Δ₀`, proves a false converse |
| R19 | `probe(c) :- simulate(c) . (0 = 1) . 0`, where `simulate(c)` succeeds and exhausts iff a machine halts on `c`; the task `⟨once probe(c₀) . P, srch([], ∅)⟩` as a *candidate* state; §4.1 | A validator with a traversal witness rejects the status in one comparison whenever the witness has a non-empty stack, and accepts it only when the witness has itself reached the empty stack | A validator that searches for a justifying `k` does not terminate when the simulation diverges, which is exactly when the status is corrupt |
| R20 | `pick(s, x) :- member(x, s) . 0`, a query `pick({1}, x)`; Lemma 5(e3) | The body call is discharged by S-BUILTIN and the S-UNIFY of the chosen element; its condition in the ground clause instance is membership in `⟦member⟧` | Stating that every call atom of a body is the head of a later S-CALL instance is false: no S-CALL step exists for `member` |
| R21 | `p(x) :- (x = 1) . 0` followed by `p(x) :- p(x) . 0`; the task `⟨(d = all(x : p(x))) . P, srch(Ξ, {1})⟩` with `Ξ` the stack that the traversal has after a yield; §4.1 | After each yield the traversal returns to the same stack labels, up to `≐`, with one more copy of the answer in `Y`. The status agrees with `Dₖ` for infinitely many `k`, whose histories contain one, two or more copies of `1`; all justify it, and the witness is unique only relative to a start: R-QUERY or a supplied initial witness | Claiming that every searching state has exactly one witness, or reconstructing "the" witness of a given state, is wrong; a mechanization that proves uniqueness without the starting condition proves a false statement |
| R22 | `Π = {u : prom(int), φ! : prom(int)}`, `B = (u := 0) . (φ! := 1) . 0`, `ρ = [u ↦ φ!]`; Lemma 2(i) | `ρ` is not a capability substitution for `Π` in the sense of the lemma: it is injective on the promise variables and not on the whole of `dom Π` | `Πρ` collapses to one entry and `Bρ = (φ! := 0) . (φ! := 1) . 0` binds twice |
| R23 | The calls `set::card(({} : set(int)), n)` and `set::card(({} : set(string)), n)`; and the call `set::card({}, n)` without an ascription; (B4), (query), §2.7 | Both ascribed calls are accepted and have the completion `(0)`. The call without an ascription is typed by both instances under (query), with the same completion, and is rejected by §2.7 because the instance is open | An interpretation indexed by instances could give the two readings different answers. With (B4) the declarative rule "some instance" is sound, and the rejection is a requirement on programs, not something soundness depends on |
| R24 | A branch `⟨r, ord::lt(1, 2) . G⟩` and a branch `⟨r, ord::lt(2, 1) . G⟩`; S-BUILTIN, Lemma 5(b), Lemma 8 | The first has the single child `⟨r, G⟩`, with no equation, typed as `G` was; the second has no child and is a failure leaf | Treating a test as a call that must bind something, or giving a failed test a child, breaks the count of children that (I2) and the lifting step of Theorem 5(b) rely on |
| R25 | `p(x) :- int::div(1, 0, x) . 0` with `pred p : −int`; the ground atoms `p(v)` | No `p(v)` is in `M_{Cls,Δ}`: no tuple `(1, 0, v)` is in `⟦int::div⟧`. Operationally the branch is dropped by S-BUILTIN with `k = 0`. Soundness and completeness agree, and no error occurs in the search | Modelling a partial built-in by an error or by an arbitrary default value (`0`, say) makes Theorem 5 false in one direction |
| R26 | `len` of §2.6 and the realized query `len(cons(c, nil), n)` in a world with `c : ch(int)`; Lemma 10(a), (b), S-CALL | The call is at the instance `α ↦ ch(int)`, which is allowed for an unrestricted parameter. The variant of the second clause has the binders `(∃h:ch(int)) (∃t:list(ch(int)))` and is well-typed in that world | Typing the variant with `α` left in its binders gives a branch whose context is not one of closed types, and the branch invariant (Lemma 5) has no meaning for it |
| R27 | The task `⟨(∃q:rat) (q = 4/2) . outq⟨q⟩ . 0, run⟩` with `outq : ch(rat) ∈ Ext`; after R-EXISTS and R-UNIFY the process is `outq⟨2⟩ . 0`; (lit), Theorem 1 | `2` has the type `rat`, so (send) types the process. The value has no trace of the literal `4/2` it came from | A type system in which an integer numeral has the type `int` only loses subject reduction at this step. That integer literals are also of type `rat` is forced by the values, and is not a convenience |
| R28 | `pred d₁ : +α`, …, `pred dₖ : +α` with `dᵢ(x) :- dᵢ₊₁(pair(x, x)) . 0` for `i < k` and `dₖ(x) :- 0`; the query `d₁(0)`; Lemma 10(c) | Each `dᵢ` is a group of its own and is used at one instance: `Inst` has `k` pairs. The type argument of `dᵢ` has 2^(i−1) occurrences of `int` | Finite is not small: an implementation that generates a layout per instance, or a proof that bounds the size of types by the size of the program, must expect exponential growth. N24 of §2.6 is the rejected program with infinitely many instances |
| R29 | The realized calls `ord::lt(1, 2)` and `set::to_list({1, 2}, l)`, typed at `int` and at `rat`; (B4), §2.7, Lemma 10(d) | Both instances type each call, and the completions are the same: `()`, and `(cons(1, cons(2, nil)))`, a value of type `list(int)` and of type `list(rat)`. §2.7 reads the literals at `int`; the other reading gives the same execution | If the integer `1` and the rational `1` were different values, the two readings would give different answers to `ord::eq(1, x)` for a rational `x`, and the convention for literals would decide the meaning of programs |
| R30 | `Φ = M = ∅`, no `Ext`, `Δ = ∅`, and the one task `⟨(νc:⋄α, 1) c(y) . (∃x:⋄α) (x = y) . 0, run⟩`; §4.1, Theorem 1 | The task is **not** typed in a state: the types written in its binders are not closed. With only "every type in `Δ` is closed" it would be, by (newc), (recv), (exists) and (unify) at `⋄α`; after R-NEWC every admissible world gives `c` a type `ch(τ)` with `τ` closed, (recv) gives `y : τ`, and (unify) needs `⋄α = τ` | Preservation fails for a state that the definition admits. No program reaches such a state (`P₀` and all variants are closed), so the fault is in the definition only. Dropping every closedness condition, on `Δ` as well, also restores preservation; the conditions are kept because the model of §3.4 is over the universes of closed types |
| R31 | `pred nl : +int` with `nl(x) :- ¬lead(x) . 0`, `lead` of §5.3, and the task `⟨once nl(0) . P, srch([⟨tup(0), ¬lead(0) . 0⟩], ∅)⟩`; S-NOT, Lemma 5(b), Theorem 2, Theorem 5(b) | `𝒯(lead(0))` is infinite and has no success leaf, so the branch is divergent: S-NOT puts the same stack back, the task takes R-SEARCH steps forever, and the run is infinite. `lead(0)` is not in the model and `nl(0)` is, so this is the case in which the search loses an answer; (b) holds by its second alternative | With "no step" for this case the task has no transition, Theorem 2 fails, and a program whose other tasks have ended is reported as deadlocked while its implementation is still searching. |
| R32 | `pred late : −int` with `late(x) :- late(x) . 0` and `late(x) :- (x = 1) . 0`, `pred nlate : +int` with `nlate(x) :- ¬late(x) . 0`, and the query `nlate(1)`; S-NOT, Theorem 5, per-query obligation | `late(1)` is in the model, by the second clause, but the traversal of `late(1)` descends the first clause forever and yields nothing. The node is divergent. `nlate(1)` is not in the model, so no answer is lost, and none is given: `if nlate(1) …` takes neither branch | An engine that searches the clauses of `late` in parallel finds the answer, fails the negated call and takes the else-branch. That is the right truth value and the wrong behaviour: the query must diverge, as `once late(1)` must. |
| R33 | `pred r : −int` with `r(x) :- (x = 1) . 0` and `r(x) :- ¬lead(0) . (x = 2) . 0`, `pred nr : −int` with `nr(n) :- (n = count{x:int \| r(x)}) . 0`, and the query `nr(n)`; S-AGG, Theorem 5(a) | The model has `r(1)` and `r(2)`, so `nr(2)` and no other atom of `nr`. The traversal of `r(x)` yields `x = 1` and then stands at a divergent node; it is infinite, S-AGG steps to itself, and `nr(n)` has no answer | If a divergent branch had no step, the traversal of `r(x)` would be finite without being exhausted, and "finite with the answers yielded" would give `n = 1`: an answer that is not in the model, against soundness. |
| R34 | `pred cnt : +list(α) × −int` with `cnt(l, n) :- (n = count{x:α \| elem(x, l)}) . 0`, `elem` of §2.6, a world `Δ` with `c : ch(int)`, a world `Δ' ⊇ Δ` with a further channel `c'`, and the atom `cnt(cons(c, nil), 1)`; Theorem 5(f) | The atom is in both models. The set `S` ranges over `Val_Δ(ch(int))` in one world and over the larger `Val_Δ'(ch(int))` in the other, and is `{(c)}` in both, because `elem(x, cons(c, nil))` holds for `x = c` only: names come from the inputs | A proof of (f) by monotonicity of the model fails, since `S` could grow with the world as far as its definition shows; and a proof through completeness of the search fails, since completeness is conditional. |
| R35 | `data box = box(snd(box))`, a channel `c : ch(box)` with `M(c) = (box(c⁺), 1)`, and one task, first `⟨c⁻(x) . 0, run⟩`, then `⟨0, run⟩`; `reach`, Lemma 11 | With the first task `c⁻` is reachable, hence the message and `c⁺`: the channel is neither closed nor abandoned, and the task can receive the end and could send on it. With the second task no name of `c` is reachable: the channel is closed and abandoned, although `c⁺` occurs in the state, and settling empties the queue | Counting the occurrences of ends in the state keeps this channel open for ever; and treating a queue's content as reachable regardless of receivers would keep every channel open that was ever sent its own end. |
| R36 | The state of B38 (§5.3) after the client's send: `Φ(φ) = None`, no task holds `φ!`, the message `⟨7 ; φ!⟩` is in the queue of `c`, and the server still holds `c⁻`; then the server's step to `0`; §4.1, Theorem 1, Theorem 3(b) | The first state is well-typed with the message as the owner of `φ!`. The server's step makes `c` abandoned, and settling, as part of that step, empties the queue and sets `Φ(φ) = Err(dropped)`; both sides of the ownership equation lose `φ!` | With tasks as the only owners the first state violates the equation and preservation fails at R-SEND. Without settling the second state has an unresolved future whose capability nobody can ever hold, and the client waits for ever. |
| R37 | `M(c) = (ε, 1)`, no mark, and the single task `⟨c⁻(x) . 0, waitc(c)⟩`; Theorem 2, R-HALT-δ, §4.4 | `c⁺` and `c` are unreachable, so `c` is closed, R-WAKE is enabled, and the state is not deadlocked. The run continues with R-WAKE and R-RECV-END and ends `err(closed) ✓`. With the task `⟨c(x) . 0, waitc(c)⟩` instead, the task holds `c`, the channel is not closed, and the state is deadlocked, as in v0.12 | Emitting `δ` for the first state; or closing the channel of the second, which would change the outcome of v0.12 programs. |
| R38 | The state of B44 (§5.3) after the failure of `duo`: its group has the mark `fail`, its one remaining member is `⟨wait ψ(x) . out⟨x⟩ . 0, waitf(ψ)⟩` (or has not started), `Φ(φ) = None` and the group holds `φ!`; R-WAKE, R-KILL, settling | The member is doomed: R-WAKE and then R-KILL are its only steps. `φ` is resolved, with `std::failed(std::fail)`, by the settling of the R-KILL step and not before, so the maker of the group cannot bind `ψ` while the member exists | Resolving `φ` at the failure lets the maker continue and bind `ψ`; the member, not yet removed, then reads it and sends on `out`. Removing all members in the failing step avoids that, and cannot be implemented by a runtime whose members run on other processors. |
| R39 | `(νc:int, 1) (νψ:rcv(int)) (ψ! := c⁻) . c⁺⟨1⟩ . out⟨0⟩ . 0`, after the bind: the process is `c⁺⟨1⟩ . out⟨0⟩ . 0` and `Φ(ψ) = Some(c⁻)`; abandoned and plainly abandoned, R-SEND, R-SEND-GONE | No task holds `ψ`, so `c⁻` is not reachable and `c` is abandoned; but `c⁻` occurs in the state, so `c` is not plainly abandoned. Both steps apply, and the program has the two completed traces `err(closed) ✓` and `out!0 ✓`. Without the bind (§5.3, B46) the channel is plainly abandoned and only the first is possible | Requiring `err(closed)` here requires a reachability analysis at every send. Allowing `out!0` in B46 as well leaves a program without any way to rely on a send to nobody failing. |
| R40 | `proc emit : +int` with `emit(n) :- out⟨n⟩ . 0`, `out ∈ Ext`, and the state with the one task `⟨emit(1) . 0, run⟩`; Lemma 11, R-PROC | `out ∉ reach(S)`: no process mentions it. After R-PROC the task is `out⟨1⟩ . 0` and `out ∈ reach(S')`, although the step allocated nothing. The lemma allows this as its third case, and the stability of closed and abandoned channels is not affected, since `out` has no mailbox | The statement without the third case is false for this step, and a proof of it cannot be completed. |

**Notes on the cases.** The explanations below were written where the definitions and lemmas are stated and are kept here, so that the statements in §4.1 to §4.3 can be read without them. Each note belongs to the row of the same number; the last two belong to no row.

- **R1.** Lemma 4(iii) is about a representative of the step, and not every representative will do. A step may introduce a variable, and the rules only ask that it be fresh for the task, that is, for the running process `Pρ` (§3.1). The residual context `Γ'` may contain variables that do not occur in `Pρ`. Take

  ```
  P  = (∃z:int) (z = 0) . 0        Γ  = {a : stringᵘ}        Γ' = {r : stringᵘ}        ρ = [a ↦ r]
  ```

  `P` is typed under `Γ` by weakening, `a` does not occur in it, and `Pρ = P`. R-EXISTS may choose `r` as its new variable, because `r` does not occur in the running process. Extending the realization as prescribed then gives `a ↦ r` and `z ↦ r`, and no residual context types `r` both as `string` and as `int`. The successor task is not at fault: its free variable can be renamed (§3.1). What fails is the claim for that particular representative. In the example, the lifted step chooses some `z'` other than `r`, and the realization `[a ↦ r, z ↦ z']` over `{r : stringᵘ, z' : intᵘ}` is well-formed.

- **R2.** Joint renaming of the tracked call of Corollary 1.1 does not settle the choice of a *new* variable. The rules ask for a variable that is fresh for the task (§3.1), that is, for its process, and the tuple may contain variables that the process does not. By weakening, `k(0) . 0` is typed under `Γ = {x : stringᵘ}` although `x` does not occur in it, and the corollary tracks `x` because it tracks all of `dom Γ`. With

  ```
  proc k : +int
  k(n) :- (∃z:int) (z = 0) . 0
  ```

  R-EXISTS may pick `x` itself as the new variable, since `x` is absent from the process `(∃z:int) (z = 0) . 0`. Applied to the tracked call this gives `⟨x ; (x = 0) . 0⟩`, and the next unifier turns the tracked entry of type `string` into the integer `0`. Picking a variable outside the tuple gives `⟨x ; (z' = 0) . 0⟩` and leaves the entry alone. The two are not joint renamings of each other, so "the" tracked execution was not well-defined. The process is the same in both cases; only the bookkeeping differs, and the first choice is simply wrong bookkeeping: it identifies an entry variable with an unrelated local.

- **R5.** With `Γ = {x : intᵘ}`, `Γ' = {z : intᵘ}` and `ρ = [x ↦ z]`, the process `(x = 0) . 0` is realized as `(z = 0) . 0`, and the step applies `θ = [z ↦ 0]`. The ordinary composite `ρθ` also maps `z` to `0`, a variable that the updated context `{x : intᵍ}` does not contain; `ρ ; θ = [x ↦ 0]` has domain `{x}` and realizes it.

- **R6.** Without the condition `dom Γ' ∩ pv(Π) = ∅` in the definition of a realization, `Γ = {x : intᵘ}`, `Π = {u : prom(int)}`, `P = (x = 0) . (u := 0) . 0`, `Γ' = {u : intᵘ}` and `ρ = [x ↦ u]` would satisfy the rest of the definition and yield `(u = 0) . (u := 0) . 0`, in which `u` is at once a value variable and a promise variable; no α-renaming repairs a collision between free variables.

- **R7.** Finiteness of contexts is a condition and not only a convention. With an infinite `Δ` that contains every channel name, and `proc alloc : +int` with `alloc(n) :- (νc:int,1) 0`, the call `alloc(0) . 0` would be typable, since (proc) looks only at the signature, while its expansion `(νc:int,1) 0` would not, because (newc) needs a `c ∉ dom Δ` and there is none: Lemma 4(iv) would be false for that world.

- **R9.** The condition on `O_P` is not implied by the one on free variables, because an obligation need not occur in `P`. Take `Γ = ∅`, `B = src(z) . 0` for `src : ch(int)`, `P = 0` and `O_P = {z}`. At the only exit of `B` the receive has put `z : intᵍ` into the exit context, so `P` passes the exit test for `O_P`; but `z` is a local binder of the body, not a variable of the caller, and the conclusion `{z};∅;Δ;∅ ⊢ src(z) . 0` would either carry an obligation that is not in scope or let the spelling of a bound variable discharge it. With the body written `src(w) . 0`, which is the same body, the exit test fails.

- **R10.** Writing the result as `Γ'θ` for `θ = [x ↦ v]` would be meaningless, since `x ∉ dom Γ'` and `θ` is not admissible for `Γ'` by (A1). For example, with `Γ = Γ' = ∅`, the empty realization and `src(z) . out⟨z⟩ . 0`, an input of `7` leads to `out⟨7⟩ . 0`: the residual context is still empty, and the realization of `{z : intᵍ}` is `[z ↦ 7]`.

- **R11.** The freshness of `x` for `Γ'` is needed for the displayed equation, and typing does not provide it. With `Γ = {x : stringᵘ}`, `Γ' = {z : stringᵘ}`, `ρ = [x ↦ z]` and `P = src(z) . (x = "ok") . 0` for `src : ch(int)`, the binder `z` is fresh for `Γ` and collides with the residual variable. The capture-avoiding realization is `src(w) . (z = "ok") . 0`, and receiving `7` leaves `(z = "ok") . 0`, as it should. Computing `P₁ρ[z ↦ 7]` with the original spelling of the binder gives `(7 = "ok") . 0` instead, which is not the successor of any step. With the binder renamed to `w` first, `P₁(ρ, w ↦ 7) = (z = "ok") . 0`.

- **R12.** Parts (a) to (d) of Lemma 5 do not record what became of a local variable, and for a ground query they record nothing at all: with `pred p : +int` and `p(n) :- (∃m:int) item(m) . 0`, the query `p(0)` has `r = tup(0)` from the root to the success leaf `⟨tup(0), 0⟩`, and the witness chosen for `m` leaves no mark on `r`. In the example, the only success path of `p(0)` over a table `item` with the row `1` has `h = (m')` at the S-EXISTS step and `h = (1)` at the leaf, and the instance is `p(0) :- item(1)`.

- **R13.** Names cannot serve as keys, because a name may be introduced more than once on a path. With `p(n) :- (∃u:int) (u = 1) . (∃v:int) (v = 2) . 0` and the query `p(0)`, the first S-EXISTS may choose `z`; after S-UNIFY the history is `(1)` and `z` occurs nowhere, not in the goal, the history or the typing context, so the second S-EXISTS may choose `z` again. The final history `(1, 2)` is right, and a map from the name `z` could not send it to both values.

- **R14.** Lemma 2(ii) does not carry over to the pure judgment by deleting `Π`. For `B = (∃z:int) (z = 1) . 0`, `B ▹ G = (∃z:int) (z = 1) . G`, and (p-exists) asks for `G` under the obligation `O_G ∪ {z}`, whereas an exit test in the style of Lemma 2(ii) supplies it under `O_G` only.

- **R15.** `↓` is deliberately not defined for a term under an unexecuted binder. In `p(n) :- (∃m:int) (m = 1) . 0`, on the success path of `p(0)`, S-EXISTS may rename `m` to `z`, and the later unifier is `[z ↦ 1]`; applying it to the earlier occurrence spelled `m`, which is a bound variable, does not give `1`.

- **R17.** The outputs of a call may be ground before its normal return, and before the call. With

  ```
  proc q : −int
  q(y) :- (y = 7) . src(z) . 0
  ```

  and `src ∈ Ext`, the call `q(x) . P` expands to `(x = 7) . src(z) . P` and, one step later, the tracked output is `7` while the body waits for an input that may never come: the output is ground and the procedure has not returned, and perhaps never does. In `q(7) . P` the output actual is ground before expansion, since a `−` position accepts any term of its type (§2.5), and the body's equation is then a test. Neither case conflicts with the statement above, which is about what the R-PROC step does, or with Corollary 1.1, which gives an upper bound on when groundness is reached and no lower bound.

- **R18.** The world premise cannot simply be dropped, and it is sufficient uniformly; it is not necessary for each individual expansion. With `Ext: out : ch(int)` and `emit : +int`, `emit(n) :- out⟨n⟩ . 0`, the call `emit(1) . 0` is typable under the empty `Δ`, since (proc) needs only the signature and the argument, but its expansion `out⟨1⟩ . 0` is not: the body mentions `out`. Clause bodies are typed under `Δ₀`, so `Δ ⊇ Δ₀` is a condition under which **every** expansion is typable, by weakening (Lemma 4(ii)), and that is all the lemma claims. A particular expansion may need less: with `skip : +int` and `skip(n) :- 0`, the call `skip(1) . 0` expands to `0`, which is typable under the empty `Δ` and under a `Δ` that omits an environment channel the body does not use. The exact condition for one clause is that `Δ` types the channel and future names its body mentions; the lemma does not state it because no proof needs it.

- **R19.** "Agrees with some configuration `Dₖ` of the reference traversal" quantifies over `k`, and whether a given candidate status has such a `k` is not decidable in general. Let `simulate(c)` be a well-moded ground computation that succeeds once and exhausts if a deterministic machine halts on `c`, and diverges otherwise, and let

  ```
  probe(c) :- simulate(c) . (0 = 1) . 0
  ```

  For `once probe(c₀)` the candidate status `srch([], ∅)` satisfies the invariant exactly when the simulation halts: there are no answers either way, and only the halting case reaches the empty stack. A checker that looks for a matching `k` runs forever on the corrupt status in the diverging case, which is the case it is meant to diagnose. This is no defect of the invariant, which is used in proofs about reachable states, and it does not concern source type checking, which never sees a search status. It matters for a validator of states.

- **R22.** Injectivity on the promise variables alone is not enough, because an image may collide with a capability that is already in the context: for `Π = {u, φ!}`, the map `u ↦ φ!` is injective on the single formal `u` but collapses `Π` to one entry, and `(u := 0) . (φ! := 1) . 0` becomes a double bind. Likewise `ρ(u) = ρ(v) = φ!` collapses `{u, v}`.

- **Lemma 2(ii), a continuation with a free promise variable.** For example, in `use(u) :- skip(0) . (u := 0) . 0` with `proc skip : +int`, the continuation `(u := 0) . 0` of the call has the free promise variable `u`, which belongs to `Π_P = {u : prom(int)}` and to no `Γ`; expanding `skip` threads this continuation through its body with `Π_P` carried along unchanged.

- **Theorem 3(c), an owner that never acts.** The owner may be suspended, run forever, or sit in status `run` without ever taking a step: with a waiter on `φ`, the owner `src(x) . (φ! := x) . 0` for `src ∈ Ext`, and `spin(0) . 0` in parallel, an execution in which the environment never supplies input and the spinner runs forever is fair, and the owner takes no step and is never suspended. Without the spinner the same situation is a finite waiting execution (§3.2): the waiter is suspended, the owner is in `run` with only its input enabled, and the state is quiescent, not deadlocked.

---

## 5. Evaluation model (informal, implementation contract)

- **CPU scheduler.** Tasks in status `run` or `srch` are distributed over cores by work-stealing deques; each task is a lightweight fiber. Suspended tasks live in per-resource queues and are re-injected by R-WAKE.
- **Fairness is required.** A conforming implementation must produce **only fair executions** in the sense of §3.7. The liveness statements of §4 (Theorem 3(c), and the guarantee below that a lone bulk query returns) are therefore guarantees to the programmer, not conditional properties that an implementation may fail to deliver. The requirements F1 to F6 are normative. What suffices for them, what is recommended and what an implementation may claim in addition are listed after them and are not requirements. Reasons and counterexamples are in Appendix C under the same labels.

  *Definitions.* A **yield** of a task is a point at which the scheduler can run something else: a safe point, a preemption, or a suspension (R-WAIT-SUSP, R-RECV-EMPTY, R-SEND-BLK). A task is **scheduler-ready** in a state if it has status `run` or `srch` and an enabled transition of its own other than an environment input `c?v`; by the case analysis of Theorem 2, the tasks in status `run` or `srch` that are not scheduler-ready are exactly those whose head is a receive `c(x)` on a channel `c ∈ Ext`, whose only transition is R-IN. A task is **scheduled** when a worker executes a step of it. "Runnable" in this section means scheduler-ready. An **enabling operation** of a resource is an operation that makes the guard of an R-WAKE instance true: a send into a mailbox, a receive that frees a slot, the bind or the poisoning of a future.

  - **F1, eventual yielding** (clause (i)). No task executes on a worker forever without a yield. No uniform bound on the number of steps between two yields is required.
  - **F2, eventual scheduling** (clause (i)). Every task that stays scheduler-ready is eventually scheduled. Selecting a task is not scheduling it: every selection must be followed, after a finite delay, by a step of the selected task.
  - **F3, external receivers.** A task at a receive on an environment channel is not scheduler-ready, and an implementation may take it off the run queue and park it on the channel; doing so is correct and is not starvation. In the model the task keeps status `run`, there is no R-WAKE for it, and the step that ends the parking is the R-IN step itself, with label `c?v`; after it the task is scheduler-ready whenever its new head is not another external receive. No bound on when an offered input is taken is imposed here; that belongs to the environment interface (§3.2).
  - **F4, the wake is performed by the enabling operation** (clause (ii)). An enabling operation must, atomically with its change of the resource and **while the guard of R-WAKE holds**, select an eligible waiter and wake it **logically**: from that point the task has status `run` and is no longer in the wait queue. The implementation operation thus represents two transitions of the model in immediate succession, for instance R-SEND followed by R-WAKE, and the R-WAKE step is taken in a state in which it is enabled. Only the **physical dispatch**, putting the task on a run queue and running it, may be deferred, and it must eventually occur, which is F2 for a task in status `run`. Waking immediately, dispatch included, is the special case with no deferral. A record that a wake is owed, with the status change left to a later worker, does not satisfy this requirement. The logical wake reserves nothing: the woken task may find the message or the slot taken when it runs, and then re-suspends.
  - **F5, suspension does not lose the condition** (clause (ii)). The check that leads to a suspension (R-RECV-EMPTY, R-SEND-BLK, R-WAIT-SUSP) and the entry into the wait queue are atomic with respect to the enabling operations, so a task cannot suspend on a condition that has just become true and miss its wake.
  - **F6, choice of the waiter** (clause (ii)). The waiters chosen by F4 must be chosen so that a suspended task whose wake is enabled infinitely often is eventually woken. When a future is resolved, all its waiters are woken.

  *Not required.* Channel service: fairness guarantees waking, and a woken receiver or sender may lose the message or slot to a competitor and re-suspend, so nothing here excludes starvation on channels (§3.7); an implementation may use FIFO hand-off, but programs cannot rely on it in v0.13 (§6, item 1b). Any obligation on the environment. A bound on the steps between two yields. Bounded bypass. Any wall-clock bound.

  *Sufficient, not required.*
  - For F1: safe points at every procedure expansion (R-PROC) and at least once every bounded number of search steps (R-SEARCH), for `run` tasks as much as for `srch` tasks. The steps of a search that decides a negated call or an aggregate count as search steps here: one R-SEARCH step by S-NOT or S-AGG is not a bounded computation, and may be an infinite one, so the safe points lie inside it. These give eventual yielding and no uniform bound.
  - For F2: a first-in first-out run queue, also when the task set grows. A last-in first-out queue does not suffice: it never returns to the first task.
  - For F6, given F4 and F5: waking all waiters of the resource at each enabling operation; or waking one waiter per enabling operation (one per message entered, one per slot freed), taken from the head of a first-in first-out wait queue, with a re-suspending task entering at the tail. An unfair choice, for example always the most recent waiter, does not suffice.

  *Recommended, not required.* Counting **every** transition of a task against a scheduling quantum, or preemption by timer: either gives a uniform bound between yields, for latency or for predictable time slices, and may replace the rule-specific safe points. Bounded bypass in the scheduler, as defined next. No theorem uses either.

  *Optional claim: bounded bypass.* If an implementation claims bounded bypass, the claim is stated as follows, so that it means the same for every implementation. A task is **waiting** while it is scheduler-ready and available for selection and no worker has selected it. A **scheduling decision** is the event in which a worker selects a waiting task, for instance by removing it from a queue; it is an event of its own, distinct from the first step the worker then executes for the task. A **waiting interval** of a task starts with the event that makes it available for selection, which follows its creation, the physical dispatch after its wakeup by R-WAKE, or its yield at a safe point or preemption, and it ends with the decision that selects the task. The interval does not extend to the task's first step. An interval that has ended starts afresh when the task is next made available, and a task that ceases to be runnable while waiting leaves its interval without a decision. Decisions are counted globally, over all workers, from the start of the interval up to and including the decision that ends it. The claim is: every waiting interval contains at most `f(n)` decisions, where `n` is the number of waiting tasks at the start of the interval, the task itself included, and `f` is a function the implementation states. The bound cannot be a constant, because the task set can grow (§3.1). A first-in first-out queue shared by the workers, with atomic insertion and removal, has `f(n) = n`: at most `n − 1` tasks are ahead, each removal is one decision, and the task's own removal is the `n`-th. The **dispatch delay**, from the selection of a task to its first step in that turn, is a separate quantity, measured in time or in steps of other workers; a bounded-bypass claim says nothing about it, and an implementation that wants to bound it states that as a second claim. A parked external receiver (F3) is not waiting.
- **Exit status.** The process that runs a program ends by itself only when the run **halts**, that is, when it emits an outcome label (§3.2, §4.4). The requirements are X1 to X5.
  - **X1, halted runs.** When the run halts, the implementation exits, and its exit status is a function of the outcome of the run (§4.4). Only `err` labels count as errors here; a failure that a group caught (`caught(e)`, §4.4) does not. The four outcomes have four distinct statuses: *successful* (`✓`, no `err`), *completed with errors* (`✓`, some `err`), *deadlocked* (`δ`, no `err`), *deadlocked with errors* (`δ`, some `err`). The status for *successful* is the platform's success status, and no other run ever exits with it. Recommended values, where exit statuses are small integers: `0`, `1`, `2`, `3` in the order given.
  - **X2, waiting runs.** While the state is quiescent (§4.4), the implementation keeps running and remains ready to take input on every environment channel on which a task is receiving. It reports **no exit status**, because the run has not ended: it must not exit, and it must not turn a wait into `✓` or `δ`, after a timeout or otherwise. Quiescence may be reported as a diagnostic or a test-mode notification (§5.2), never as an outcome.
  - **X3, infinite runs.** A run that does not halt and is not waiting likewise has no exit status. The implementation does not end a run because it is long, because it has produced no output for some time, or because it appears to loop.
  - **X4, termination from outside.** A waiting or infinite run ends only when something outside the program ends it: the operator, a signal, a supervisor, a harness that stops the run (§5.1, G19; §5.2, S6). If the platform reports that termination itself, nothing is required. If the implementation handles the request and exits, it uses a status of its own, *terminated*, which is distinct from the four of X1, and in particular is never the success status. It should then say, as a diagnostic, whether the state was quiescent at that moment (a waiting run: no task could move without the environment) or not (a running one), and whether an `err` label had been emitted. This describes the prefix that was executed. It is not an outcome, and no outcome label is emitted.
  - **X5, resource stops.** When the implementation stops a program because a resource limit was hit (Task creation, below), it exits with a status distinct from those of X1 and X4, and never with the success status.

  A waiting run and an infinite run are thus treated alike, as they are in §4.4: neither has an outcome, and neither has an exit status. They differ only in the diagnostic of X4, and that difference is decidable at the moment of termination, since quiescence is a property of the current state; whether a run that is not quiescent would ever have halted is not decidable, and the implementation makes no claim about it. Recommended values for X4 and X5 are `4` and `5`.
- **Deadlock diagnostic.** When a run halts with `δ`, the implementation must report, before it exits, **every task that remains and the resource it is blocked on**: for each task its status, `waitf(φ)`, `waitc(c)` or `blk(c)`, with the future or channel named. By Theorem 2 these are all the tasks of a deadlocked state, and none of them has an enabled wake. The implementation should add what it has: the source position of the blocked action; for a future, which task owns its write capability (in a deadlocked state the unique owner of an unresolved future is itself one of the blocked tasks, by Theorem 3(b)); for a channel, the occupancy and capacity of its mailbox; and a cycle of tasks waiting on one another, if there is one. The report goes to a diagnostic channel of the implementation. It is not part of the trace: it adds no label, it is not an event of §5.1 to §5.3, and the equivalences of §3.2 do not see it. Task identities and runtime names that appear in it are the implementation's own and carry no meaning in the semantics (§3.1). For the one-line program B1 of §5.3 the report says that the single task waits on `φ` and that the same task owns `φ!`.
- **Task creation.** R-SPAWN creates a fiber that is runnable at once and falls under the same obligations as every other task. No new safe point is needed for eventual yielding: an infinite sequence of spawns by one task contains infinitely many procedure expansions, and every expansion is already a safe point. (A finite stretch can contain arbitrarily many spawns, like any other action placed after a recursive call.) The semantics puts no limit on the number of tasks, and a real machine does. Running out of memory for tasks is outside the model, like running out of stack in a deep recursion or of heap in a large search; an implementation that limits the number of live tasks must stop the program with a diagnostic when the limit is hit, and must not silently drop or indefinitely postpone a spawn, since either would produce executions the semantics does not have.
- **Pure engine.** Depth-first, clause order, occurs-check unification, as in §3.4. Tables and sets may be stored in any layout (hashed, columnar, indexed), but every call to a table, and every call of a built-in that can have more than one completion (in v0.13, `member`), inside a search must present its matches as the **complete sequence in canonical order `≺`, as a choice point that backtracking can re-enter**: when a later goal fails, the search resumes with the next match, exactly as S-CALL and S-BUILTIN push all alternatives. Functional built-ins and tests need no choice point. Selecting only the `≺`-least match of a call is **not** sufficient, because the first answer of the *query* need not come from the first match of any one call. The smallest cases are B3 for tables and B9 for `member` (§5.3). What an engine may do is skip rows that cannot match (an index lookup on a bound argument is fine, provided the remaining matches still come in `≺` order), and stop enumerating once the query form no longer needs answers: `once` and `if` discard the rest of the search after the first answer of the whole query (§3.5). `all`, `once` and `if` are always depth-first: the engine must diverge where §3.4 diverges, and under `once` and `if` it must return the depth-first first answer of the query (Lemma 6). The order of enumeration is unobservable only where the specification says so, namely in the collected set of a terminating `all`; even there the engine must terminate and diverge exactly where the reference traversal does. The exact latitude is the per-query obligation stated after Theorem 4 (§4.3). `tabled all` is evaluated against `ext(p)` (a lookup in the table computed at load time, or SLG tabling with the same result) and must always terminate. Neither choice is at the implementation's discretion (Theorem 4). It must not perform any effect during search; the syntax already guarantees this.
- **Negated calls and aggregates.** The engine decides a negated call and an aggregate by a search inside the search, depth-first and in the order of §3.4 like every other. For a negated call it stops at the first answer and fails the branch; if the sub-search is exhausted without an answer, the branch continues, with no binding. For an aggregate it runs the sub-search to exhaustion and collects the **set** of the tuple values, so an answer found twice counts once, and then computes on that set: exact sums, and `min` and `max` by `≺`. Where the rules step to themselves the engine keeps searching: it must not give up, must not answer from a table, and must not use an answer that the depth-first order does not reach (§4.5, R32). The sub-search has safe points like the search around it (F1), it reads no shared state, and its cost is not specified. Smallest cases: B28 to B34 (§5.3).
- **Closing and abandonment.** Whether a channel is closed, abandoned or plainly abandoned is defined in §3.1, and an implementation must never treat a channel as closed or abandoned when it is not. What it may notice late is exactly this, and no more:
  - *A receiver at a closed channel* may suspend and be woken later instead of taking the step for the end of the stream at once. The difference is internal steps. The wake is owed like every wake with a stable condition (§3.7): there is no bound on the delay, but a receiver must not wait for a producer that has finished (§5.3, B35), and the run must not be reported as deadlocked.
  - *The queue of an abandoned channel* may be dropped late, and its capabilities poisoned late. A waiter on such a future is woken later; it must not be left waiting, and it must never see the future resolved otherwise.
  - *A send on a channel that is abandoned but not plainly abandoned* may succeed, as R-SEND allows; by clause (iii) of §3.7 not for ever.
  - *A send on a plainly abandoned channel* fails, always: here nothing may be late (§5.3, B39 and B46). An implementation therefore keeps exact counts of the holders of each receive end, in processes, in stored values and in queued messages. A task may release a name later than its process drops it, for instance when a frame is released, but no later than its own next step with an effect outside the task, and after finitely many steps in any case; a release that happens before then is indistinguishable from the step that dropped the name having been taken at that moment. What counts cannot decide, namely ends that lie only in values or queues that nobody can reach (§4.5, R35, R39), is found by following reachability, at times the implementation chooses, and at the latest when the run would otherwise be reported as deadlocked.

  The failure mark of a channel is set in the step in which a holder fails, and it is read only at the end of the stream. A channel used through its one name is never closed while a task waits on it, so programs that do not use ends behave as in v0.12.
- **Capabilities in transit.** A message holds its capabilities while it is queued. When a channel is abandoned its queue is dropped and those capabilities are poisoned with `dropped`, in the step that made it abandoned as far as an observer can tell: no waiter may be left waiting on such a future for ever, and none may see it resolved otherwise.
- **Groups.** The outcome of a group is resolved when its last member has gone, and never earlier. After a member has failed, no other member may take a step of its own: a step of a member that has an effect outside the task (a send or a receive, a bind, a wait that reads a future, an output or an input, the creation of a task or group, raising an error) is taken only if the group has no mark at that moment, and otherwise the member is removed. Steps without such an effect that a member takes before it notices the mark cannot be observed. Members that are suspended are removed as well; they do not wait for their resource. A member in a long search is removed at a safe point of the search (F1).
- **Types.** Types, type parameters and instances are checked before a program runs and do not exist afterwards (§1.9). An implementation may share one body among all instances of a predicate or procedure, or generate one per instance; there are finitely many (Lemma 10(c)), and the behaviour is the same (Lemma 10(d)). A program with an open instance is rejected before it runs and is not repaired by a default (§2.7).
- **Built-ins.** A call of a built-in computes `C_b` exactly as §1.8 defines it. Rationals are exact like integers: numerators and denominators have no size limit, no result is rounded, and a value is shown in the written form of §1.2 and in no other. Integers have no size limit: a result is never wrapped, saturated, truncated or replaced by an approximation, and an implementation that cannot represent a result stops with the resource status of X5; it must not continue with a wrong value and must not turn the condition into `fail`. Strings are sequences of scalar values whatever their encoding in memory: lengths and positions never count bytes or code units. The cost of a built-in is not specified. One S-BUILTIN step is a finite computation (B2) but may be long, for instance a product of very large integers; eventual yielding (F1) is unaffected, since the step ends.
- **GPU phases.** Runnable `@gpu all` queries are collected into a batch (columnar, Arrow-style) and evaluated against `ext(p)`, or `ext(p)(V̄)` for the relation arguments of each query, with one kernel launch per batch. A batch is flushed when it reaches `B` queries, **or** after a timeout `t_flush`, **or** when no CPU task is runnable, so that a lone query is never delayed indefinitely. Results are returned as set values and each issuing task resumes via R-GPU-ALL or fails via R-GPU-FAIL, exactly as the rule for its own query prescribes; batching must not be observable (§5.1, case G12).
- **Extensions.** `ext(p)` for a GPU-eligible predicate without relation positions is computed bottom-up when the program is loaded, component by component in the order of §3.6 and semi-naively inside a recursive component. For a predicate with relation positions, `ext(p)(V̄)` is computed when a query asks for it, and an implementation may keep it for as long as it likes: set values are values, equal arguments give equal extensions, and nothing can invalidate a result that was kept. A negated call is an anti-join against a relation that is complete, and an aggregate is a grouped reduction over a **set of tuples**: equal aggregated values of different tuples all count (§5.1, G26), and a row derived in several ways counts once (G29). Arithmetic in the bulk layer is exact, as it is everywhere (*Built-ins*): a kernel that computes in machine words must detect every overflow and have the value computed exactly, and must not wrap, saturate or round. Tables and clauses are immutable during execution and there is no fact store: knowledge that changes is a set value that a task holds and passes to its queries (§3.6), so no snapshot and no coherence protocol is needed.

### 5.1 Backend conformance

Theorem 4(a) relates two sets of *rules*. It holds because R-GPU-ALL / R-GPU-FAIL were written to coincide with R-TAB-ALL / R-TAB-FAIL, and it validates no implementation. Whether a backend conforms is an empirical question about that backend, and the backend obligation of §3.6 covers the whole step, not only the table: a backend that computes `ext(p)` correctly can still match query arguments wrongly, lose or keep duplicates in the projection, mishandle an already-bound destination, or fail without the effects of R-ERROR.

**Requirement.** An implementation of `@gpu all` (and of `tabled all`, if it is not evaluated by the reference procedure itself) must pass **end-to-end differential tests** against a reference evaluator. The reference evaluator executes the rules of §3 literally, with `ext(p)` obtained by naive iteration of `T_p` (§3.6). A test is a complete closed program run under a harness. Comparing computed tables with `ext(p)` is necessary and not sufficient. Passing the tests is evidence of conformance, not a proof of the backend obligation.

**Harness.** The implementation under test must run in a test mode in which a harness drives it through the protocol below. The protocol is normative for the test mode only; it adds nothing to the language. It is written over abstract events, not over implementation steps: the reference semantics has no batch-submission transition, a `tabled all` step is a single transition, and an evaluator of `all` may skip internal work (per-query obligation, §4.3), so a script that named raw steps would not be portable between the reference and any implementation.

*Test programs and labels.* The harness is defined for a **fragment** of the language, and a program outside it is not a test program. A test program has the shape `P₀ = (ν…) (C₁ | … | Cₙ)`: a prefix of `(νφ:τ)` binders (possibly empty; futures only), then `n ≥ 1` components. Each component is a sequential process built from `∃` binders and these actions only:

- the three collection forms, `d = all(t : p(ū))`, `d = tabled all(t : p(ū))` and `d = @gpu all(t : p(ū))`;
- unification `t₁ = t₂`;
- output `c⟨t⟩` on a channel `c ∈ Ext`;
- `wait φ(x)` and `φ! := t` on futures of the prefix.

Everything else is excluded: `once` and `if`, receives of any kind and with them all environment input, internal channels (`νc`, and sends on them), procedure calls, `spawn`, and `|` inside a component. The reason is that the commands below do not cover them. `commit` is defined for the collection forms only, so a task standing at a `once` or an `if` could not be moved; the harness has no command that supplies an input, so a task standing at a receive on `Ext` could not be moved either; and a procedure call or a `spawn` would bring recursion or new tasks, for which there are no labels. The fragment is exactly what the cases G1 to G18, G20 and G21 use (G19 is run without the harness). The first answer of `once` and `if` is tested in §5.3, and programs that spawn or take input in §5.2. The components carry **labels** in textual order, written at the right of the program (`L`, `R`, `F`, `W₁`, …); a program with one component has the label `T`. The futures bound by the prefix are referred to by the names written in the program (`φ`, `ψ`).

*Initialization (controlled, before any script).* The harness itself performs the structural steps of the initial task: R-NEWF for the prefix binders, in textual order, then the R-PAR steps that split the composition, until every component is a task. It records the map from each label to the identity that R-PAR gave its task (§3.1) and from each prefix name to the allocated runtime name. A component keeps its identity for its whole life, because it is sequential, and the set of tasks is fixed after initialization, because nothing spawns. No component has taken a step when initialization ends; in particular the `∃` binders at the front of a component belong to that component and run under its first `release`. Initialization produces no visible event.

*Commands.* After initialization a task takes a step only under a command that names it, with one exception: the R-WAKE steps that a command performs for the waiters of a future it resolves (*Wakes*, below).

- `release(X)` authorizes task `X` to run until its next **stop point**:
  - *at a query*: a query form is at the head of its process and has not been started (status `run`); `release` does not take the query's transition. For `tabled all` and `@gpu all` the backend may at this point **stage** a request for the query (see *Staging and commitment* below), which is not a step of the task;
  - *suspended*: it has suspended (in the fragment a task can only suspend in `waitf`, on a future of the prefix). No R-WAKE instance is enabled for a task that is suspended between two commands, because the command that resolves its future wakes it;
  - *ended*: it has taken R-END and no longer exists. R-END is part of the release that reaches `0`;
  - *failed*: it has raised an error; R-ERROR, with its `err(e)` label and its poisoning, is part of that release.

  If `X` is suspended or stands at a query, the release does nothing and the harness reports a script error. Visible outputs that `X` performs on the way are events of the run.
- `commit(X, n)` requires `X` to stand at its n-th query. It authorizes the whole query and nothing after it: for `all`, the steps R-QUERY, R-SEARCH, R-ALL-ANS and the final R-ALL-DONE or R-ALL-FAIL; for `tabled all` and `@gpu all`, the single step R-TAB-ALL / R-GPU-ALL or R-TAB-FAIL / R-GPU-FAIL. The commit completes when that transition has been taken; the backend work that produces the result may be done during the commit or may have been done before it, on a staged request. If the query succeeds, `X` then stands at its continuation, in status `run`, and takes no further step until the next command that names it. The continuation is one of two things. If its head is again a query form (adjacent queries, as in G7 to G10, G16 and task `F` of G17), `X` stands at its (n+1)-th query: the next command for `X` must be `commit(X, n+1)`, and a `release(X)` is a script error, as above. Otherwise `X` is **between queries**: this is not a stop point of `release`, the next command for `X` must be `release(X)`, and a `commit` is a script error. If the query fails, the `err(fail)` label, the removal of the task and the poisoning of its futures are part of the commit.
- *Wakes.* A command in which a task resolves a prefix future, by binding it in a `release` or by poisoning it when it fails in a `release` or a `commit`, is an enabling operation in the sense of §5, F4, and the test mode is no exception to F4: the command **includes the R-WAKE step of every task suspended on that future**. These steps have the woken tasks as their actors and are the only steps a command performs for a task it does not name. A woken task `Y` has status `run` and stands at its `wait` head. It takes no further step until a `release(Y)`, which begins with R-WAIT-READY or R-WAIT-ERR and not with R-WAKE. The command reports `woken(Y)` for each such task, after its own notification. So between two commands a waiter is either suspended on an unresolved future or in status `run`; the state "suspended on a resolved future" does not occur at a command boundary.
- `inspect(φ)` reads the store entry of a prefix future and returns `None`, `Some(v)` or `Err(e)`. It is the **state oracle**: the implementation's test mode must provide it, it performs no step, and it may be issued at any point at which no command is in progress. Cases that state a requirement on the final store (G10, G17) issue it after the last command and before the outcome.

*Notifications.* Every command that completes reports where it left the task. A `release(X)` reports the stop point reached: `reach(X, n)` (at its n-th query), `suspended(X)`, `ended(X)` or `failed(X)`. A command that resolves a future then reports `woken(Y)` for every waiter it woke. A `commit(X, n)` reports `committed(X, n)` if the query succeeded, followed by `reach(X, n+1)` if and only if the continuation is itself a query, and `failed(X)` if the query raised an error. So after `committed(X, n)` alone the task is between queries, for example at `report⟨s⟩ . 0` in G1, and after `committed(X, n) reach(X, n+1)` it stands at its next query. These are **notifications, not commands**. Where a script lists a notification, it is an assertion that the preceding command reported it; if the assertion does not hold, the run fails. Scripts list only the notifications they depend on; a `committed(X, n)` that a script does not write is still reported.

*Outcome.* When the script is exhausted, the state must be terminal (§4.4): no task has an enabled program transition. The harness then takes the outcome transition R-HALT and records `✓` or `δ` as the last visible event. If a task could still move at that point, the script does not fit the program; that is an error of the test, not of the implementation.

*The default script.* For a case without an explicit script, the harness repeats the following over the labels in textual order until no task can move: if the task stands at a query, `commit` it; otherwise, if it is in status `run`, which includes a task that an earlier command has woken, `release` it. This is deterministic. For a single-component case it gives a `release(T)` up to the first query, then one `commit(T, n)` per query, with a `release(T)` between two commits only where something other than a query separates the two queries; adjacent queries get consecutive commits (G7, G8, G9, G16; in G9 the second commit fails and ends the run). A final `release(T)` runs the rest of the task if the last commit succeeded. It is not in general an alternation of releases and commits.

*Staging and commitment.* For a bulk query the protocol separates the **physical** evaluation of a request from the **semantic** transition of the task. This is the reading that §4.1 already gives of a pending batch: its tasks are still in status `run` at their `@gpu all` heads, and the engine contributes nothing to the state. Four rules make it explicit.

1. *Staging.* When a task reaches the head of a `tabled all` or `@gpu all` query (the stop point *at a query*), the backend may stage a request for it: it records the query `p(ū)`, the template and, if it wishes, the destination. A staged request is read-only. It is determined by the task's process, which no other task can change while the task stands at the head, and it is evaluated against `ext(p)`, which is immutable (§5); so staging and evaluating it early cannot yield a result different from evaluating it at the commit.
2. *Physical evaluation.* Staged requests may be evaluated at any time before their commits, alone or together with other staged requests in one physical batch. Evaluation computes the set `A_fix` of the query and may also compute the unifier of the destination with that set, or the fact that there is none; both are private to the backend. It is not a transition, produces no event and changes no component of the state `⟨Φ, M, T⟩`.
3. *Commitment.* Every **effect** of the result happens at the query's own `commit(X, n)` and only there: applying the unifier of destination and result to the continuation, or, on a mismatch, the `err(fail)` label, the removal of the task and the poisoning of its futures. Commit is the point at which the result affects the task, the store or the trace. *When* the backend computes the comparison is not constrained. The destination is part of the task's process, and by the argument of rule 1 it is as fixed as the query while the task stands at the head: variables are task-local and substitutions are applied eagerly (§3.1), so no other task can instantiate it. Comparing two immutable values early therefore gives the same answer as comparing them at the commit, and a backend may do so and keep the outcome, a unifier or a mismatch bit, privately until the commit. The requirement is on effects only.
4. *No early effect.* A result that is physically available before its commit must not advance the continuation of its task, must not make any R-WAKE instance enabled, and must not be visible to `inspect`. Until `commit(X, n)`, the task `X` is reported and treated as standing at its n-th query, and the future store is exactly what the commands issued so far have made it.

A backend need not stage: it may do all the work inside the commit. A backend whose test mode cannot hold a result back until the commit does not conform to the protocol. `all` is not staged; its search runs under its commit.

*Batch shape* is a separate requirement that applies **only to a backend that batches**. A case may name a set of queries, such as `{(F,2), (G,1)}`. Such a backend then runs each script twice. In the *shared* run, the requests of the named queries are staged as their tasks reach them, held until all of them are staged, and then evaluated together as one physical batch (rule 2); the script guarantees that this point is reached before the first of their commits, because it brings every named task to its named query first. Each result is then delivered at its own `commit` (rule 3), in the order the script gives, and a commit that comes later finds its result already computed. In the *separate* run, every request is evaluated in a batch of its own. A backend that submits a request only when its commit begins cannot form the shared batch, because commands are sequential and a commit completes before the next begins; staging is what makes the shared run possible, and a batching backend must support it in test mode. A backend without batching, the CPU evaluation of `tabled all`, and `all` run the scripts as they are. With "no forced flush", the flush conditions of §5 (size, timeout, idleness) must fire by themselves.

*Batch record.* Notifications, visible events and `inspect` cannot tell how requests were physically grouped: a backend that evaluates the two named requests of G17 as two singleton batches produces exactly the same observations as one that evaluates them in one batch. For the language that is the point, since batching must not be observable (§5). For the test it is a gap, because the shared run exists to put a failing and a succeeding request into one real batch, and without evidence a backend could pass it without ever doing so. A batching backend must therefore keep, in test mode, a **batch record**: one entry per physical evaluation, consisting of

- a batch identifier, distinct for each physical evaluation of the run;
- the device on which the batch was evaluated;
- the set of requests evaluated together in it, each named by `(task label, query number)` as in the scripts.

The entries say how requests were *grouped*. They do not say *when* a batch was evaluated relative to the commits, and nothing else the harness sees does either: the inspections of G17 check the timing of semantic effects on the store, not the completion of work on the device. For timing, the record is kept as part of one **test event sequence**, a single totally ordered log written by the test mode, which interleaves two kinds of entries:

- `evaluated(b)`, written by the backend when the physical evaluation of batch `b` has completed and its results are available;
- `commit-begin(X, n)` and `commit-end(X, n)`, written by the harness interface when a `commit(X, n)` command is received and when its transition has been taken (for a failing query, when the task has been removed and its futures poisoned).

Both kinds are appended to the same sequence, so their relative order is recorded and need not be reconstructed from clocks.

The record and the sequence are test instrumentation. They are **not part of StreamLog traces**: they contain no label, do not occur in `Tr`, cannot be read by any program, and the reference evaluator, which has no batches, has neither. The harness reads them after the run and checks, in addition to the pass criterion:

- *grouping.* In the *shared* run, the named requests all occur in one and the same entry; in the *separate* run, each named request occurs in an entry that contains no other request; in every run, each committed bulk query occurs in exactly one entry;
- *timing, every run.* For each committed bulk query `(X, n)` in batch `b`, `evaluated(b)` precedes `commit-end(X, n)`: no commit completes on a result that the device has not produced;
- *timing, shared run.* `evaluated(b)` for the shared batch `b` precedes the `commit-begin` of **every** named query. This is what shows that the run exercised the intended situation: all named results, including a failure, were physically available before any of them was committed, and were held back (rules 3 and 4 of *Staging and commitment*). Together with the inspections of G17 it separates the two timings that matter, completion on the device and effect on the store.

A run whose events are right and whose record or sequence does not show the required grouping or timing fails the batch-shape requirement, not the semantic one, and is reported as such. The device is recorded for diagnosis and is checked only when the test configuration names the device a query is expected to run on. A backend without batching keeps no record, and the batch-shape runs do not apply to it.

*The watchdog* is a time budget per command and per run, chosen well above `t_flush` and the cost of the case.

**Pass criterion, per run.** The criterion is about every individual run, not about the set of traces the implementation can produce. For a case with schedule set `Σ`, and for each `σ ∈ Σ`:

1. the reference evaluator, run under `σ`, yields one sequence of visible events (`c!v`, `err(e)`, outcome), since everything but the schedule is deterministic in these programs;
2. the implementation, run under the same `σ`, must produce **exactly that sequence, including the expected outcome label, on every run**. Each `(case, σ)` pair is repeated, because a backend may have nondeterminism of its own (kernel scheduling, transfer timing) that the harness does not control;
3. every case below except G11 under `all` is *known-terminating*: the reference reaches an outcome under every schedule. For these, a run that has not produced its outcome when the watchdog expires **fails the test**. The expiry is recorded as "no outcome within budget", with the events seen so far. It is a failure or a diagnostic of the implementation; it is never taken as evidence that the semantics diverges, and the watchdog is never used to "confirm" an expected divergence.

Equality of completed-trace sets is deliberately **not** the criterion, for two reasons. First, it cannot see a lost request: a backend that answers G1 correctly on some runs and silently drops the bulk request on others still has the completed-trace set `{report!{b,c,d} ✓}`, because the lost runs contribute no completed trace; yet it violates the guarantee of §5 that a lone bulk query is never delayed indefinitely. Under the per-run criterion each lost run expires the watchdog and fails. Second, set equality would require the implementation to *realize* every schedule the reference permits; a fair scheduler that always runs one continuation first would fail a case with two permitted orders although it routes every result correctly. Permitted orders are therefore driven by the harness, one schedule at a time.

**What the tests must cover.** For each operator `OP ∈ { tabled all, @gpu all }`, and additionally for `all` wherever the depth-first search terminates (Theorem 4(b) then requires the same trace):

1. *Selection*: constants in query arguments.
2. *Repeated query variables*: `p(x, x)` selects only rows with equal components; `mgu(ū, ā)` must exist.
3. *Duplicate projections*: several answers with the same `tη` yield one element; a constant template yields a singleton or the empty set.
4. *Empty results*: the query step succeeds with `{}`; an empty result is not a failure.
5. *Already-bound destinations that match*: the step is an equality test on set values, independent of the order and multiplicity in which the backend produced the rows.
6. *Already-bound destinations that do not match*: the task raises `fail`. The trace contains `err(fail)`, every future the task owns is poisoned, a waiter on such a future fails with `err(poisoned(fail))`, and the continuation of the query does not run.
7. *Recursion through cycles*: results where depth-first `all` diverges.
8. *Routing and isolation between concurrent queries*: several pending queries return to their own issuing tasks under both orders of their continuations; if one fails and another succeeds, only the failing issuer's futures are poisoned; and a lone query returns without a forced flush, also while other tasks keep the CPUs busy (case G19). A batching backend shows this for shared and for separate batches.
9. *Constructed templates*: the template is any term of its type, for instance `box(x)` or `pair(y, x)`. Eligibility restricts the clauses of the predicate to be flat (§3.6); it does not restrict the template, which is applied to each answer afterwards.
10. *Destination aliasing a query variable*: the destination also occurs in the query arguments; an unbound aliased argument is accepted.
11. *Answer bindings do not escape* (for `all`): a binding that an answer makes to a query variable stays inside the search; only the projected collection reaches the destination (§3.5).
12. *Order tests inside eligible predicates*: a test selects by the canonical order `≺`, on a data type by declaration order and on strings by scalar values, whatever codes the backend uses for constants.
13. *Negated calls*: an anti-join against a table, against a derived predicate and against a relation argument; the negated predicate may be recursive.
14. *Aggregates*: groups with no row (`count` and `sum` give 0, `min` and `max` give no row); equal aggregated values kept apart by the rest of the tuple; a row derived in several ways counted once; `min` and `max` by `≺`.
15. *Computed values*: a computing built-in in a clause outside recursion, with exact results; equal results of different rows give one row.
16. *Relation arguments*: a query with a set argument; the same predicate at two different sets, also in one batch; a relation argument passed through recursion.

**Fixture.**

```
data node  = a | b | c | d
data boxed = box(node)
data arg   = wrap(set(node)) | plain
Ext: report : ch(set(node)),  report2 : ch(set(node)),  reportb : ch(set(boxed)),  reportp : ch(set(pair(node, node))),
     reports : ch(set(string))

table edge : −node × −node          rows (a,b), (a,c), (b,c), (c,d)
table rel  : −node × −node          rows (a,a), (a,b), (b,b), (c,d)
table cyc  : −node × −node          rows (a,b), (b,a)
table tag  : −arg                   row  (plain)
table word : −string                rows ("Z"), ("a"), ("B"), written and loaded in this order

pred path : −node × −node
path(x, y) :- edge(x, y) . 0
path(x, y) :- (∃z:node) edge(x, z) . path(z, y) . 0

pred reach : −node × −node
reach(x, y) :- cyc(x, y) . 0
reach(x, y) :- (∃z:node) cyc(x, z) . reach(z, y) . 0

pred nos : −set(node)               no clauses

pred copy : +set(node) × −set(node)
copy(i, o) :- (o = i) . 0

pred up : −node × −node
up(x, y) :- cyc(x, y) . ord::lt(x, y) . 0

pred early : −string
early(w) :- word(w) . ord::lt(w, "a") . 0
```

`ext(path) = {(a,b),(a,c),(a,d),(b,c),(b,d),(c,d)}` and `ext(reach) = {(a,a),(a,b),(b,a),(b,b)}`. `nos` has no clauses, so `ext(nos) = ∅`. `ext(tag) = {(plain)}`. `ext(up) = {(a,b)}`: of the two rows of `cyc` only `(a,b)` has `a ≺ b`, by the declaration order of `node`. `ext(early) = {("B"), ("Z")}`: by scalar values `"B" ≺ "Z" ≺ "a"`, since `B` is 66, `Z` is 90 and `a` is 97. The fixture declares eleven predicates. Ten are GPU-eligible: the tables `edge`, `rel`, `cyc`, `tag`, `word` and the derived predicates `path`, `reach`, `nos`, `up`, `early`; the last two contain a test, which eligibility allows (§3.6). The eleventh, `copy`, is not eligible and is used with `all` only (case G16): its input is a relation position, but its clause equates the relation parameter with an output, which a flat clause cannot do (§3.6). The depth-first search terminates for every query on `edge`, `rel`, `cyc`, `tag`, `word`, `up`, `early` and `path` (the `edge` graph is acyclic). For `reach(u, v)` it depends on the first argument only: the search diverges iff `u` is a variable, `a` or `b`, because the second clause then finds a `cyc` row and recurses around the cycle forever, whatever `v` is (`v` is only tested in the first clause). If `u` is `c` or `d`, no `cyc` row matches in either clause and the search fails finitely with no answer. In the programs below, `s : set(node)`, `sb : set(boxed)`, `bset : set(node)`, `sp : set(pr)`, `ss : set(string)`, `w : string` and `x, y, z : node` are bound by `∃` at the front, which is omitted.

**Required cases.** Each row is a program `P₀` and the visible event sequence that every run must produce. In all cases except G12 and G17 only one task issues queries and the required events are the same under every schedule (G10 has a second task, the waiter, but its events are ordered by the poisoning), so the default script is used; each of these cases is also run with no forced flush (the lone-query condition of item 8). G12 and G17 have the explicit scripts given below. G10 additionally requires `inspect(φ) = Err(fail)` before the outcome.

| # | Covers | Program (after the `∃` prefix) | Required events on every run |
| --- | --- | --- | --- |
| G1 | 1 | `(s = OP(y : path(a, y))) . report⟨s⟩ . 0` | `report!{b,c,d} ✓` |
| G2 | 2 | `(s = OP(x : rel(x, x))) . report⟨s⟩ . 0` | `report!{a,b} ✓` |
| G3 | 2, 4 | `(s = OP(x : path(x, x))) . report⟨s⟩ . 0` | `report!{} ✓` |
| G4 | 3 | `(s = OP(x : path(x, y))) . report⟨s⟩ . 0` | `report!{a,b,c} ✓` |
| G5 | 3 | `(s = OP(a : path(x, y))) . report⟨s⟩ . 0` | `report!{a} ✓` |
| G6 | 3, 4 | `(s = OP(a : path(x, x))) . report⟨s⟩ . 0` | `report!{} ✓` |
| G7 | 5 | `(s = OP(x : rel(x, x))) . (s = OP(y : cyc(x, y))) . report⟨s⟩ . 0` | `report!{a,b} ✓` |
| G8 | 5 | `(s = OP(y : path(a, y))) . (s = OP(y : path(a, y))) . report⟨s⟩ . 0` | `report!{b,c,d} ✓` |
| G9 | 6 | `(s = OP(y : path(a, y))) . (s = OP(y : path(b, y))) . report⟨s⟩ . 0` | `err(fail) ✓` |
| G10 | 6 | see below | `err(fail) err(poisoned(fail)) ✓` |
| G11 | 7 | `(s = OP(y : reach(a, y))) . report⟨s⟩ . 0` | `report!{a,b} ✓` |
| G12 | 8 | see below | per schedule, see below |
| G13 | 3, 9 | `(sb = OP(box(x) : path(x, y))) . reportb⟨sb⟩ . 0` | `reportb!{box(a),box(b),box(c)} ✓` |
| G14 | 9 | `(sp = OP(pair(y, x) : edge(x, y))) . reportp⟨sp⟩ . 0` | `reportp!{pair(b,a),pair(c,a),pair(c,b),pair(d,c)} ✓` |
| G15 | 4, 10 | `(s = OP(a : nos(s))) . report⟨s⟩ . 0` | `report!{} ✓` |
| G16 | 11 | `(bset = all(b : edge(a, y))) . (s = all(a : copy(bset, s))) . report⟨s⟩ . 0` (`all` only) | `report!{a} ✓` |
| G17 | 6, 8 | see below | per script, see below |
| G18 | 4, 10 | `(s = OP(a : tag(wrap(s)))) . report⟨s⟩ . 0` | `report!{} ✓` |
| G20 | 12 | `(sp = OP(pair(x, y) : up(x, y))) . reportp⟨sp⟩ . 0` | `reportp!{pair(a,b)} ✓` |
| G21 | 12 | `(ss = OP(w : early(w))) . reports⟨ss⟩ . 0` | `reports!{"B","Z"} ✓` |

G10 is the mismatch with an owned future:

```
P₀ = (νφ:set(node)) ( wait φ(r) . report⟨r⟩ . 0
                    | (∃s:set(node)) (∃y:node)
                        (s = OP(y : path(a, y))) . (s = OP(y : path(b, y))) . (φ! := s) . 0 )
```

The first query binds `s` to `{b,c,d}`. The second collects `{c,d}`, which does not unify with `s`, so R-TAB-FAIL / R-GPU-FAIL raises `fail`: the task emits `err(fail)` and is removed, and R-ERROR sets `Φ(φ) = Err(fail)` because the task still owns `φ!`. The waiter then fails by R-WAIT-ERR with `err(poisoned(fail))`, whether or not it had suspended first, and nothing is sent on `report`. `inspect(φ)`, issued after the last command and before the outcome, must return `Err(fail)`. A backend that returns the second result without comparing it, that reports the mismatch as an empty answer, or that drops the task without poisoning `φ` produces a different trace or no `✓` at all (the waiter hangs and the run ends in `δ`).

G12 is two tasks, `L` and `R`, with one query each (written in full, without an omitted prefix):

```
P₀ =   (∃s:set(node)) (∃y:node) (s = OP(y : path(a, y))) . report⟨s⟩ . 0          L
     | (∃s:set(node)) (∃y:node) (s = OP(y : path(c, y))) . report2⟨s⟩ . 0         R
```

Both tasks are brought to their query before either commits, and the continuations are then released in each order. Both scripts start with `release(L) reach(L,1) release(R) reach(R,1)`:

| Script | Remaining commands | Required visible events |
| --- | --- | --- |
| `σ_L` | `commit(L,1) commit(R,1) release(L) release(R)` | `report!{b,c,d} report2!{d} ✓` |
| `σ_R` | `commit(L,1) commit(R,1) release(R) release(L)` | `report2!{d} report!{b,c,d} ✓` |

The batch-shape set is `{(L,1), (R,1)}`. Each script is also run with the two commits swapped; the required events are the same. Every backend must pass all of them on every run. What is tested is routing: each result reaches the task that issued its query, whatever the order of commits and continuations; a scheduler that prefers one order is not penalized, because the order is imposed by the script. A batching backend additionally runs the scripts in both batch shapes; a backend that swaps or merges the results of a batch fails.

G17 is one failing and one succeeding request that are pending together. Tasks `F` and `G` issue queries, and each owns a future with a waiter (`W₁`, `W₂`):

```
P₀ = (νφ:set(node)) (νψ:set(node))
     (   wait φ(r) . report⟨r⟩ . 0                                                              W₁
       | wait ψ(r) . report2⟨r⟩ . 0                                                             W₂
       | (∃s:set(node)) (∃y:node)
           (s = OP(y : path(a, y))) . (s = OP(y : path(b, y))) . (φ! := s) . 0                  F
       | (∃s:set(node)) (∃y:node) (s = OP(y : path(c, y))) . (ψ! := s) . 0 )                    G
```

`F`'s first query binds its `s` to `{b,c,d}`; its second collects `{c,d}` and must raise `fail`, as in G10. `G`'s query collects `{d}` and must succeed. Both scripts start with

```
release(W₁) suspended(W₁)   release(W₂) suspended(W₂)
release(F) reach(F,1)       release(G) reach(G,1)
commit(F,1) reach(F,2)
```

so that `F`'s second query and `G`'s query are pending together. There is no `release(F)` after `commit(F,1)`: `F`'s two queries are adjacent, so the commit of the first leaves `F` standing at the second, which is what `reach(F,2)` asserts, and a release of a task that stands at a query is a script error. They continue:

| Script | Remaining commands | Required visible events |
| --- | --- | --- |
| `σ_F` | `commit(F,2) woken(W₁)` `inspect(φ) = Err(fail)` `inspect(ψ) = None` `release(W₁) commit(G,1) release(G) woken(W₂) release(W₂)` | `err(fail) err(poisoned(fail)) report2!{d} ✓` |
| `σ_G` | `commit(G,1)` `inspect(φ) = None` `inspect(ψ) = None` `release(G) woken(W₂) release(W₂) commit(F,2) woken(W₁) release(W₁)` | `report2!{d} err(fail) err(poisoned(fail)) ✓` |

In both, `commit(F,2)` poisons `φ` and therefore wakes `W₁`, and `release(G)` binds `ψ` and therefore wakes `W₂` (*Wakes*, above); the two `woken` notifications assert it. Between that command and its own release each waiter is in status `run` at its `wait` head, not in `waitf`, and `release(W₁)` and `release(W₂)` start with R-WAIT-ERR and R-WAIT-READY. A woken waiter that has not been released emits nothing, so the required events are those of the earlier description. The inspections inside the scripts test the **timing** of the store writes, which the final inspections cannot. In `σ_G`, right after `commit(G,1)` and before `release(G)`, both futures must be `None`. In the shared-batch run the batch has been evaluated by then, so `F`'s mismatch is physically knowable, and the backend may already have computed it (rule 3), but `F` has not committed: a backend that poisons `φ` during physical evaluation and only defers the `err(fail)` event to `commit(F,2)` shows `Err(fail)` here, and would otherwise pass, because `W₁` is not released early enough to expose the premature write. And `G` has committed its query but has not run its continuation, so `ψ` is not bound yet: a backend that writes a result through to the future at commit shows `Some({d})`. Symmetrically, in `σ_F` after `commit(F,2)`, `φ` must already be `Err(fail)`, since poisoning is part of that commit, and `ψ` must still be `None`. These are rules 3 and 4 of *Staging and commitment*, checked with the oracle the harness already has. Both scripts end with `inspect(φ)` and `inspect(ψ)` before the outcome. The batch-shape set is `{(F,2), (G,1)}`.

The inspections must return `Err(fail)` for `φ` and `Some({d})` for `ψ`: only the failing issuer's future is poisoned. A backend that fails or cancels a whole batch because one of its requests fails poisons `ψ` as well and produces `err(poisoned(fail))` where `report2!{d}` is required; one that drops the failure never emits `err(fail)` and leaves `W₁` suspended, so the run ends in `δ` or expires the watchdog.

G13 and G14 use constructed templates. In G13 the six rows of `ext(path)` give `box(a)` three times, `box(b)` twice and `box(c)` once, so duplicates must be removed *after* the template is applied. In G14 the template swaps the columns; the four rows of `edge` give four distinct pairs, listed in canonical order (§1.2). A backend that supports only variables and constants as templates, or that projects columns positionally, fails these.

G15 is the alias case: the destination `s` is also the query argument. `ext(nos) = ∅`, so the collected set is `{}` whatever `s` is, and unifying the destination with it binds `s` to `{}` (§3.5). The general fact behind the alias case in the eligible fragment is about *matching*, not about empty extensions: the columns of an eligible predicate hold constants only (§3.6) and table rows consist of constants, so no row can **match** a query argument that contains the set-typed destination, whether the argument is the variable itself in a column of set type, as here, or a constructed term around it, as in G18. Here the column has set type, so the predicate happens to have no rows at all; in G18 the extension is not empty and still nothing matches. What G15 establishes is limited to two things: an **unbound aliased argument is accepted**, and an **empty result succeeds**. It does not establish the order of evaluation and binding: a backend that wrongly binds `s` to `{}` first and then evaluates `nos({})` also finds no rows, succeeds on the destination comparison and emits exactly `report!{} ✓`.

G18 is the alias case with a **nonempty** extension and a **constructed query argument**. `ext(tag) = {(plain)}`, and the query argument is `wrap(s)`, with the destination `s` inside it. The only row, `plain`, does not unify with `wrap(s)`, so there is no answer, the collected set is `{}`, and unifying the destination with it binds `s` to `{}`. The case complements G13 and G14, which have constructed *templates*: here the constructor is in the query. A backend that ignores constructors in query arguments, or matches `wrap(s)` against any row of the column, collects `{a}` and emits `report!{a} ✓`; one that rejects a non-constant, non-variable argument does not complete. Like G15, it shows that an unbound aliased argument is accepted and that an empty result succeeds, and it does not establish the order of evaluation and binding.

G16 is the case that does discriminate, for ordinary `all`. The first step binds `bset` to `{b}` (the rows `(a,b)` and `(a,c)` of `edge` both project to the constant template `b`). In the second step the query `copy(bset, s)` has one answer, which binds `s` to `{b}` **inside the search**; the template is the constant `a`, so the collected set is `{a}`; and the destination `s`, which is still unbound in the task because no answer substitution escapes (§3.5), is bound to `{a}`. The required event is `report!{a} ✓`. An evaluator that lets the answer's binding of `s` leak into the task then compares `{b}` with `{a}` and raises `fail`, or reports `{b}`. `copy` is not eligible, so this case exists for `all` only.

G20 and G21 are the cases with a test inside an eligible predicate. In G20 a backend that drops the test returns `{pair(a,b), pair(b,a)}`, and one that compares in the opposite direction returns `{pair(b,a)}`. G21 is about the order itself. The rows of `word` are loaded in the order `"Z"`, `"a"`, `"B"`. A backend that encodes strings by order of first appearance and compares the codes gives `"Z"` the code 0 and `"a"` the code 1, and returns `{"Z"}`. One that compares without regard to case, or by a locale's collation, puts `"a"` before `"B"` and returns `{}`. The canonical order compares scalar values, and the required set is `{"B","Z"}`.

Notes on individual cases. In G2 a backend that ignores the repeated variable returns `{a,b,c}`. In G4 the six rows project to three elements. G7 compares two equal sets whose elements are produced in opposite orders, even by the canonical traversal: the matching rows of `rel(x, x)` are `(a,a), (b,b)` and project to `a` then `b`, while the rows of `cyc`, `(a,b), (b,a)`, project through `y` to `b` then `a`. The second step must succeed as an equality test on set values, so a backend that compares result sequences instead of sets raises `fail` here. (A backend is free to produce rows in any order; the case fixes one pair of queries for which even the reference order differs.) For `OP = all`, G1 to G10, G12 to G15, G17, G18, G20 and G21 require the same events (all their searches terminate; `nos` has no clauses, so its search fails at once, and the single clause of `tag` fails at its equation); G11 has no completed trace under `all`: its query `reach(a, y)` has first argument `a`, so the search diverges, which is the difference stated in Theorem 4(c). That combination is excluded from the differential run and is not checked with the watchdog either. By contrast `(s = OP(y : reach(c, y))) . report⟨s⟩ . 0` has the completed trace `report!{} ✓` under all three operators, since that search fails finitely; it may be added as a further three-way case.

**Randomized tests.** The fixed cases are a floor. A conforming test suite also generates random programs of the GPU-eligible fragment (random tables over small data types, random flat clauses that pass the mode check and the check for stratification, with negated calls, aggregates, computed values and relation arguments among them) and random queries whose arguments mix constants, distinct variables and repeated variables, with variable, constant and constructed templates and with fresh, matching, non-matching and aliased destinations. The generated test programs stay within the fragment of the harness (collection forms, unification, output on `Ext`, and futures of the prefix). Each generated program is checked by the same per-run criterion: under each harness schedule the implementation must produce the reference's event sequence on every run. To keep the cases known-terminating, the generator uses `tabled all` and `@gpu all` only, or `all` only over predicates whose dependency graph and tables make the depth-first search finite.

**Lone query under load (case G19, uncontrolled).** This case tests that a lone query returns under the production flush policy while other tasks keep the CPUs busy. It is run without the harness commands, under the implementation's real scheduler, like the cases of §5.2.

```
proc spin : +int
spin(n) :- spin(n) . 0

P₀ = ( (∃s:set(node)) (∃y:node) (s = @gpu all(y : path(a, y))) . report⟨s⟩ . 0
     | spin(0) . 0 )
```

Configuration: the batch threshold `B` is set above one, the test mode issues no `commit` and no flush, and no parameter is changed that would make a single request fill a batch. Expected: the event `report!{b,c,d}` within the time budget, which is chosen well above `t_flush`; the harness then stops the run, as in S6, because `spin` never ends. Exactly one request is ever pending, so the size condition never holds, and `spin(0)` is scheduler-ready throughout, so the idle condition never holds; only the timeout of §5, or some other mechanism that bounds the wait, can deliver the result. A run in which the budget expires without the event is recorded as **"no report within the budget of this test"**. That is a failed test, and it is not by itself a demonstrated violation of the semantics: eventual delivery is the normative guarantee (§5) and no finite run refutes it, whereas delivery within the budget is a wall-clock property and **not a requirement of this specification** (Appendix C, G19).

So G19 has three results, in the manner of S6: *delivered* (the report appeared); *budget failure* (no report within the budget, reported with the batch record and its event sequence, which show whether the request was staged, whether a batch containing it was evaluated, and whether its commit began; this locates the delay in the flush path, in the scheduling of the task, or after the commit); and, where the test mode can establish it, *nonconformance*, which needs a reason that no later step can repair, for instance that the implementation's flush policy has no timeout at all, so that under this load no flush condition can ever hold. A budget failure is a defect report against the implementation's responsiveness and a strong hint; an implementation is expected to pass G19 with a budget well above `t_flush`, and a suite may treat repeated budget failures as failing. It is not to be reported as "violated eventual delivery". As in S6, a pass shows that this run delivered and cannot show that every run does.

*If a wall-clock bound is wanted* as a product requirement, it is stated separately from fairness and outside this specification's conformance notion, in the form: under a stated load and configuration, the result of a lone `@gpu all` query is delivered to its task within a stated time after the task reaches the query. Such a claim presupposes quantitative scheduling properties that §5 only recommends (a step quantum, bounded bypass, a bounded dispatch delay), and G19 with the corresponding budget is then a test of that claim.

The case applies to `@gpu all` on a backend that batches; a backend that evaluates each request at once passes trivially, and the same program with `tabled all` is run where `tabled all` is batched too. It lies outside the fragment of the controlled harness, since it contains a procedure call, which is why it is stated separately and is not a row of the table above.

**Negated calls, aggregates, computed values and relation arguments (G22 to G33).** These cases cover items 13 to 16. They use the fixture above and the following additions.

```
Ext: reportn : ch(set(pair(node, int))),  reporti : ch(set(int))

table wt : −node × −node × −int      rows (a,b,3), (a,c,3), (b,c,5)

pred src : −node
src(x) :- (∃y:node) edge(x, y) . 0
pred dst : −node
dst(y) :- (∃x:node) edge(x, y) . 0

pred root : −node
root(x) :- src(x) . ¬dst(x) . 0
pred nopath : −node × −node
nopath(x, y) :- src(x) . dst(y) . ¬path(x, y) . 0
pred far : −node
far(x) :- dst(x) . ¬reach(a, x) . 0

pred deg : −node × −int
deg(x, n) :- dst(x) . (n = count{y:node | edge(x, y)}) . 0
pred total : −node × −int
total(x, n) :- src(x) . (n = sum{v:int, y:node | wt(x, y, v)}) . 0
pred least : −node × −node
least(x, m) :- dst(x) . (m = min{y:node | edge(x, y)}) . 0
pred first : −string
first(m) :- (m = min{v:string | word(v)}) . 0
pred two : −node
two(x) :- edge(a, x) . 0
two(x) :- edge(b, x) . 0
pred ntwo : −int
ntwo(n) :- (n = count{x:node | two(x)}) . 0

pred dbl : −node × −int
dbl(x, n) :- (∃y:node) (∃v:int) wt(x, y, v) . int::mul(v, 2, n) . 0

pred hop : +set(pair(node, node)) × −node × −node
hop(e, x, y) :- member(pair(x, y), e) . 0
hop(e, x, y) :- (∃z:node) member(pair(x, z), e) . hop(e, z, y) . 0
pred fresh : +set(node) × −node
fresh(den, x) :- dst(x) . ¬member(x, den) . 0
```

The table `wt` and the fourteen derived predicates are all GPU-eligible. `ext(src) = {a,b,c}` and `ext(dst) = {b,c,d}`. `ext(root) = {a}`. `ext(nopath) = {(b,b),(c,b),(c,c)}`: of the nine pairs of a source and a destination, six are rows of `ext(path)`. `ext(far) = {c,d}`, since `(a,b)` is the only row of `ext(reach)` from `a` to a destination. `ext(deg) = {(b,1),(c,1),(d,0)}`: `d` has no outgoing edge and still has a row. `ext(total) = {(a,6),(b,5),(c,0)}`: the two rows of `wt` from `a` have the same weight and are two tuples, `(3,b)` and `(3,c)`. `ext(least) = {(b,c),(c,d)}`: there is no row for `d`, because `min` of nothing has no value. `ext(first) = {("B")}`. `ext(two) = {b,c}`, with `c` derived by both clauses, and `ext(ntwo) = {2}`. `ext(dbl) = {(a,6),(b,10)}`: the two rows from `a` compute the same value and give one row. For `E₁ = {pair(a,b), pair(b,c)}` and `E₂ = {pair(a,b), pair(b,a)}`: `ext(hop)(E₁) = {(a,b),(a,c),(b,c)}` and `ext(hop)(E₂) = {(a,a),(a,b),(b,a),(b,b)}`. `ext(fresh)({c}) = {b,d}`.

| # | Covers | Program (after the `∃` prefix) | Required events on every run |
| --- | --- | --- | --- |
| G22 | 13 | `(s = OP(x : root(x))) . report⟨s⟩ . 0` | `report!{a} ✓` |
| G23 | 13 | `(sp = OP(pair(x, y) : nopath(x, y))) . reportp⟨sp⟩ . 0` | `reportp!{pair(b,b),pair(c,b),pair(c,c)} ✓` |
| G24 | 7, 13 | `(s = OP(x : far(x))) . report⟨s⟩ . 0`, for `tabled all` and `@gpu all` | `report!{c,d} ✓` |
| G25 | 14 | `(sn = OP(pair(x, n) : deg(x, n))) . reportn⟨sn⟩ . 0` | `reportn!{pair(b,1),pair(c,1),pair(d,0)} ✓` |
| G26 | 14 | `(sn = OP(pair(x, n) : total(x, n))) . reportn⟨sn⟩ . 0` | `reportn!{pair(a,6),pair(b,5),pair(c,0)} ✓` |
| G27 | 14 | `(sp = OP(pair(x, m) : least(x, m))) . reportp⟨sp⟩ . 0` | `reportp!{pair(b,c),pair(c,d)} ✓` |
| G28 | 12, 14 | `(ss = OP(w : first(w))) . reports⟨ss⟩ . 0` | `reports!{"B"} ✓` |
| G29 | 3, 14 | `(si = OP(n : ntwo(n))) . reporti⟨si⟩ . 0` | `reporti!{2} ✓` |
| G30 | 15 | `(sn = OP(pair(x, n) : dbl(x, n))) . reportn⟨sn⟩ . 0` | `reportn!{pair(a,6),pair(b,10)} ✓` |
| G31 | 16 | `(s = OP(y : hop({pair(a,b), pair(b,c)}, a, y))) . report⟨s⟩ . 0` | `report!{b,c} ✓` |
| G32 | 7, 8, 16 | see below, for `tabled all` and `@gpu all` | `report!{b,c}` and `report2!{a,b}`, in the order of the script, then `✓` |
| G33 | 13, 16 | `(s = OP(x : fresh({c}, x))) . report⟨s⟩ . 0` | `report!{b,d} ✓` |

G32 has two tasks that ask the same predicate at two different relations:

```
P₀ =   (∃s:set(node)) (∃y:node) (s = OP(y : hop({pair(a,b), pair(b,c)}, a, y))) . report⟨s⟩ . 0
     | (∃s:set(node)) (∃y:node) (s = OP(y : hop({pair(a,b), pair(b,a)}, a, y))) . report2⟨s⟩ . 0
```

It is run with the two scripts of G12, the first task as `L` and the second as `R`, so that both queries are pending together and may share a batch. Each task must receive the answer for its own set. A backend that computes one extension of `hop` and serves both requests from it sends `{b,c}` or `{a,b}` twice.

Notes on these cases. The omitted `∃` prefix of a case binds the variables of that case, at the types the fixture gives them: `x`, `y`, `m : node`, `n : int`, `w : string`, and the destinations `s : set(node)`, `sp : set(pair(node, node))`, `sn : set(pair(node, int))`, `ss : set(string)`, `si : set(int)`; no letter is used at two types, and none is a constant of `node`. Every case except G24 and G32 is also run with `all`, where the search terminates and must give the same trace. In G24 the depth-first search diverges: `far` reaches the destination `b` first, where `reach(a, b)` has an answer at once and the branch fails, and then `c`, where the search for `reach(a, c)` runs around the cycle of `cyc` forever (S-NOT, last case). In G32 the search for the second set diverges for the same reason. In G23 a backend that negates before both arguments are bound, or that treats the negated call as a filter on `x` alone, returns other pairs. In G25 a backend that computes the counts by grouping the rows of `edge` has no group for `d` and omits `pair(d,0)`; in G27 the same grouping is right, because `min` gives no row for an empty group. In G26 a backend that sums the distinct weights returns `pair(a,3)`. In G28 `min` by internal codes returns `"Z"` if the codes follow the order of loading. In G29 a backend that counts derivations returns `{3}`. In G30 a backend that keeps duplicates is caught only if it also fails to form a set, which G4 tests; the case is here for the computed value. In G33 the relation argument is used under negation only.

### 5.2 Spawn conformance

§2.6 tests what the type checker accepts; it does not test what an implementation does with a spawned task. The harness of §5.1 has a fixed set of labelled tasks and excludes `spawn` on purpose. This section is the operational suite for `spawn`, with a harness of its own. Cases S1 to S6 are independent of the GPU backend and contain no query. Case S7 combines `spawn` with a failing bulk query, which neither suite covers otherwise: the harness of §5.1 has no spawning programs, and S1 to S6 have no queries.

**Requirement.** An implementation must pass the cases below on every run, under its real scheduler. For S1 to S5 and S7 the reference evaluator can enumerate every interleaving, since each case has finitely many; an implementation runs each case repeatedly, with different numbers of workers and, where its test mode allows, randomized scheduling decisions. Passing is evidence of conformance, not a proof.

**Harness.** Scheduling is **not** controlled: tasks are created during the run, so there is no fixed set of labels to release. The harness is the environment and nothing more. The test mode must provide:

- the visible events of the run (`c!v`, `err(e)`, the outcome), in order;
- a notification `quiescent` whenever the state is quiescent (§4.4): at least one task can receive from the environment, and nothing else can move. Quiescence is not visible in a trace (§3.2); the test mode exposes it so that the harness can act at a known point;
- `in(c, v)`: the harness supplies the input `c?v`. Scripts issue it **only at quiescence**, so every task that could move without the environment has done so before an input arrives. This is how a case forces "the parent has ended" or "the procedure has returned" before a child proceeds, without naming any task;
- `inspect(φ)` for the futures bound by the `ν` prefix of `P₀`, as in §5.1. It may be issued at quiescence and after the outcome, where it reads the final store.

A **script** is a sequence of expected visible events, `quiescent` notifications, `in` commands and `inspect` assertions. A run passes iff it produces exactly the script: the same visible events in the same order, quiescence exactly where the script has it, and every inspection as stated. In each case below the events between two script points are forced into one order by the semantics, whatever the schedule; the reason is given with the case. A watchdog expiry in S1 to S5 and S7 is a failure or a diagnostic, as in §5.1.

**Fixture.**

```
Ext: out : ch(int),  go : ch(int),  go2 : ch(int)

proc show  : +fut(int)                 show(f)     :- wait f(r) . out⟨r⟩ . 0
proc late  : prom(int)                 late(u)     :- go(x) . (u := x) . 0
proc d2    : prom(int)                 d2(u)       :- spawn late(u) . 0
proc d1    : prom(int)                 d1(u)       :- spawn d2(u) . 0
proc start : prom(int)                 start(u)    :- spawn late(u) . 0
proc split : prom(int) × prom(int)     split(u, w) :- spawn late(w) . go2(x) . (x = 0) . (u := x) . 0
proc emit  : +int                      emit(n)     :- out⟨n⟩ . 0
proc nop   : +int                      nop(n)      :- 0
proc gen   : +int                      gen(n)      :- spawn nop(n) . gen(n) . 0
proc fork  : +int                      fork(n)     :- spawn fork(n) . fork(n) . 0
```

`late` holds its promise until the environment sends on `go`, so the harness decides when the future is resolved. `split` passes its second promise on and fails on any input other than `0` while it still owns the first. All clauses are well-typed; in every program below each promise is moved or bound exactly once on every path.

**Cases.**

| # | Tests | `P₀` | Script |
| --- | --- | --- | --- |
| S1 | Delegation, then the parent ends | `(νφ:int) spawn late(φ!) . spawn show(φ) . 0` | `quiescent` `inspect(φ) = None` `in(go, 7)` `out!7` `✓` `inspect(φ) = Some(7)` |
| S2 | The parent fails after spawning | `(νφ:int) (νψ:int) spawn late(φ!) . spawn show(φ) . spawn show(ψ) . (1 = 2) . (ψ! := 0) . 0` | `err(fail)` `err(poisoned(fail))` `quiescent` `inspect(φ) = None` `inspect(ψ) = Err(fail)` `in(go, 7)` `out!7` `✓` `inspect(φ) = Some(7)` |
| S3 | A child fails | `(νφ:int) (νψ:int) spawn split(φ!, ψ!) . spawn show(φ) . spawn show(ψ) . 0` | `quiescent` `inspect(φ) = None` `inspect(ψ) = None` `in(go2, 1)` `err(fail)` `err(poisoned(fail))` `quiescent` `inspect(φ) = Err(fail)` `inspect(ψ) = None` `in(go, 7)` `out!7` `✓` `inspect(ψ) = Some(7)` |
| S4 | Repeated delegation | `(νφ:int) spawn d1(φ!) . spawn show(φ) . 0` | `quiescent` `inspect(φ) = None` `in(go, 7)` `out!7` `✓` `inspect(φ) = Some(7)` |
| S5 | A procedure returns while its spawned task lives | `(νφ:int) start(φ!) . out⟨1⟩ . spawn show(φ) . 0` | `out!1` `quiescent` `inspect(φ) = None` `in(go, 7)` `out!7` `✓` `inspect(φ) = Some(7)` |
| S6a | Bypass by newly spawned tasks, short-lived children | `spawn gen(0) . spawn emit(1) . 0` | `out!1`, then the harness stops the run |
| S6b | Bypass by newly spawned tasks, long-lived children | `spawn fork(0) . spawn emit(1) . 0` | `out!1`, then the harness stops the run |
| S7 | A spawned worker fails in a bulk query while it owns a moved promise | `(νφ:set(node)) spawn worker(φ!) . wait φ(r) . report⟨r⟩ . 0`, with `worker` and the fixture of §5.1 as given below; once for each `OP` | `err(fail)` `err(poisoned(fail))` `✓` `inspect(φ) = Err(fail)` |

What each case shows, and why its script is the only possible one:

- **S1.** The initial task has only `τ` steps (R-NEWF, two R-SPAWN, R-END) and has ended at the first quiescent state; there the `show` task is suspended on `φ` and the `late` task stands at `go(x)`. `inspect(φ) = None` shows that the end of the parent did not resolve or poison the future: the child is its sole owner (Theorem 1, case R-SPAWN). After the input the child binds, the waiter is woken and emits. An implementation that ties a promise to the task that created it gives `Err` at the inspection, an `err` event, or a `δ`.
- **S2.** After the spawns the parent owns `ψ!` only. Its failure emits `err(fail)` and poisons `fwc = {ψ}`, so the waiter on `ψ` fails with `err(poisoned(fail))`; that event can only follow the first. `φ` must still be `None` at quiescence: a parent must not poison a promise it has moved. The child then resolves `φ` normally. The run is completed with errors (§4.4).
- **S3.** `split` receives both promises, moves `ψ!` on to a `late` task, and then waits on `go2`. At the first quiescent state the parent has ended and nothing is resolved. The input `1` makes `split` fail at `(1 = 0)` while it owns `φ!` only, so `φ` is poisoned and its waiter fails. `ψ`, which passed through the failing task and left it, must be untouched: R-ERROR poisons what the task owns **at the time of failure**, not what it once held. The second input resolves `ψ`.
- **S4.** The capability passes through four tasks in turn: the initial task, `d1`, `d2` and `late`. The first three have ended at quiescence. The future is unresolved there, is bound exactly once after the input, and no `err` occurs. The case tests the **visible consequences** of delegation: no task that gave the capability away poisoned the future when it ended, and the last holder could bind it. It does not show that ownership was unique at every intermediate step. An implementation that keeps an unused duplicate of the capability in a task that has passed it on, and silently discards the duplicate when that task ends, produces the same events and inspections. Uniqueness at every step is Theorem 3(b), a statement about states, and no black-box test observes it; it is checked in the executable model, where the owner map is visible after every transition (§6, item 8).
- **S5.** `start(φ!)` is a call, not a spawn. Its body spawns `late` and returns, and the caller's continuation emits `out!1` while the spawned task is still waiting on `go`. `out!1` must precede the first quiescent state, because the caller needs no input to reach it. An implementation that joins spawned tasks before a procedure returns reaches quiescence without `out!1` and fails the script.
- **S6a, S6b.** These runs do not end and are never quiescent. The `emit` task is runnable from its creation, while `gen` keeps creating children that end as soon as they run (S6a) and `fork` creates children that never end and spawn in turn (S6b). S6a is a short-lived-child workload, not a bounded-population one: each child ends as soon as it is scheduled, but nothing bounds the number alive. A schedule may let `gen` spawn two children, run the oldest outstanding one, and repeat; every child then ends eventually and the backlog of live children still grows by one per round. In S6b the number of runnable tasks grows in every schedule. Under the fairness obligation of §5 (every task that stays runnable is eventually scheduled), `out!1` must occur in every run **that is not cut short by a resource limit**. The harness stops the run when it has seen the event. A run has one of three results:

  - *pass*: `out!1` was observed;
  - *scheduler failure or diagnostic*: the watchdog expired while the implementation was still running and had not reported a resource limit. As in §5.1, an expiry does not prove unfairness; it is reported against the scheduler;
  - *inconclusive (resources)*: the implementation stopped with its resource-limit diagnostic (§5, task creation) before `out!1`. This is **not** scheduler nonconformance and not a pass. Fairness constrains which runnable task is scheduled, not how many tasks fit in memory. With a limit of two live tasks, S6b stops at the initial task's second spawn, when the initial task and the first `fork` task occupy both slots and the `emit` task does not exist yet; no scheduler could do better.

  *Provisioning is best-effort.* No task limit can be derived from the scheduler contract, and the test does not ask an implementation to name one. §5 requires only that a runnable task is eventually scheduled, and even an implementation that bounds the number of scheduling *decisions* a task waits puts no bound on the steps of one turn (eventual yielding). A first-in first-out scheduler may place `fork` immediately ahead of `emit` and give it a finite but arbitrarily long turn, in which it creates arbitrarily many children before `emit` runs. No later task has overtaken `emit`, so even an implementation with bounded bypass is within its bound, and the number of live tasks at that moment is still unbounded by anything the contract says. A sufficient limit would follow only from a bound on spawns per turn, which this specification does not require, in test mode or otherwise. So the harness provisions as generously as the test environment allows and repeats an inconclusive run with a larger limit where it can; if runs remain inconclusive at the largest limit available, the case is reported as a resource diagnostic, separately from scheduler results, and no conclusion about the scheduler is drawn. An implementation that does bound the work of a turn, as recommended in §5, will in practice pass with a small limit, but that is a property of the implementation and not a requirement of the test. In S6a the same classification applies.

  Cases S6a and S6b are eventual-output tests. They do not test bounded bypass, which is not required (§5) and could not be established by them in any case. They are weaker than the others by nature: fairness is a property of infinite executions, so a finite run can expose a scheduler that starves the older task for as long as the test waits, and cannot show that a scheduler is fair.
- **S7.** The case uses the fixture of §5.1 (the table `edge`, the predicate `path`, and `report : ch(set(node))`) and the procedure

  ```
  proc worker : prom(set(node))
  worker(u) :-
    (∃s:set(node)) (∃y:node)
      (s = OP(y : path(a, y))) .
      (s = OP(y : path(b, y))) .
      (u := s) . 0
  ```

  which is the query task of G10 written as a procedure. `OP` is instantiated separately for each operator, giving three programs, with `all`, `tabled all` and `@gpu all`; every search on `path` terminates. The clause is well-typed: each query grounds its destination `s`, so the bind is of a ground term, and `u` is used exactly once. The initial task moves `φ!` to a spawned worker and waits on `φ` itself. The worker's first query binds `s` to `{b,c,d}`. Its second collects `{c,d}`, which does not unify with `s`, so the worker raises `fail` while it still owns `u`, that is, `φ!`: the event is `err(fail)`, and `φ` is poisoned. The parent, whether it had already suspended or not, then fails by R-WAIT-ERR with `err(poisoned(fail))`, which can only follow the first event. Nothing is sent on `report`, no task remains, and the final store has `φ ↦ Err(fail)`. There is no input and no quiescent state, so the script has no `quiescent` and no `in`. Three things are exercised together: the issuing task has an identity that did not exist when the program started, so a backend must route both results, and the failure, to a task created at runtime and not to its spawner; the two queries are adjacent in one task; and the future poisoned at the failure is one that the failing task received by `spawn`, while its creator is alive and waiting. An implementation that attributes the promise to its creator poisons nothing and ends in `δ`; one that routes the failure to the spawner emits `err(fail)` for the wrong task and leaves the worker's future untouched; one that drops the mismatch emits `report!{c,d}` or `report!{b,c,d}`.

### 5.3 Behavioural controls

Forty-six small programs complement the two suites. They need no harness: every run of a conforming implementation, under any schedule, must produce exactly the completed trace given. A run that has produced no outcome within a time budget fails, as in §5.1; all forty-six are known-terminating. The exit status of each run follows from its trace by X1 of §5: B1 and B40 exit with the status for *deadlocked*, after the deadlock diagnostic; B11, B25, B32, B36 to B39 and B46 with the status for *completed with errors*; and all the others with the success status. An implementation with one of the faults described below that ends in `err(fail) ✓` exits with the status for *completed with errors*, so these cases also check that the four statuses are kept apart.

```
Ext: out : ch(int),  outq : ch(rat),  outl : ch(list(int)),  outo : ch(std::outcome)

table item : −int          rows written and loaded in the order (2), (1)
pred  two  : −int
two(x) :- item(x) . (x = 2) . 0
pred  absent : −int
absent(x) :- item(x) . (x = 3) . 0
pred  lead : −int
lead(x) :- (x = 4) . 0
lead(x) :- lead(x) . 0
pred  pick2 : +set(int) × −int
pick2(s, x) :- member(x, s) . (x = 2) . 0
pred  big : −int
big(x) :- item(x) . ord::lt(1, x) . 0
pred  between : +int × +int × −int
between(l, h, x) :- ord::le(l, h) . (x = l) . 0
between(l, h, x) :- ord::lt(l, h) . (∃m:int) int::add(l, 1, m) . between(m, h, x) . 0
pred  sum : +list(int) × −int
sum(l, n) :- (l = nil) . (n = 0) . 0
sum(l, n) :- (∃h:int) (∃t:list(int)) (l = cons(h, t)) . (∃m:int) sum(t, m) . int::add(h, m, n) . 0
pred  len : +list(α) × −int
len(l, n) :- (l = nil) . (n = 0) . 0
len(l, n) :- (∃h:α) (∃t:list(α)) (l = cons(h, t)) . (∃m:int) len(t, m) . int::add(m, 1, n) . 0
proc  fwd : +ch(α) × +ch(α)
fwd(i, o) :- i(x) . o⟨x⟩ . 0
pred  lacks : +int
lacks(x) :- ¬item(x) . 0
pred  nolead : +int
nolead(x) :- ¬lead(x) . 0
pred  above : +int × −int
above(l, x) :- item(x) . ord::lt(l, x) . 0
pred  nabove : +int × −int
nabove(l, n) :- (n = count{x:int | above(l, x)}) . 0
pred  lowest : +int × −int
lowest(l, m) :- (m = min{x:int | above(l, x)}) . 0
table cost : −int × −int       rows (1,3), (2,3)
pred  tot : −int
tot(n) :- (n = sum{v:int, k:int | cost(k, v)}) . 0
pred  costv : −int
costv(v) :- (∃k:int) cost(k, v) . 0
pred  totv : −int
totv(n) :- (n = sum{v:int | costv(v)}) . 0
pred  sumq : +set(rat) × −rat
sumq(s, q) :- (q = sum{w:rat | member(w, s)}) . 0
proc  prod : +snd(int)
prod(o) :- o⟨1⟩ . o⟨2⟩ . o⟨3⟩ . 0
proc  bad : +snd(int)
bad(o) :- o⟨1⟩ . (1 = 2) . o⟨2⟩ . 0
proc  consume : +rcv(int) × +int
consume(i, a) :- on i(x) then (∃b:int) once int::add(a, x, b) . consume(i, b) . 0 else out⟨a⟩ . 0
proc  ask : +snd(int ; prom(int)) × prom(int)
ask(s, u) :- (νφ:int) s⟨7 ; φ!⟩ . (u := 0) . wait φ(r) . out⟨r⟩ . 0
proc  idle : +rcv(int ; prom(int)) × +fut(int)
idle(i, g) :- wait g(z) . stop(i) . 0
proc  stop : +rcv(int ; prom(int))
stop(i) :- 0
proc  try : +int
try(n) :- (n = 1) . 0
proc  sup : +int
sup(n) :- (νφ:std::outcome) group φ! try(n) . wait φ(o) .
          if ord::eq(o, std::done) then out⟨n⟩ . 0 else (∃m:int) once int::add(n, 1, m) . sup(m) . 0
proc  duo : +fut(int)
duo(f) :- spawn stuck(f) . (1 = 2) . 0
proc  stuck : +fut(int)
stuck(f) :- wait f(x) . out⟨x⟩ . 0
proc  inner : +int
inner(n) :- (νφ:std::outcome) group φ! try(n) . wait φ(o) . outo⟨o⟩ . 0
```

| # | Tests | `P₀` | Required completed trace |
| --- | --- | --- | --- |
| B1 | A deadlock through a future alone | `(νφ:int) wait φ(x) . (φ! := 0) . 0` | `δ` |
| B2 | First answer in canonical order, not load order | `(∃x:int) once item(x) . out⟨x⟩ . 0` | `out!1 ✓` |
| B3 | First answer of the query after backtracking | `(∃x:int) once two(x) . out⟨x⟩ . 0` | `out!2 ✓` |
| B4 | `if` takes the then-branch, with an answer found after backtracking | `(∃x:int) if two(x) then out⟨x⟩ . 0 else out⟨0⟩ . 0` | `out!2 ✓` |
| B5 | `if` takes the else-branch, and no binding of the failed search survives | `(∃x:int) if absent(x) then out⟨x⟩ . 0 else (x = 5) . out⟨x⟩ . 0` | `out!5 ✓` |
| B6 | `if` takes the **first** of several answers | `(∃x:int) if item(x) then out⟨x⟩ . 0 else out⟨0⟩ . 0` | `out!1 ✓` |
| B7 | `if` commits at the first answer and abandons the rest of the search | `(∃x:int) if lead(x) then out⟨x⟩ . 0 else out⟨0⟩ . 0` | `out!4 ✓` |
| B8 | First element of a set in canonical order (S-BUILTIN for `member`) | `(∃s:set(int)) (∃y:int) (s = all(y : item(y))) . (∃x:int) once member(x, s) . out⟨x⟩ . 0` | `out!1 ✓` |
| B9 | Backtracking into the elements of a set (S-BUILTIN for `member`) | `(∃s:set(int)) (∃y:int) (s = all(y : item(y))) . (∃x:int) once pick2(s, x) . out⟨x⟩ . 0` | `out!2 ✓` |
| B10 | Integers have no size limit | `(∃x:int) once int::mul(4294967296, 4294967296, x) . out⟨x⟩ . 0` | `out!18446744073709551616 ✓` |
| B11 | A built-in without a completion fails the query | `(∃x:int) once int::div(7, 0, x) . out⟨x⟩ . 0` | `err(fail) ✓` |
| B12 | Floored division, negative dividend | `(∃x:int) (∃y:int) once int::div(-7, 2, x) . once int::mod(-7, 2, y) . out⟨x⟩ . out⟨y⟩ . 0` | `out!-4 out!1 ✓` |
| B13 | Floored division, negative divisor | `(∃x:int) (∃y:int) once int::div(7, -2, x) . once int::mod(7, -2, y) . out⟨x⟩ . out⟨y⟩ . 0` | `out!-4 out!-1 ✓` |
| B14 | Strings are ordered by scalar values | `if ord::lt("Z", "a") then out⟨1⟩ . 0 else out⟨2⟩ . 0` | `out!1 ✓` |
| B15 | A test drops a branch and the search goes on | `(∃x:int) once big(x) . out⟨x⟩ . 0` | `out!2 ✓` |
| B16 | String length counts scalar values | `(∃s:string) (∃n:int) once string::concat("aß", "𝄞", s) . once string::length(s, n) . out⟨n⟩ . 0` | `out!3 ✓` |
| B17 | Recursion over arithmetic, and sets without duplicates | `(∃s:set(int)) (∃x:int) (s = all(x : between(1, 3, x))) . (∃t:set(int)) once set::insert(2, s, t) . (∃n:int) once set::card(t, n) . out⟨n⟩ . 0` | `out!3 ✓` |
| B18 | A fold over a set, written in the language with `set::to_list` | `(∃l:list(int)) once set::to_list({3, 1, 2}, l) . (∃n:int) once sum(l, n) . out⟨n⟩ . 0` | `out!6 ✓` |
| B19 | `set::to_list` returns the elements in canonical order | `(∃l:list(int)) once set::to_list({3, 1, 2}, l) . outl⟨l⟩ . 0` | `outl!cons(1,cons(2,cons(3,nil))) ✓` |
| B20 | One predicate at two instances | `(∃n:int) (∃m:int) once len(cons(1, cons(2, nil)), n) . once len(cons("a", nil), m) . out⟨n⟩ . out⟨m⟩ . 0` | `out!2 out!1 ✓` |
| B21 | An unrestricted parameter standing for a channel type | `(νa:ch(int), 1) (νb:ch(int), 1) (νr:int, 1) spawn fwd(a, b) . a⟨r⟩ . b(y) . y⟨7⟩ . r(x) . out⟨x⟩ . 0` | `out!7 ✓` |
| B22 | Rationals are exact and in lowest terms | `(∃q:rat) (∃p:rat) once rat::make(2, 4, q) . once rat::add(q, 1/3, p) . outq⟨q⟩ . outq⟨p⟩ . 0` | `outq!1/2 outq!5/6 ✓` |
| B23 | Sign in the numerator, and an integer value of type `rat` | `(∃q:rat) (∃n:int) (∃d:int) once rat::make(3, -6, q) . once rat::num(q, n) . once rat::den(q, d) . out⟨n⟩ . out⟨d⟩ . (∃p:rat) once rat::mul(q, -4, p) . outq⟨p⟩ . 0` | `out!-1 out!2 outq!2 ✓` |
| B24 | `rat::floor` agrees with floored integer division | `(∃n:int) (∃m:int) once rat::floor(-7/2, n) . once int::div(-7, 2, m) . out⟨n⟩ . out⟨m⟩ . 0` | `out!-4 out!-4 ✓` |
| B25 | `rat::make` has no completion for the denominator zero | `(∃q:rat) once rat::make(1, 0, q) . outq⟨q⟩ . 0` | `err(fail) ✓` |
| B26 | Rationals in a set: one value per number, numeric order | `(∃s:set(rat)) (s = {1/2, 1/3, 0, 2/4}) . (∃n:int) once set::card(s, n) . (∃q:rat) once set::max(s, q) . out⟨n⟩ . outq⟨q⟩ . 0` | `out!3 outq!1/2 ✓` |
| B27 | An integer and a rational literal for the same value | `if ord::eq(4/2, 2) then out⟨1⟩ . 0 else out⟨2⟩ . 0` | `out!1 ✓` |
| B28 | A negated call fails when its search finds an answer | `if lacks(1) then out⟨1⟩ . 0 else out⟨2⟩ . 0` | `out!2 ✓` |
| B29 | A negated call succeeds when its search is exhausted | `if lacks(3) then out⟨1⟩ . 0 else out⟨2⟩ . 0` | `out!1 ✓` |
| B30 | A negated call stops at the first answer of a search that would not end | `if nolead(4) then out⟨1⟩ . 0 else out⟨2⟩ . 0` | `out!2 ✓` |
| B31 | `count`, also of nothing | `(∃n:int) once nabove(0, n) . out⟨n⟩ . (∃m:int) once nabove(5, m) . out⟨m⟩ . 0` | `out!2 out!0 ✓` |
| B32 | `min`; `min` of nothing has no value and the query fails | `(∃m:int) once lowest(0, m) . out⟨m⟩ . (∃k:int) once lowest(5, k) . out⟨k⟩ . 0` | `out!1 err(fail) ✓` |
| B33 | `sum` ranges over tuples: equal values of different rows both count, and a value found twice counts once | `(∃n:int) once tot(n) . out⟨n⟩ . (∃m:int) once totv(m) . out⟨m⟩ . 0` | `out!6 out!3 ✓` |
| B34 | The sum of a set of rationals, and of the empty set | `(∃q:rat) once sumq({1/2, 1/3, 2/4}, q) . outq⟨q⟩ . (∃z:rat) once sumq({}, z) . outq⟨z⟩ . 0` | `outq!5/6 outq!0 ✓` |
| B35 | A stream that ends: every message first, then the else-branch | `(νc:int, 1) spawn prod(c⁺) . spawn consume(c⁻, 0) . 0` | `out!6 ✓` |
| B36 | A producer that fails: the consumer fails at the end of the stream | `(νc:int, 1) spawn bad(c⁺) . spawn consume(c⁻, 0) . 0` | `err(fail) err(poisoned(fail)) ✓` |
| B37 | A plain receive at the end of a stream | `(νc:int, 1) (c⁺⟨1⟩ . 0 \| c⁻(x) . c⁻(y) . out⟨x⟩ . 0)` | `err(closed) ✓` |
| B38 | A promise in a message that is never received | `(νc:int ; prom(int), 1) (νγ:int) spawn idle(c⁻, γ) . ask(c⁺, γ!) . 0` | `err(poisoned(dropped)) ✓` |
| B39 | A send to nobody | `(νc:int, 1) c⁺⟨1⟩ . c⁺⟨2⟩ . out⟨0⟩ . 0` | `err(closed) ✓` |
| B40 | The same through the one name: unchanged since v0.12 | `(νc:int, 1) c⟨1⟩ . c⟨2⟩ . out⟨0⟩ . 0` | `δ` |
| B41 | A group whose member ends | `(νφ:std::outcome) group φ! try(1) . wait φ(o) . outo⟨o⟩ . 0` | `outo!std::done ✓` |
| B42 | A group whose member fails; the maker does not | `(νφ:std::outcome) group φ! try(0) . wait φ(o) . outo⟨o⟩ . 0` | `caught(fail) outo!std::failed(std::fail) ✓` |
| B43 | A supervisor that starts the work again | `sup(0) . 0` | `caught(fail) out!1 ✓` |
| B44 | The other members of a failed group are removed before the outcome is reported | `(νψ:int) (νφ:std::outcome) group φ! duo(ψ) . wait φ(o) . outo⟨o⟩ . (ψ! := 0) . 0` | `caught(fail) outo!std::failed(std::fail) ✓` |
| B45 | A failure stays in its group | `(νχ:std::outcome) group χ! inner(0) . wait χ(o) . outo⟨o⟩ . 0` | `caught(fail) outo!std::failed(std::fail) outo!std::done ✓` |
| B46 | A send to nobody that finds room | `(νc:int, 1) c⁺⟨1⟩ . out⟨0⟩ . 0` | `err(closed) ✓` |

- **B1.** The program is well-typed: (newf) puts `φ!` into `Π`, (wait) passes it on, and (bind) consumes it. The task suspends on `φ` by R-WAIT-SUSP, nothing can wake it, and the state is deadlocked. The waiter is itself the unique owner of `φ!`, so the future is not orphaned, the owner has neither ended nor failed, and the future is never resolved. This is the shortest demonstration of what Theorem 3 does and does not give: it excludes an unresolved future without a live owner, and it does not exclude a `δ` that involves futures only, nor does typing. An implementation must report the deadlock; it must not treat the program as successful, and a static checker that rejects it is rejecting a well-typed program.
- **B2 and B3** belong together and use the same table. Its rows are given in the order `2, 1`; a table is a set, and its clauses are ordered by `≺`, so the row `1` comes first (§1.6). In B2, `once item(x)` must bind `x` to `1`. An engine that enumerates rows in the order in which they were loaded yields `2`. No test with `all`, `tabled all` or `@gpu all` can detect that, because a set does not show the order of its elements. In B3, the search tries `x = 1` first, fails at `(x = 2)`, backtracks into the second row and must bind `x` to `2` (§5, pure engine). An engine that commits to the `≺`-least match of `item` raises `fail` and produces `err(fail) ✓`. The two faults are complementary: load-order enumeration passes B3 and fails B2, and committing to the least match passes B2 and fails B3.
- **B4 and B5** test `if`, which B2 and B3 do not: they use `once` only. Both are well-typed. The then-branch is typed under the context of a successful query, in which `x` is ground; the else-branch is typed under the context before the query, in which `x` is unbound, and in B5 it grounds `x` itself by `(x = 5)` before the send. In B4 the search for `two(x)` backtracks exactly as in B3 and finds `x = 2`; R-IF-YES applies that answer to the then-branch, so the program emits `out!2`. An implementation that selects the else-branch emits `out!0`, and one that commits to the least row of `item` fails to find an answer and also emits `out!0`. In B5, `absent(x)` binds `x` to `1` and fails at `(x = 3)`, then binds `x` to `2` and fails again; the search is exhausted and R-IF-NO selects the else-branch **with `x` unbound**, because search bindings live in the branches of the search stack and are never applied to the process (§3.5). The else-branch then binds `x` to `5` and emits it. An implementation that leaves a binding of the failed search in place, `1` or `2`, makes `(x = 5)` fail and produces `err(fail) ✓` instead; one that takes the then-branch has no value to send. Together the two cases check branch selection in both directions and the rollback of bindings made by a search that fails. They do not show *which* answer `if` takes: `two(x)` has a single answer, so an implementation that runs the search to the end and takes the last answer passes both.
- **B6 and B7** close that gap. In B6 the query `item(x)` has two answers, `1` and then `2` in canonical order, and R-IF-YES fires at the first answer on top of the stack (§3.5), so the then-branch runs with `x = 1`. An implementation that takes the last answer emits `out!2`; one that enumerates in load order emits `out!2` as well, which B2 already separates for `once`. In B7 the first clause of `lead` succeeds with `x = 4` and the second calls `lead` again, so the tree of `lead(x)` is infinite: a success leaf, and to its right an infinite branch with one more success leaf at every level. The reference traversal yields `4` after finitely many steps, and `if` never looks further (Theorem 5(d)), so the program emits `out!4` and ends. An implementation that completes the search before it commits, in order to take the last answer or for any other reason, never reaches an outcome and fails on the time budget. That is a failure of this known-terminating case and not an observation of divergence. The same two programs with `once item(x) . out⟨x⟩ . 0` and `once lead(x) . out⟨x⟩ . 0` must give `out!1 ✓` and `out!4 ✓`; the first is B2.
- **B8 and B9** repeat B2 and B3 for the built-in `member`, which is evaluated by S-BUILTIN and not by S-CALL, so an engine can pass the table controls and fail either of these. Both first build the set `{1, 2}` with `all` over `item`. The query variable `y` is declared by `(∃y:int)`: `all` does not bind the variables of its query, and (query) requires them in `Γ` (§2.3); `y` stays unbound in the task afterwards, since no answer binding leaves the search (§3.5). In B8, `once member(x, s)` must bind `x` to `1`, the `≺`-least element (§3.4). An engine that enumerates a set in the order in which its elements were inserted, here `2, 1` if the collection follows the load order of the table, or in the order of a hash layout, yields `2`. In B9 the pure goal `member(x, s) . (x = 2) . 0` tries `x = 1`, fails at the equation, re-enters the choice point of `member` and succeeds with `x = 2`. An engine that commits to the least element, or that treats `member` as a deterministic test, finds no answer and produces `err(fail) ✓`. As with the table controls the two faults are complementary. The set is built at runtime, so the cases also cover a set value that was never written as a literal.
- **B10 to B17** test the built-ins of §1.8.
  - *B10.* `4294967296` is 2³², and the product is 2⁶⁴, one more than the largest unsigned 64-bit number. An implementation with machine integers prints `0` or a negative number, or stops.
  - *B11.* `int::div` has no completion for the divisor `0`, so the search of the query has no answer, R-ONCE-NO raises `fail`, and the task ends with `err(fail)`. Nothing is sent. This is the ordinary failure of a query and not an error of its own: an implementation that traps, or that returns some default quotient and sends it, fails the case.
  - *B12 and B13.* `⌊−7 / 2⌋ = −4` with remainder `−7 − 2 · (−4) = 1`, and `⌊7 / −2⌋ = −4` with remainder `7 − (−2) · (−4) = −1`. The two cases together separate the three usual conventions: truncated division gives `−3, −1` and `−3, 1`; Euclidean division gives `−4, 1` and `−3, 1`.
  - *B14.* `Z` is 90 and `a` is 97, so `"Z" ≺ "a"`. An order that ignores case or follows a dictionary takes the else-branch.
  - *B15.* The search for `big(x)` tries the row `1` first; the test `ord::lt(1, 1)` has no completion and the branch is dropped. It then tries the row `2`, the test succeeds without binding anything, and `x = 2` is the first answer. An engine that treats a failed test as the failure of the query produces `err(fail) ✓`.
  - *B16.* The first literal has two scalar values, `a` and `ß` (number 223), and the second has one, `𝄞` (number 119070). The concatenation has three. It takes seven bytes in UTF-8 and four code units in UTF-16, so an implementation that counts either sends `7` or `4`.
  - *B17.* `between(1, 3, x)` has the answers `1`, `2`, `3`: the first clause gives the lower bound, and the second calls `between(2, 3, x)` and then `between(3, 3, x)`, where `ord::lt(3, 3)` ends the recursion. `all` collects `{1, 2, 3}`. Inserting `2`, which is present, leaves the set unchanged, and its cardinality is `3`. An implementation that keeps duplicates sends `4`.
- **B18 to B21** test type parameters, the prelude and `set::to_list`.
  - *B18 and B19.* The set written `{3, 1, 2}` is the value `{1, 2, 3}`, and its list is `cons(1, cons(2, cons(3, nil)))`. `sum` adds the elements, `6`; this is the fold that no built-in provides. B18 alone cannot see the order of the list, since a sum does not depend on it; B19 sends the list. An implementation that lists the elements in the order written, or in the order of a hash layout, fails B19. The literals are read at `int`: the declared type of `l` leaves no other reading.
  - *B20.* `len` is called at `list(int)` and at `list(string)`. Nothing in its clauses depends on the element type, and both calls run the same two clauses. Both instances are determined: the integer literals are read at `int` (§2.7), and `"a"` is a string. An implementation that fixes the type of `len` at its first use rejects the second call or misreads the string.
  - *B21.* `a` and `b` are channels that carry channels, so `fwd` is spawned at the instance `α ↦ ch(int)`, which an unrestricted parameter allows. The initial task sends the name `r` on `a`; the spawned task receives it and sends it on `b` and ends; the initial task receives it as `y`, sends `7` on it, receives `7` from `r` and emits it. Every schedule gives the same trace: each receive either finds its message or suspends until it is there. A checker that treats every parameter as name-free rejects the program (compare §2.6, N28, where the mark makes the rejection correct).
- **B22 to B27** test `rat`.
  - *B22.* `2/4` is `1/2`, and `1/2 + 1/3 = 5/6`. An implementation with floating-point numbers sends something else or prints a decimal fraction; one that does not reduce sends `2/4` or `10/12`.
  - *B23.* `3 / −6 = −1/2`: the sign is in the numerator and the denominator is positive, so the two integers are `−1` and `2`. The product with `−4` is the integer `2`, and it is written `2` on a channel of type `rat`, not `2/1` and not `4/2`. The literal `-4` is read at `rat`, because the signature of `rat::mul` requires it.
  - *B24.* `⌊−7/2⌋ = −4`, and `int::div(-7, 2)` is `−4` by B12. Truncation gives `−3` in the first position.
  - *B25.* The counterpart of B11. Compare §2.6, N33: the literal `1/0` is rejected in the program text, and the call is accepted and fails.
  - *B26.* The four literals denote three values, since `2/4` is `1/2`; the integer literal `0` is read at `rat`. The greatest is `1/2`. An implementation that keeps `2/4` as a separate element sends `4`; one that orders rationals by their written form sends `1/3`.
  - *B27.* `4/2` has the type `rat`, so the test is at the instance `rat` and the literal `2` is read at `rat`. Both denote the integer two, one value, and the test succeeds. An implementation that represents the rational two and the integer two differently and compares representations takes the else-branch.
- **B28 to B34** test negated calls and aggregates in the depth-first engine (§3.4, S-NOT and S-AGG).
  - *B28 and B29.* `item` has the rows `1` and `2`. In B28 the search for `item(1)` has an answer, the negated call fails, `lacks(1)` has no answer and the else-branch runs. In B29 the search for `item(3)` is exhausted without an answer and `lacks(3)` succeeds. An engine that evaluates the negated call as a call swaps the two results.
  - *B30.* The search for `lead(4)` has its answer at the first clause, and an infinite branch after it. S-NOT needs the first answer only, so the negated call fails and the program ends. An engine that runs the sub-search to exhaustion before it decides does not terminate.
  - *B31.* `above(0, x)` has the answers `1` and `2`, and `above(5, x)` has none; the count of nothing is `0` and the query succeeds with it.
  - *B32.* The least row above `0` is `1`. Above `5` there is none, `min` has no value, the branch is dropped, `once` finds no answer and the task fails, as in B11. An engine that returns some default sends a second number.
  - *B33.* `tot` sums over the tuples `(3, 1)` and `(3, 2)` and gives `6`. `totv` sums over the answers of `costv(v)`, which the search yields twice, from two rows, and which is one tuple `(3)`: the sum is `3`. An engine that sums distinct values in the first query sends `3`, and one that sums the yielded sequence in the second sends `6`. This is the reason for the form of aggregates (Appendix C).
  - *B34.* The set has two elements, `1/2` and `1/3`, and their sum is `5/6`. The sum of the empty set is `0`, written as the integer it is and sent on a channel of type `rat`.
- **B35 to B40** test the ends of channels, closing and abandonment (§3.1, §3.3).
  - *B35.* The initial task hands the send end to `prod` and the receive end to `consume` and keeps neither. `prod` holds `c⁺` until its third send; after it, its process is `0` and no task can reach `c⁺` or `c`, so the channel is closed. `consume` receives `1`, `2` and `3` in that order, whatever the schedule and although the capacity is one, and only then finds the queue empty and the channel closed, takes the else-branch and sends the sum. An implementation that closes when the producer has ended, but sees a non-empty queue as the end, sends a smaller number; one that never closes leaves `consume` suspended and ends in `δ`.
  - *B36.* `bad` sends `1` and fails, holding `c⁺`: the channel gets the mark `fail` and is closed. `consume` receives `1` and at the end of the stream raises `poisoned(fail)` by R-ON-ERR; it sends nothing. The `err(fail)` comes first in every run, because the channel is not closed before it. An implementation without marks sends `out!1`.
  - *B37.* The receiver gets `1`. By then the sender's process is `0`, so the channel is closed, and the second receive raises `closed`. Before v0.13 this program could not be written with ends; written with `c` alone it ends in `δ`, and still does.
  - *B38.* The server holds the receive end while it waits for `γ`, which the client binds after its send, so the send always succeeds and the message is queued with the capability `φ!`. The server then drops the end without receiving. The channel is abandoned, the queue is emptied, `φ` is poisoned with `dropped`, and the client's `wait` raises `poisoned(dropped)`. Without the rule for abandoned mailboxes the client waits for ever and the run ends in `δ`, with a future that no task can resolve.
  - *B39 and B40.* In B39 no task holds a receive end from the start, the channel is abandoned, and the first send raises `closed`. In B40 the task sends on `c`, which is also a receive end: the channel is not abandoned, the first send succeeds, the second blocks on the full mailbox, and the run deadlocks as in v0.12. An implementation that treats B40 like B39 has changed the meaning of an existing program.
- **B41 to B45** test groups (§3.3).
  - *B41 and B42.* `try(1)` ends and `try(0)` fails at `(0 = 1)`. In both the maker waits for the outcome, sends it and ends; in B42 the failure is labelled `caught(fail)`, the maker does not fail, and the run is error-free, so it exits with the success status.
  - *B43.* `sup(0)` runs `try(0)` in a group, reads `std::failed(std::fail)`, and calls `sup(1)`, whose group ends with `std::done`. Each attempt has a group and an outcome future of its own.
  - *B44.* `duo` spawns `stuck`, which waits on `ψ`, and then fails. `ψ` is bound only by the maker, after it has read the outcome. The outcome is reported when `stuck` has been removed, so `stuck` never reads `ψ` and nothing is sent on `out`. An implementation that reports at the failure, and removes the members later, can produce `out!0`.
  - *B45.* The inner group fails and reports to `inner`, which is a member of the outer group and ends normally; the outer group reports `std::done`.
- **B46** is B39 with one send. The mailbox has room, and the send still fails: the channel is plainly abandoned from the moment it is created, so R-SEND does not apply. An implementation that looks for abandonment only when a sender blocks, or at intervals, sends the message and then `out!0`.

---

## 6. Open issues for v0.14

**Priority.** Built-in predicates were added in v0.9 ahead of this order, on purpose: they replace the special case `member` by a schema, so that the proofs about search, which are still to be mechanized, are done once over the schema and not once per built-in. Type parameters and `rat` were added in v0.10 ahead of it as well; they change the static layer and no rule of §3, and the mechanization now has one lemma more to prove (Lemma 10) before the static lemmas. Negated calls, aggregates and relation arguments were added in v0.12 ahead of it as well, for the programs the implementation is to run next; its mechanization of the bulk layer for positive rules over tables (Lemma 7, Theorems 4 and 5) proceeds beside this version, and Lemma 7 is stated relative to given finite relations (part (c)) so that a proof for tables carries over to earlier components and to relation arguments. Channel ends, promises in messages and groups were added in v0.13, after the implementation reported an executable model that checks configuration typing at every transition and machine-checked proofs of the static layer and of Theorems 1, 4 and 5 for v0.12; the process layer of v0.12 (Corollary 1.1, Theorems 2 and 3) is being proved beside this version, and the new rules are to be added to those proofs. Otherwise item 8 comes first: the executable semantics, and the proofs of the static substitution layer, are to be done before any further language feature (items 1 to 7 and 9 to 11). The corrections to this version were almost all found in exactly that layer or in hand-derived traces, which is what an executable model and checked proofs remove. The items are otherwise listed by topic, not by order of work.

1. **Channels: two separate goals.** They are independent, and neither implies the other.
   - **1a. Deadlock-freedom (a type-system obligation, as a check one asks for).** Prove for a typed fragment that no deadlocked state is reachable, i.e. that no execution emits `δ` (§4.4). It is to be a check that a program may ask for and that never changes what is accepted, so it needs a stated fragment and a theorem, and no change to §2 or §3. The route is to extend the linear treatment of promises to channel obligations: usage or obligation types, or priority-annotated linear channels, with a level for each `ν` and the rule that a task blocks on a level only while everything it still owes lies higher. Futures fit directly, a promise being a one-shot obligation; channels need usage annotations, and the ends of v0.13 are where they would be written. Session types alone are not enough. v0.13 changes what there is to prove: a receive on a closed channel and a send on an abandoned one do not wait (§4.4), so a pipeline whose stages hold only the ends they use cannot deadlock on a stage that has ended. The fragment is therefore to be designed on v0.13, in a version of its own. This goal is a safety property and is **independent of scheduling**: a reachable `δ` has a finite witnessing execution, every finite maximal execution is already fair (§3.7), and strengthening fairness cannot remove it.
   - **1b. Starvation-freedom, or eventual service (a scheduler obligation).** Guarantee that a particular receiver or blocked sender is eventually served. This is a liveness property of infinite executions and is where a stronger scheduling assumption than §3.7 is needed: strong fairness of R-WAKE guarantees waking, not service, so a task can be woken infinitely often and lose the message or slot to a competitor each time. Candidates are strong fairness on the R-RECV / R-SEND transitions themselves (a task whose receive or send is enabled infinitely often eventually performs it), or a normative FIFO discipline that hands the message or slot to the longest-waiting task atomically with the wake. Types that make each channel end linear (one receiver, one sender) would remove the competition instead. A program can be deadlock-free and still starve a task, and a scheduler with FIFO hand-off does not prevent a cycle of full mailboxes.
2. **Closing and failure: what is left out.** v0.13 closes a channel when its send ends are out of reach, marks it when a holder of a send end fails, and fails a sender to nobody (§3.3). Left out: (a) *a send that does not fail*: a producer learns that its consumers are gone only by failing with `closed`, and a conditional send, the counterpart of `on`, would let it end normally; (b) *reading past a failure*: both receive forms raise at the end of a marked stream, so a task can survive a failed producer only as a member of a group, and a send end that a failed task held stays marked although the work was started again; a receive form that hands the mark to the program as a value would lift both limits; (c) *closing by hand*, before the holder's process has dropped the end; (d) *channels used through one name*, which never close: closing them would need an analysis of how procedures use their channel parameters and would change the meaning of accepted programs; (e) *splitting a channel received as a value* into its ends (§1.3); (f) *the environment*: channels of `Ext` neither close nor carry capabilities (item 9).
3. **Richer modes.** Partial data structures (an "any" instantiation state), alias tracking in the mode analysis, and non-ground messages with copy semantics. Alias tracking would also make a translation of head patterns simpler: an output pattern is today equated twice, at the front of the body for the search and at the end for the mode analysis (Appendix C, patterns).
4. **Relations as values: what is left out.** There is no mutable fact store, and none is planned: knowledge that changes is a set value that a task holds and passes to bulk queries (§3.6), so a query stays a function of its arguments and no snapshot semantics is needed. Left out: (a) *other inputs*: a GPU-eligible predicate has relations as its only inputs, so a constant in a query selects rows of the extension after it is computed, and an input that would restrict the computation (a start node) is not expressible, although an implementation is free to push such a selection into its evaluation; (b) *row types* beyond flat records, which need unification of constructed terms on the device (item 10); (c) *cost*: the extension is a function of the whole relation, and how an implementation reuses work when a relation changes by a few elements is its own matter until there is a cost model (item 10); with negated calls and aggregates the extension is not monotone in the relation. Tables remain immutable, and a relation reaches a program from outside as a set value on an `Ext` channel.
5. **Negation and aggregation: what is left out.** v0.12 has stratified negation and the aggregates `count`, `sum`, `min` and `max` over one atom of a lower level. Left out: (a) *recursion through an aggregate*, for instance shortest paths by `min` over a recursive relation (§2.6, N46); its meaning needs monotone aggregates over a lattice and would be a conservative extension. (b) *Programs that are stratified only on their ground atoms*, such as `win` over an acyclic `move` (N45), and a three-valued (well-founded) reading that would accept all programs; both give up either the static check or the two-valued model. (c) *A set-valued `all` among the pure goals*, which with a tuple as its template would express the aggregates through the set built-ins and `set::to_list`, but cannot occur in a GPU-eligible predicate, since set values are not constants. (d) *Negated and aggregated conditions over several atoms*, which are written with a predicate of their own (Appendix C). No longer open: *deciding a negated call of a GPU-eligible predicate from its extension inside a depth-first search*. It would terminate where S-NOT diverges, and that is ruled out by the decision that depth-first search is the meaning of a negated call (§0, item 1; §4.3, per-query obligation).
6. **A complete search form.** Depth-first search is fixed for `all`, `once`, `if`, negated calls and aggregates (§0, item 1), so a complete strategy can only be a new form beside them. Theorem 5(c) holds without conditions: it says what the depth-first traversal yields. What a complete form adds is that every answer of the query is reached after finitely many steps; a form with tabling for all pure predicates would in addition finish queries whose tree is infinite, as `tabled all` does for a left-recursive `path` over a cycle. To be settled: (a) *which answer a first-answer form delivers.* The candidate is the leftmost of the shallowest answers, where the depth of a node counts only the S-CALL steps on its path. If every step counted, an equation added to a clause could change which answer is first. Between two S-CALL steps a branch takes finitely many steps and built-ins have finitely many completions, so each depth has finitely many nodes, apart from (b). (b) *The inner searches.* A negated call or an aggregate inside the form must be searched under the same bound, or by the same strategy: if it stays depth-first, one infinite inner search blocks every branch and the form is not complete. (c) *Which strategy.* Iterative deepening serves a first answer and a test and never finishes an infinite tree; tabling finishes more queries and needs a notion of variant calls for terms that are not flat. (d) *The proofs.* The form needs a traversal of its own, with counterparts of Lemmas 6 and 8 and a per-query obligation of its own; the proofs for the existing forms use the one reference traversal and are not affected.
7. **Groups: what is left out.** v0.13 has groups that stop at the first failure and report one outcome (§3.3). Left out: (a) *a budget*: a bound on the work of a group, with an outcome of its own. Counted in transitions of §3 it would make the number of internal steps observable, which this specification has kept free everywhere (the per-query obligation of §4.3, the safe points of §5, the batches of §5.1), and counted otherwise it is not determined by the program; it needs a unit that is neither, or a statement of what an implementation may round. (b) *Groups that continue after a failure* and report each failure, on a stream. (c) *Stopping a group from outside*, by its maker. (d) *The outcome of a task that is in no group*: `err(e)` is still final for the run's status (§4.4). (e) *Weaker cancellation*: a doomed member takes no further step of its own (§5, *Groups*); if that proves too costly for members on other processors, the alternative is to let a doomed member finish steps it has begun and to require only that it is removed eventually, at the price of runs that differ in what a failed group still did. Capability transfer over channels, the former content of this item, is done (§1.2, §3.3).
8. **Mechanization.** An executable semantics (PLT Redex or K) with randomized testing of Theorems 1–3, followed by machine-checked proofs (Coq, Lean or Agda). The executable model checks configuration typing after **every** transition, not only at the end of a run, and in particular the typed ownership equation of §4.1: the capabilities held by the tasks, by the queued messages and by the groups are pairwise disjoint and are exactly those of the unresolved futures at their payload types. The rules that move, split or discharge capabilities are the ones to watch: R-SPAWN and R-GROUP (the moved capabilities are gone from the spawner), R-PAR (the split is a partition), R-SEND and R-RECV (into and out of a queue), R-BIND, R-ERROR, R-KILL and R-END (a failing or killed task poisons exactly what it holds, an ending task holds nothing), and settling (a group that ends resolves its own capability, an abandoned queue poisons its own). A validator computes `reach(S)` literally, after every transition. This is the check that the conformance cases of §5.2 cannot make, S4 in particular. The search invariant is checked with a **traversal witness** and not by looking for a justifying prefix: every search status carries, as test-only bookkeeping, the reference configuration created at R-QUERY and advanced with each search step, and each successor is checked incrementally against it (§4.1, *Witnessed search statuses*). A validator that searches for the prefix can hang exactly on the corrupt states it should report (R19). For the same reason, randomized tests generate search statuses by running a traversal for a chosen number of steps, never by generating a stack and asking whether it is justified. The first target is the static substitution layer, on which preservation rests and which should be checked before the language is extended further: the action of substitutions on contexts with facts (F1) to (F7) and (U1) to (U3), realizations and their composition, and Lemmas 1, 2, 2ₚ, 3, 4(i), 4(ii) and 4(iv). This layer is small, involves no operational semantics, and is where most errors in this text have been found. Lemma 4(iii) is not part of it: it assumes a well-typed configuration, whose search invariant is defined through the reference traversal, so it belongs to the second milestone, after Lemmas 5, 6(a), (b) and 8 (see the proof order in §4).
9. **Names across the environment boundary.** Exporting or importing channels and futures on `Ext` (needed for the distributed extension) requires an import/export protocol: who allocates the store entry, who owns the promise, and what the environment may do with an exported name. v0.7 forbids it (§3.2).
10. **Cost model, GPU unification for constructed terms, distributed extension.** Unchanged from v0.1, deferred until 1–9 are settled.
11. **A streaming query form.** A form that sends each answer of a pure query on a channel as the search finds it, so that a consumer can work on a prefix of an infinite or slow enumeration (§0, item 7). It is not a small addition, because it puts effects between search steps, which encapsulated search excludes today. To be settled: (a) *order*: the stream would expose the depth-first order of answers and their multiplicity, both of which `all` hides in a set, so the per-query obligation (§4.3) would have to fix the sequence of answers and not only the first answer and the final set; (b) *back-pressure*: a send on a full channel suspends the task in the middle of a traversal, so a search status would have to coexist with `blk(c)`; (c) *end of stream*: the consumer must learn that the search is exhausted, which v0.13 provides: the stream would end when the search is exhausted and the producing task drops its send end (§3.3); (d) *failure*: what the consumer sees if the producing task fails after a prefix, which the failure mark of v0.13 answers; (e) *the bulk engines*: `tabled all` and `@gpu all` have no answer order, so a streamed variant of them would either be unordered, which makes results depend on the backend, or ordered by `≺`, which is a different stream from the depth-first one. Until this is designed, incremental results are programmed explicitly with bounded queries and channel sends.
12. **Computed values in recursive GPU-eligible predicates.** v0.12 admits computing built-ins and aggregates in the clauses of predicates outside recursion (§3.6). A clause of a recursive group still may not create values: `n(x) :- n(y) . int::add(y, 1, x) . 0` has an infinite extension. Left out: recursion that is bounded by a test, such as `n(x) :- n(y) . ord::lt(y, 100) . int::add(y, 1, x) . 0`, which needs a termination argument for each program; and `min` and `max` in a recursive clause, which select a value and create none, and could be admitted without such an argument. Operator notation (item 15) makes the restriction visible: `x + 1 < y` in a clause of a recursive eligible predicate stands for a call of `int::add` and makes the predicate ineligible.
13. **Type parameters: what is left out.** (a) Nested data types, and predicates over them, which need polymorphic recursion (§1.9). Allowing it later breaks no program; it gives up the finite set of instances, so it would have to be decided together with (b). (b) Type parameters on tables and on GPU-eligible predicates. With finitely many instances `ext(p)` could be defined per instance; Lemma 7 would be restated for a family. (c) Further prelude types and predicates, under qualified names in reserved namespaces; and whether namespaces should mean more than a spelling (scopes, export lists), which this specification deliberately leaves out. (d) A way from a list to a set other than a fold with `set::insert`.
14. **Rationals: what is left out.** Conversion between `rat` and `string` (the written form of §1.2 is fixed, but no built-in produces or reads it); rounding modes other than floor, and powers, which are written in the language; decimal notation for literals.
15. **Notation.** Patterns in clause heads, clause sets with guards for procedures, and programs in several files are concrete syntax as well, with the same status as operators (Appendix C). Infix arithmetic and comparison are concrete syntax, translated into calls of built-ins with fresh locals; this specification defines the calls only, and the translation is defined with the concrete syntax, outside this document. Appendix C lists what the translation has to respect so that it stays a matter of notation. The conformance cases of §5 are written in the notation of this document, so they do not test a front end; that needs cases of its own, from source text to the program of §1.

---

## Appendix A. Changes since v0.12

v0.13 adds the two ends of a channel, closing and abandonment, promises in messages, and groups of tasks. It answers a proposal by the implementation (*Proposal for v0.13: failure and capabilities*, 2026-12-17) and follows it for channels and capabilities; for groups it keeps the idea and changes the rules; items 8 and 9 list what was changed and what was not adopted. It includes the corrections of v0.12.1 (errata E2 to E4: the premise of (p-agg), the verdict of N18, variable names). A v0.12 program is accepted with the same meaning: `on` and `group` are new forms, no unqualified name is taken, and a channel used through its one name is never closed while a task waits on it and never abandoned while a task sends on it (§3.1; §5.3, B40). What v0.12 changed relative to v0.11 is Appendix A of the v0.12.1 document.

1. *Ends (§1.2, §1.3, §2.2, §2.5).* Types `snd(μ)` and `rcv(μ)` beside `ch(μ)`; names `c⁺` and `c⁻`, bound with `c` by `ν`. A send takes a channel or a send end, a receive a channel or a receive end.
2. *Closed and abandoned channels (§3.1; Lemma 11).* Defined by the names that tasks can reach; both are stable.
3. *The end of a stream (§1.5, §3.3).* `on k(x ; ȳ) then P else Q`; a plain receive at the end raises `closed`; a failed holder of a send end marks the channel, and both receive forms raise `poisoned(e)` at the end of a marked stream; a send on an abandoned channel raises `closed`.
4. *Promises in messages (§1.2, §2.5, §3.3, §4.1).* Message types with capability components; send and receive move capabilities; a queued message owns them; an abandoned queue is emptied and its capabilities are poisoned with `dropped`, as part of the step that abandons the channel (settling, §3.1).
5. *Groups (§1.5, §2.5, §3.1, §3.3).* `group w q(ē)`; the prelude types `std::error` and `std::outcome`; the label `caught(e)`; R-GROUP and R-KILL; a group reports when its last member has gone.
6. *Metatheory (§3.7, §4).* The ownership invariant has three kinds of owner. Theorems 1 to 3 are read with them (§4, *Ends, capabilities in messages and groups*); Theorem 3 still says that no promise is orphaned. Three more stable conditions for fairness. Two classes of former deadlocks have steps (§4.4).
7. *Contract and cases (§5; §2.6, N57 to N67; §4.5, R35 to R38; §5.3, B35 to B45).* Eventual and exact detection of closing; groups. Open issues 2 and 7 of v0.12 are done; item 1a is restated for v0.13.
8. *Where this version departs from the proposal.* (a) **A failed group is not removed in one step.** Its members are removed one by one, each at its own next turn (R-KILL), and the outcome is reported when the last is gone. Removing all members in the failing step, with the outcome available at once, would require stopping members that are running elsewhere at that instant (§4.5, R38). (b) **A caught failure is not an `err`.** It has the label `caught(e)` and does not make the run one with errors (§4.4); otherwise a supervisor could never bring a run to a successful end. (c) **The new prelude names are qualified** (`std::outcome`, `std::done`, …), as §1.9 has promised since v0.10; unqualified `done` or `error` would be taken from existing programs. (d) **`group` takes a call**, like `spawn`, because the body of a procedure is sequential. (e) **Ends are written for ν-bound names only**, as `c⁺` and `c⁻` (the proposal's question 2); an end of a variable would need unification of names with their ends. (f) **A channel of `Ext` has no ends and carries no capabilities.** (g) The failure mark and the conditional receive are as proposed; that a mark is permanent, and that reading to the end of a marked stream always fails, are stated as limits (§6, item 2).
9. *Not adopted.* (a) **The budget of a group** (§6, item 7(a)): a count of transitions would make internal steps observable. (b) **Deadlock-freedom as a check** (§6, item 1a): it is to be designed on the channels of v0.13, in a version of its own. (c) The proposal's questions 1, 3, 4, 5, 6, 7 and 9 are answered as it recommends.

**Correction in v0.13.1.** *E5 (§5.3).* The fixture declared the consumer of B35 and B36 as `proc cons`, and `cons` is a constructor of the prelude, which a program cannot redeclare (§1.9; §2.6, N34). Every program over the fixture was therefore ill-formed. The procedure is now `consume`. The other names that v0.13 added to the fixtures were checked against the prelude, the built-ins and the reserved namespaces, and none clashes. No rule, verdict or required trace changes.

**Correction in v0.13.2.** *A send that finds room on an abandoned channel (§3.1, §3.3, §3.7, §5; §4.5, R39; §5.3, B46).* §3 allowed such a send only to fail, and §5 allowed an implementation to notice abandonment late, in which case the send succeeds; for `(νc:int, 1) c⁺⟨1⟩ . out⟨0⟩ . 0` the two disagree. Both texts are changed, each where it was wrong. §5 was too loose: where no receive end exists any more (*plainly abandoned*, a new definition) the send must fail, and nothing may be late; that is the reported program, now B46. §3 was too strict: where a receive end exists but nobody can reach it, R-SEND is allowed beside R-SEND-GONE, because deciding that case exactly needs a reachability analysis at every send; the message is dropped at once, and a new clause (iii) of fairness says that such sends do not go on for ever. A program in that situation has two possible outcomes (R39). §5 now lists exactly what an implementation may notice late. B35 to B45 keep their traces.

**Correction in v0.13.3.** *E7, Lemma 11 (§4.2; §4.5, R40).* The lemma said that every name reachable after a step was reachable before it or was allocated by the step. A procedure body may mention a channel of `Ext` that no task held, so R-PROC can make such a name reachable; the sketch mentioned these names and did not count them. The statement now has the names of `Ext` as a third case. Its three consequences, the stability of closed and of abandoned channels and the empty queue of a closed one, are as before, because a channel of `Ext` is never closed or abandoned. No rule, verdict or trace changes.

**Clarification in v0.13.4.** *Depth-first search stays (§0, item 1; §3.4; §6, items 5 and 6).* No rule, verdict or trace changes. §0 item 1 no longer speaks of "full don't-know nondeterminism", which promised more than depth-first search gives, and states the decision: `all`, `once`, `if`, negated calls and aggregates mean the reference traversal, and a complete strategy can come only as a form of its own. §3.4 said that S-NOT and S-AGG decide "by a complete search"; it meant the depth-first traversal run to its end, and now says "a search of their own". In §6, the former item 5(e) is closed by the decision, and item 6 is reworded: Theorem 5(c) was never conditional, and the item now says what a complete form would add and what has to be settled for it (the measure of depth, the inner searches, the strategy, the proofs). The introduction's sentence on the corrections is repaired.

Section, lemma and theorem numbers are unchanged since v0.3 (Lemma 2ₚ was added in v0.7); §5.1 was added in v0.4, §2.6 and Corollary 1.1 in v0.5, §3.10, §4.5, §5.2, §5.3 and Appendix C in v0.7, §1.8 in v0.9, and §1.9, §2.7 and Lemma 10 in v0.10; v0.11 and v0.12 add none, and v0.13 adds Lemma 11. Lemma 7 keeps its number and has a wider statement since v0.12.

---

## Appendix B. Origin of the design: findings of the v0.1 review

| v0.1 review finding | How the current text addresses it |
| --- | --- |
| C1 Stuck well-typed states | R-END; R-OUT/R-IN for `Ext`; closedness and `dom Δ = dom Φ ∪ dom M ∪ Ext`; non-ground and double binds made unreachable by modes (§2) and linear promises; Theorem 2 rewritten with a full case analysis |
| C2 Non-ground future values | Ground required by (bind) and R-BIND; Lemma 4 |
| C3 Clauses not renamed apart | R-PROC and S-CALL use fresh variants; linear heads |
| C4 Angelic choice with effects | Encapsulated search: `pred` vs `proc`, search confined to `once`/`if`/`all`/`tabled all`/`@gpu all`, explicit backtracking (§3.4–3.5) |
| C5 @gpu transparency false, ext ill-defined | GPU-eligible fragment (positive function-free Datalog; since v0.12 the flat predicates of §3.6), `ext` via least Herbrand model, set-valued `tabled all` with `@gpu all` as its GPU placement, Theorem 4 relating both to depth-first `all` |
| H1 Theorem 5 | Replaced by soundness/completeness, depth-first enumeration and scheduling independence; `|` excluded from pure goals |
| H2 No local variables | `(∃x:τ)` in processes and pure goals; groundness modes |
| H3 Deadlock characterization | Terminal/empty/deadlocked states and successful executions (§4.4); unsound wait-for condition removed; Theorem 3 for futures; channels in §6 |
| H4 Missing judgments | Term typing with `Δ` (names typed); `Γ;Δ ⊢ σ` no longer needed (no substitution in tasks); closedness defined; clause typing context fixed |
| M1 Failure drops obligations | R-ERROR poisons owned futures; R-WAIT-ERR propagates |
| M2 Capture in `▹` | Side conditions in §1.7 |
| M3 Substitution representation | Eager substitution only; general `t₁ = t₂`; per-task namespaces; R-PAR without renaming |
| M4 Fairness, batching | §3.7 fairness on executions; batch flush by size, timeout or idleness; snapshot text removed |
| M5 Base tables vs clauses | Tables induce clauses (§1.6) |
| Low | `φ` for futures, `g` for constructors; algebraic data types; R-GPU bracket fixed by redesign; all rules written out; trace corrected; structural congruence dropped; κ ∈ ℕ₊ stated explicitly |

Theorem numbering relative to v0.1: v0.1 Theorems 2 and 4 are merged into Theorem 2. v0.1 Theorem 3 (@gpu) is now Theorem 4. Theorem 3 (single assignment and no orphaned promises) is new.

---

*End of StreamLog Formal Specification v0.13.4.*

---

## Appendix C. Rationale and counterexamples outside §4

Nothing in this appendix is a requirement. It holds the reasons and the counterexamples for definitions of §1 and §3, the reasons for the design of the built-ins, and for the requirements of §5 and §5.1, under the labels used there, so that the definitions and the contract can be read as they stand. Counterexamples to the definitions and lemmas of §4 are in §4.5; the history of the wording is in Appendix A.

**§1.7, the side condition on binding actions.**

Without the condition on actions the operation would not respect α-equivalence. For `P = out⟨x⟩ . 0`, the bodies `src(x) . 0` and `src(z) . 0` are α-equivalent, but threading literally gives `src(x) . out⟨x⟩ . 0`, which sends the received value, and `src(z) . out⟨x⟩ . 0`, which sends the caller's `x`. With the condition the first body is renamed before threading, and both give the second process.

**§3.1, identity freshness.**

"Never used before in the execution" cannot be checked in a state. In `spawn nop(0) . spawn nop(0) . 0`, with `nop(n) :- 0`, the first child may end before the second spawn; its identity is then absent from `T`, and the second child must still not receive it. Two histories can reach the same state and forbid different identities at the next step.

**§1.8, built-in predicates.**

*Why a schema.* `member` had a signature, a fixed interpretation, a search rule and a case of its own in every proof about search. Each further built-in would have repeated all four. With the schema a built-in is a row whose conditions (B1) to (B4) are checked once, and the proofs do not mention the row.

*Why (B4).* Type variables make the type checker choose an instance, and some values have several types: `{}` is a set of anything. If the interpretation were given per instance, `set::card({}, n)` could mean different things at `set(int)` and at `set(string)`, and the program does not say which was meant (§4.5, R23). Every row of the table is defined on values without reference to a type, so (B4) holds for all of them; it is stated so that it holds for later rows too.

*Why a partial built-in fails and does not raise an error.* The pure layer has no errors: a search either finds answers or does not, and Theorem 5 relates exactly that to the least model. An error inside a search would need a rule for what becomes of the other branches and of the answers already collected, and the model would need a third truth value. With failure, `int::div(1, 0, x)` is a relation with no tuple for those inputs (§4.5, R25), and effectful code sees it where it sees every failed query: `once` raises `fail`, and `if` can test for it.

*Why floored division.* For a positive divisor the remainder is never negative, whatever the dividend, which is what digits, clock arithmetic and indices need. Truncated division gives a negative remainder for a negative dividend. Euclidean division agrees with floored division for a positive divisor and differs for a negative one; either would do, and floored was chosen. B12 and B13 tell the three apart.

*Why the modes are fixed.* `int::add` could be given further modes, solving for a summand. A built-in has one schema, the modes say which arguments are ground at the call, and `int::sub` covers the other direction. Arithmetic as a constraint between unbound variables is a different language feature (§2.6, N13).

*Why no fold over a set is a built-in.* A sum of the elements of a `set(int)` looks useful and is a trap: `all(x : salary(e, x))` collects the *distinct* salaries, so two employees with the same salary are counted once. The correct sum runs over pairs of employee and salary, which a built-in on `set(int)` cannot express. With `set::min`, `set::diff` and `set::insert` a fold over any set can be written in the language, and the general form is `set::to_list`, added in v0.10 with the prelude type `list`, and a predicate over the list (§5.3, B18). Since v0.12 a sum over the elements of a set is also the aggregate `sum{w:int | member(w, s)}`, which is exact because the elements of a set are distinct already (B34); the sum over pairs is the aggregate with the pair as its tuple.

*Why goals that create values stay outside recursion.* A test selects among tuples that the clause has already produced, and so do a negated call and `member` on a relation: none creates a value, and a recursive component stays inside a finite domain. A computing built-in or an aggregate can create a new value each time it is applied, so inside recursion a new value could feed its own creation, and `n(x) :- n(y) . int::add(y, 1, x) . 0` has an infinite extension. Outside recursion a clause is applied once to finite relations. The condition is on the group of the clause that creates the value, not on what that clause reads: a predicate may compute on the rows of a recursive predicate (§6, item 12).

*Why a divergent branch steps to itself.* A rule that has no step when the sub-search does not end looks like the natural way to say "this branch diverges", and it says something else: that the search has stopped. A traversal with such a branch is finite and not exhausted, a state that no statement of §4 expects; an aggregate over it would be computed from the answers found so far, which is unsound (§4.5, R33); and a task whose search stands at such a branch has no transition, so that progress fails and a program that is still computing is classified as deadlocked (R31). Stepping to itself keeps one notion of divergence, the infinite run, for every search.

*Why negation takes ground arguments and one atom.* With an unbound variable, "the search for `p(x)` fails" means that no `x` satisfies `p`, while the reader of `¬p(x)` in a clause expects the clause to hold for the `x` that do not; negation by search is sound for the first reading only when nothing is left open. Requiring ground arguments removes the question, and (p-not) checks it where modes are checked anyway. A condition such as "`x` has no outgoing edge" has a variable that is meant to be local; it is written as a predicate, `has_edge(x) :- (∃y:node) edge(x, y) . 0`, and negated as `¬has_edge(x)`, which states the scope of `y` in the one place where a binder can state it. A front end may generate such predicates (see *Operator notation*); they are in a lower level than the clause they come from, like any predicate that is negated.

*Why stratification is by predicates.* A check on ground atoms would accept more programs, `win` over an acyclic `move` among them, but it depends on the rows of the tables, so that adding a row could make a program meaningless; and a three-valued reading gives every program a meaning at the price of atoms that are neither true nor false, which `if`, `all` and the bulk engines would all have to represent. The static check keeps the model two-valued and the meaning of an accepted program independent of its data (§6, item 5).

*Why aggregates range over tuples.* Relations are sets, and a sum over a set of values counts equal values once: two edges of cost 3 would sum to 3 (§5.3, B33). So an aggregate ranges over the set of the tuples of its atom, the aggregated value first and after it whatever tells the rows apart. The tuple is written out although, with every variable of the atom either in the group or in the tuple, it could be computed: it shows the reader what is counted, and it leaves room for projection later. A set-valued `all` among the pure goals, with the tuple as template, would not have the trap either; it is left out because a set value cannot occur in a GPU-eligible clause, and one construct should serve both layers (§6, item 5).

*Why there is no fact store.* A store that tasks update is shared state, and every statement about queries in §4 rests on a query reading none: its answers are a function of the query (Lemma 6), independent of the schedule (Theorem 5(e)), and a bulk query completes in one step with nothing to snapshot. A relation that is a value keeps all of this. The task that owns the knowledge holds the set, changes it with the set built-ins as messages arrive, and passes it to the queries it issues or sends it to the tasks that ask. What a store would add is a cheaper update, which is a matter of the implementation's representation of sets and not of the meaning (§6, item 4).

*Notation.* The concrete spelling of `¬`, of the aggregates and of their binders belongs to the front end (`not p(…)`, `count{ … : p(…) }` with the types of the tuple inferred), like all concrete syntax.

*Why ends, and why reachability.* A channel is one name for both directions, so where the name occurs says nothing about who will still send: a consumer that holds it could. Two ends make that visible, in types, and closing can then be defined by what the tasks hold. It is defined by reachability and not by a count of holders because an end can lie in a message: an end in a queue counts if someone can still receive the message and not otherwise (§4.5, R35). The definition reads processes as eager substitution leaves them, which this specification has fixed since v0.1; an implementation needs liveness of names at that precision, eventually (§5).

*Why closing does not touch channels used through one name.* Such a channel could be closed only by finding out that a holder of the name will not send, which is a property of code, not of states; and a receiver that holds the name is itself a possible sender. Leaving these channels alone keeps every existing program's meaning (§5.3, B40).

*Why messages are received before the end, and marks are read at the end.* A stream is the sequence of messages sent on it. Its end, and the failure of one of its writers, are facts about the whole sequence, and a reader that learned of them before the messages would have to decide what to do with messages it has not read. At the end there is nothing left to decide about.

*Why a send to nobody fails.* The alternatives are to queue the message, which fills the mailbox and then blocks for ever, or to drop it, which lets a producer of an endless stream run for ever unnoticed. Failing stops the producer and says why. That an orderly consumer which stops early thereby makes its producer fail is the cost; a producer that expects it runs in a group, and a conditional send is an open issue (§6, item 2(a)).

*Why abandonment is part of a step.* A transition of its own for emptying a mailbox would have no actor, and every statement about executions here is by actors (§3.1, §3.7). Done as part of the step that drops the last receive end, it is prompt, and the invariant is simple: capabilities in queues belong to channels that someone can read.

*Why a group reports a value, once.* An outcome is one fact, a future holds one value, resolving it cannot block, and its capability fits the linear discipline: the group is its owner. Failure does not travel upwards as an exception; the task that reads the outcome decides what it means.

*Why the members of a failed group are removed one by one.* See §4.5, R38. The rule that a doomed member takes no further step of its own makes the runs of a failed group as determined as those of any program; what it asks of an implementation is in §5.

**§1.9, type parameters.**

*Why two kinds, and why the name.* Sets, the order tests and the set built-ins need types without channels and futures, because names have no canonical order. A list of reply channels is useful all the same, so not every parameter can be restricted. The restricted kind is called *name-free* because that is the property §1.2 already defines and (B1) already uses; "value type" means every `τ` in this document, channels included. The mark is in the signature for the reason modes are: a caller sees from `+set(⋄α)` what may be passed, and a change in a body cannot silently change what callers may do.

*Why a data parameter rarely needs the mark.* Whether `list(τ)` is name-free is decided at the instance, from `τ`. Marking the parameter of `list` would forbid `list(ch(τ))`; leaving it unmarked forbids nothing, since `list(int)` is still name-free and may be a set element. Only a declaration that puts its parameter under `set(·)`, or passes it to a marked parameter of another data type, must mark it.

*Why no polymorphic recursion, and where it is needed.* It is not needed for the semantics: no rule reads a type, so a predicate that called itself at `list(α)` would run. It is not needed for checking either: signatures are declared, so such a call is checked against the signature like any other. It is needed wherever instances are enumerated: code or layouts per instance, per-instance extensions of tables and eligible predicates if they ever get parameters (§6, item 13), and the fixpoints of §1.2, which run over the instances reachable from a type. It also keeps a later inference of signatures decidable. Starting with the restriction is the safe order: lifting it breaks no program, and imposing it later would.

*Why "parameters of the using declaration" and not "the group's own parameters".* A `pred` or `proc` has no parameter list; its parameters are the ones in its signature, and two members of one group need not have the same ones. The rule as stated needs no common list, and it is as weak as finiteness allows: type arguments that are parameters keep the reachable instances inside a finite set of types, and any type constructor applied to a parameter does not (§2.6, N24 and N25).

*Why the prelude is three declarations.* Every unqualified name the prelude takes is taken from programs; `pair` and `none` were in use in the fixtures of this document. So the prelude is fixed at the three types that built-ins and common programs need, and anything further will have a qualified name.

**§2.7, determined instances.**

*Why an error and not a default.* The meaning would not depend on a default: by Lemma 10(d) and (B4) every instance gives the same executions. What would depend on it is everything around the meaning: which instances an implementation generates, what a diagnostic shows, and whether the typing of a program is a function of its text, which a mechanization wants. A later built-in whose result depends on a type, a printer for example, would turn a default into a meaning; with the error, such a feature can be added without changing any accepted program. The cost is small, because binders carry types: what is left are calls whose polymorphic arguments are all closed terms such as `nil` and `{}`, mostly edge cases in tests.

*Why the literals are the exception.* `ord::lt(1, 2)` and `set::card({1, 2}, n)` would otherwise be errors, which nobody would accept. The exception is sound only because the integers are rationals, so that both readings are the same values and not merely equivalent ones (§4.5, R29).

*Why no instance is written at a call.* The parameters of a `pred` or `proc` have no order, so `len[int](…)` would need one. An ascription on a term needs nothing new and always suffices.

**§1.2 and §1.8, rationals.**

*Why the integers are rationals.* With two disjoint kinds of number the canonical order would need an arbitrary rank between the integer five and the rational five, (B4) would fail for the order tests at a set such as `{}` or at a literal, and the written form `5` on a `rat` channel would be a conversion. With one kind, the order is the numeric order, `rat::of_int` is the identity, and a variable of type `rat` that is bound to `4/2` holds the value `2` like any other (§4.5, R27). The types are kept apart all the same, so that `int::mod` is never asked about `1/2`.

*Why `3/4` is one token.* The grammar of §1 has no operators, and a literal should not depend on a notation defined elsewhere. If the concrete syntax has a division operator on `rat`, `3 / 4` and `3/4` denote the same value; the only difference is a zero denominator, which is not a literal here and a call without completion there.

*How many operations.* Four operations, a constructor and two projections are the minimum; `rat::of_int` and `rat::floor` are definable and are kept because their defining equations (§1.8) are tests an implementation gets for nothing.

**Operator notation (outside this specification).**

Infix notation is defined with the concrete syntax and translated into the programs of §1; nothing here depends on it. The translation is a *typed elaboration*: which built-in an operator means depends on types, and the modes of a generated predicate depend on groundness, so it cannot run before checking. Its invariant is that the core checker accepts the expansion and reads every literal in it at the type at which the elaboration read it (§2.7). For the translation to stay a notation, it has to respect four things.

*Placement.* The calls generated for an expression stand where the atom or action that contains it stood. There are three cases.

- *In a pure goal*, the calls stand in the same goal, directly before the atom.
- *In an action that has no query* (send, bind, procedure call, spawn, the unify action), there is no such place, and the calls go into `once`s before the action. A partial operation then fails the task with `fail`.
- *In a query position* (the condition of an `if`, the query of a `once` or of an all form), the calls stay **in the query**: the query becomes a call of a generated predicate whose body holds them. Moved in front, a partial operation would turn the else-branch of an `if`, or the empty set of an all form, into an error; and it would mean one thing in an argument and another in an equation of the same query. With `y = 0`, `if p(x div y)` takes its else-branch, and `all(z : p(x div y, z))` is `{}`, as it is when the division is written as a separate atom of the query.

One exception is allowed, because it is unobservable: an expression whose operators are all **total** (`+`, `−`, `·`, and negation) and whose operands are ground before the form may be evaluated in a `once` before the form. Such a call has exactly one completion whatever its inputs, so moving it changes no outcome, and it leaves the predicate of the query as it was, which matters for `tabled all` and `@gpu all` (§3.6). Both provisos are needed: an expression with a partial operator inside it (`(x div y) + 1`) is not total, and an operand that the query itself binds is not ground before the form.

*Single completion.* Operators stand for functional built-ins and tests only, so a `once` that holds operator calls has at most one answer and discards none. This condition is about those `once`s. A generated predicate may have several answers; it is consumed under the rules of the form it stands in, the first answer for `if` and `once` and all answers for an all form, exactly as a predicate the programmer had written.

*Types first.* Which built-in an operator means follows from the types, after the reading of literals of §2.7; `x / y` on two `int` variables is ill-typed and is not integer division.

*No new names in the program.* A generated predicate is an ordinary `pred` with a name the program does not use. No reserved namespace is needed, since predicate names occur in no trace and no status. It may stand for a condition or query that is a sequence of atoms; its parameters are the free variables of the sequence, with modes from their groundness where the form stands, and it must be well-moded like any clause (§2.4). It is never in a recursive group with the clause it comes from: query forms occur only in procedures and in `P₀`, which no predicate uses (§1.9). It is visible to §3.6 like any other predicate: with a computing built-in it is GPU-eligible all the same, because a generated predicate is never in a recursive group (§3.6). For the tabled forms it should be all-output wherever that is well-moded, because a ground argument at a `−` position is allowed and selects rows by unification (R-TAB-ALL), whereas a `+` parameter makes the predicate ineligible.

**Patterns, clause sets and included files (outside this specification).**

These are notation like the operators, translated into the programs of §1. In §1 a clause head has pairwise distinct variables, a procedure has exactly one clause, and a program is one set of declarations; none of that changes. What the translations have to respect:

*Patterns in the heads of pure clauses.* A pattern becomes an equation between the parameter and the pattern at the **front** of the body, so that a call whose argument does not match fails before the body runs. An equation placed only at the end has the same answers when both searches end, and not the same search: `gen(y) :- gen(n) . (y = s(n)) . 0` recurses before it looks at `y` and never ends on an argument that matches no clause. The equations of a head may stand in any order; those of `+` positions are best put first, because a ground parameter grounds the variables of its pattern. For a pattern at a `−` position whose variables are not ground at that point, the mode analysis cannot conclude that the parameter is ground when the body has grounded them: `Γ ⊕ [t₁ = t₂]` tracks no aliasing (§2.1). Writing the same equation once more at the end of the body is a sound remedy: after the first equation the parameter has been replaced by the pattern, so the second unifies a term with itself, always succeeds and binds nothing; it adds one node to each success path and changes no answer and no order. An implementation is free to recognize it. With alias tracking (§6, item 3) it would not be needed.

*Clause sets for procedures.* Several clauses with patterns and guards become the one clause of §1.6: a chain of `if`s in textual order, the condition of each being the equations of its patterns followed by its guard, as a generated predicate. That gives the first clause that applies, and never a wait, since the inputs of a procedure are ground (§2.5). A guard is a condition like any other: the first answer is taken and its bindings reach the body (§3.5). **The chain has no branch for "no clause applies".** Such a branch would have to be typed: it must use every promise parameter exactly once and ground every output (§2.5, (end)), and it cannot, in general: for a parameter of type `prom(α)` or `−α` there is no value to bind (§2.6, N42). A failing query does not help, because typing does not see that its continuation is unreachable. So a clause set must be exhaustive by its patterns, checked by the translation, and its last clause is not a conditional: its equations are unify actions, which cannot fail when the set is exhaustive. Patterns at output positions of a procedure would need the repeated equation at every end of every branch and are better left out.

*Included files.* A program assembled from several files is the union of their declarations. By §1.6 the order of the parts has no meaning, as long as each data declaration and the clauses of each predicate stay whole and in order; so each of those belongs in one file. Names of predicates and procedures occur in no trace and no status, so a loader may rename the private ones of a library apart. Names of constructors and constants occur in values and therefore in traces, and cannot be renamed. Qualified names (§1.1) are available to a library that wants names no program is likely to choose; they are spelling only.

**F1, eventual yielding.**

*Suspensions are yields.* A suspension is already a scheduling boundary, because the task leaves the worker and returns only through R-WAKE and the run queue.

*The model description does not discharge fairness.* With cooperative fibers, `spin(0) . 0 | out⟨1⟩ . 0` can run `spin` forever without ever scheduling the output task if procedure calls contain no scheduling point, and work stealing does not help once every core is occupied by such a fiber. That execution violates clause (i) of §3.7 and is not permitted.

*Why the safe points suffice.* A stretch of steps of one task that contains no R-PROC step, no R-SEARCH step and no suspension is finite: apart from the one R-QUERY step that starts a search, each of its steps removes a constructor from the task's process or an answer from the top of its search stack, and both are finite at the start of the stretch. Hence an infinite uninterrupted execution would contain infinitely many R-PROC or R-SEARCH steps, and so infinitely many safe points.

*Why this is not a uniform bound.* The stretches are finite but arbitrarily long, because the process and the search stack can be arbitrarily large when a stretch begins. With

```
data nat = z | s(nat)
pred p : +nat
p(n) :- (∃m:nat) (n = s(m)) . p(m) . 0
p(n) :- 0
```

the search for `all(1 : p(sⁿ(z)))` leaves an immediate success alternative on the stack at each recursive descent; when the deepest recursive clause fails, `n+1` answer leaves are on top of one another, and the task takes `n+1` consecutive R-ALL-ANS steps with no R-SEARCH between them. Likewise a recursive procedure that sends one output after its recursive call unwinds, once the recursion ends, into as many consecutive R-OUT steps as it made calls, with no R-PROC between them; the same holds for sends, binds and spawns placed after a recursive call.

*Total steps are a different matter.* All of this concerns uninterrupted execution, not the number of steps a task takes in total: a receiver can be woken, lose the message to a competitor and re-suspend forever (§3.7), taking infinitely many steps with no recursion and no search. That cycle needs no safe point, since each round ends in a suspension, and it does not violate clause (i), which only covers a task that stays runnable; whether the receiver is ever served is the separate question of channel service below.

**F2, eventual scheduling, and the bounded-bypass claim.**

*Why F1 is not enough.* Eventual yielding does not help if the scheduler may pick the same tasks again forever; F2 is the other half of clause (i).

*A growing queue.* With `fork(n) :- spawn fork(n) . fork(n) . 0` the queue grows forever and every task is still reached.

*Fairness is not bounded bypass.* A bound on how long a runnable task waits is a strictly stronger property, and §3.7 does not give it. With two runnable `spin` tasks, a scheduler that runs the first for an arbitrarily large finite number of decisions and alternates from then on produces a fair execution; fairness supplies no bound that depends only on the population of two.

*The bypass interval ends at selection, not at execution.* Let worker 1 select task A and be delayed before A's first step, and let worker 2 meanwhile select a yielding task B again and again. The queue is first-in first-out, two tasks are present, the delay is finite and violates no fairness condition, and yet arbitrarily many decisions fall between A's becoming available and A's first step. With the interval ending at selection, A's interval is over after one decision and the later selections of B are outside it. The alternative, treating selection and first step as one atomic event for this metric, is not chosen, because it describes no real multiworker scheduler.

**F3, external receivers.**

In `src(x) . 0 | spin(0) . 0` with `src ∈ Ext` and a silent environment, the receiver stays in status `run` forever and never takes a step, and the execution is fair (§3.7): clause (i) exempts it and the environment has no obligation (§3.2).

**F4, the wake at the enabling operation.**

*Two separate questions.* Clause (ii) needs **that** a wake is issued while a resource is available, and it needs a suitable choice of **which** waiter it goes to. A queue discipline answers only the second; F4 and F5 answer the first and F6 the second.

*Why the wake belongs to the enabling operation.* The wake condition of a resource is a state: a mailbox with a message for a suspended receiver, a mailbox with a free slot for a blocked sender, a resolved future. It can be short-lived. If wakes are issued by a separate worker that looks at the resource from time to time, a competitor can send a message and another can consume it between two looks, every time, and the suspended receiver is never woken although R-WAKE was enabled for it infinitely often; that execution violates clause (ii), whatever the order of the wait queue.

*Why a record that a wake is owed is not enough.* Take a mailbox of capacity one with receiver A suspended on it. A sender inserts a message and leaves such a record; a running receiver B consumes the message before the wake worker acts. If the worker now changes A from `waitc(c)` to `run`, the implementation has taken a step the model does not have: the mailbox is empty and R-WAKE is not enabled for A. If the worker instead checks the guard when it runs and finds it false, it can miss every interval of availability, which is the failure the record was meant to prevent.

*No reservation.* In that example, A is in status `run` when B takes the message; that is an ordinary execution of the model, R-SEND, R-WAKE for A, R-RECV by B, and when A is dispatched it finds the mailbox empty and re-suspends by R-RECV-EMPTY.

**F6, choice of the waiter.**

*Futures.* The condition of a future is stable once it is resolved, and all waiters are woken, so for futures only F4 and F5 matter.

*One wake per enabling operation from a first-in first-out wait queue suffices (hand argument).* A task that suspends does so when the condition is false (by F5); each later enabling operation wakes the head, so a task at position `k` is woken by the `k`-th one after its suspension; and if fewer than `k` occur, every unit they made available is consumed by a woken task or a competitor once the woken tasks have run, which they do by F2, so the condition does not stay true and R-WAKE is not enabled for the task infinitely often.

**Pure engine: choice points (§5).**

With a table `item : −int` with rows `(1), (2)` and

```
pred two : −int
two(x) :- item(x) . (x = 2) . 0
```

`once two(x)` must bind `x` to `2`: the match `x = 1` is tried first and fails at `x = 2`, and the search backtracks into the second row. An engine that commits to the `≺`-least row of `item` would report failure, which for `once` raises `fail` and for `if` selects the wrong branch.

**Staging and commitment, rule 3 (§5.1).**

*Why the time of the comparison is not constrained.* A requirement that places the comparison itself at the commit is not observable: neither `inspect` nor the event sequence of the batch record separates a backend that compares early and withholds every effect from one that compares at commit, and there is no semantic reason to prefer one.

**Case G19 (§5.1).**

*Why the controlled observation is not enough.* Item 8 of the coverage list in §5.1 asks that a lone query returns without a forced flush, and the controlled cases are run a second time "with no forced flush" for that purpose. That observation is weaker than it looks. In the controlled harness the query completes inside a `commit` command, and a backend may do the physical work as part of the commit itself; and when the lone query's task stands at its query, nothing else is runnable, so the idle condition of §5 fires. A production backend that flushes **only** on batch size or on CPU idleness passes all of it and still delays a lone query forever while other work keeps the CPUs busy. G19 tests that situation, and it is run without the harness commands, under the implementation's real scheduler and its production flush policy, like the cases of §5.2.

*Budget failure versus nonconformance.* The two are different claims:

- *Eventual delivery* is the normative guarantee: in every fair execution the lone query's result is delivered (§5) and the report is emitted. It is a property of infinite executions. No finite run refutes it, since the report may come later; and §3.7 allows a fair scheduler to run `spin` for an arbitrarily long finite stretch before it schedules the query's task, or its continuation after the result is there. A run can therefore miss any budget and still be a prefix of a conforming execution, with a flush timer that works.
- *Delivery within the budget* is what the test measures. It is a wall-clock property and **not a requirement of this specification**, which contains no time bounds: `t_flush` is a parameter of the flush policy, not a deadline for an observable event.
