# Conformance cases

Every normative example and test case of the specification, transcribed into files that
the test suites of every machine read. The specification is the source; where a file and
the specification differ, the file is wrong.

Three directories are not from the specification: `contract/` holds cases of this
implementation on the contract of §5, `notation/` the cases of its operator and list
notation (see below), and [`coverage/`](coverage/README.md) a table that says for each sentence of the specification
which check holds it, with programs for those that nothing held.

| Directory | Specification | Contents |
| --- | --- | --- |
| `examples/` | §3.8–§3.10 | The three worked examples, in both concrete syntaxes, with their traces |
| `static/` | §2.6 | N1–N71: programs the type checker must accept or reject, with the reason; a case with several programs or a control has one file for each (`N31-literal.sl`, `N22-control.sl`), 109 files. N43–N56 (specification v0.12: negation, aggregates, stratification, the flat fragment) and N57–N67 (v0.13: channel ends, capabilities in messages, `on`, groups) are judged by the checker; N68 (six files) and N69 (v0.13.5) are about the names of the built-in types, N70 (four files, v0.13.11) about leading zeros. `N18.sl` expects *accept*, as §2.6 has said since v0.12.1 (erratum E3) |
| `fixtures/` | §5.1–§5.3 | The declarations shared by the cases of a suite, without an initial process |
| `controls/` | §5.3 | B1–B47: behavioural controls. Every run must produce exactly the given trace. B28–B34 (v0.12) are in `cases-v012.txt`, over `fixtures/controls-v012.sl` as well; B35–B47 (v0.13: ends, closing, capabilities in messages, groups; B46 since v0.13.2, `spec/ERRATA.md`, E6; B47 since v0.13.15) in `cases-v013.txt`, over `fixtures/controls-v013.sl` (its consumer is `consume`, as v0.13.1 corrected it: `spec/ERRATA.md`, E5). Both machines run B35–B46: the reference machine since 0.3.8, the parallel runtime B40–B45 since 0.3.10 and B35–B39 (ends and capabilities in messages) since 0.3.11. A process in a row may contain ` \| `: the name and the description are the first two fields, the trace the last |
| `spawn/` | §5.2 | S1–S7: spawn conformance, under the uncontrolled harness |
| `bulk/` | §5.1 | G1–G33: backend conformance, under the controlled harness. G22–G33 (v0.12) are in `cases-v012.txt` and `G32.sl`, over `fixtures/bulk-v012.sl` as well |
| `contract/` | none | C1–C14: cases of this implementation on the contract of §5; see below |
| `notation/` | none | O1–O43: the operator and list notation, patterns and clause sets, included files and the standard library of the front end, 78 cases, the expansions they must give (`*.core.sl`), and the files they include (`include/`); see below |

The cases of v0.12 (B28–B34, G22–G33) run on the reference machine. The parallel runtime
runs B28–B34 and the cases of G22–G33 under `all` (since `0.2.25`) and under `tabled all`
(since `0.2.26`), and under `@gpu all` on every device those of negated calls, G22–G24
(since `0.2.28`), of aggregates and computed values, G25–G30 (since `0.2.29`), and of
relation arguments, G31, G33 and G32 in both batch shapes (since `0.2.32`): every case
runs on both machines.

## File formats

Programs are written in the formal syntax (`.sl`) or the KL1-flavoured syntax (`.kl1`);
see [`docs/language/syntax.md`](../docs/language/syntax.md). Directives are comment lines of the form
`% key: value`.

**Case tables** (`cases.txt`) have one case per line: `name | what it tests | initial
process | script`. The program of a case is the fixture of its suite followed by
`main = <initial process>`.

**`OP`** in a program stands for a query operator. The case is run once with each of
`all`, `tabled all` and `@gpu all`, unless its file says otherwise.

**Uncontrolled scripts** (§5.2, §5.3) are sequences of

- visible events: `c!v`, `err(e)`, and the outcome `✓` or `δ`;
- `quiescent`: the run is waiting for the environment at this point;
- `in(c, v)`: the harness supplies the input `c?v`;
- `inspect(φ) = None | Some(v) | Err(e)`: the store entry of a future bound by the `ν`
  prefix of the initial process;
- `stop`: the harness stops the run here (S6, G19).

A run passes if it produces exactly the script. On the reference machine a script is
checked on every interleaving of the program.

**Controlled scripts** (§5.1) are sequences of the commands `release(X)` and `commit(X, n)`,
of the notifications `reach(X, n)`, `suspended(X)`, `ended(X)`, `failed(X)`,
`committed(X, n)` and `woken(Y)`, each an assertion about the command before it, and of
`inspect` assertions. `% labels:` names the components of the program in textual order;
`% script NAME:` and `% events NAME:` give a script and the visible events it must produce.
A case without a script uses the default script of §5.1.

**Batch shapes** (§5.1). `% batch-shape: {(F,2), (G,1)}` names the queries of a case that a
backend which batches must evaluate together. Such a backend runs each script of the case
twice: in the *shared* run the named requests are held until all are staged and are then
one physical batch; in the *separate* run every request is a batch of its own. Each run is
checked against the batch record of the test mode: the grouping, and for the shared run
that the batch was evaluated before the first commit of a named query began. A run whose
events are right and whose record is not fails the batch-shape requirement, and is reported
as that. The parallel runtime batches `@gpu all`; the reference machine forms no batches,
and the directive does not apply to it.

## The contract cases

The suites of the specification leave some clauses of the implementation contract (§5) and
of the rules of §3 to a single waiter, a single message or a single owner. A runtime that
woke only one waiter of a future, served a mailbox last-in first-out, forgot a blocked
sender, or split write capabilities wrongly at `|` passed all of them: this was found by
injecting those faults into the parallel runtime. C1–C12 close those gaps. C13 pins down
a choice this implementation makes where §5 leaves room (specification v0.13). C14 makes
every device run the dense plan of `ext(p)`, which only a domain of 256 constants or more
takes.

| Cases | What they pin down |
| --- | --- |
| C1, C2 | F6: a bind, and the poisoning of R-ERROR, wake every waiter of a future |
| C3, C4 | A mailbox is first-in first-out; a freed slot wakes a blocked sender (F4) |
| C5, C6 | Each freed slot and each message wakes one of several waiters (F4, F6) |
| C7, C8, C9 | R-PAR and R-SPAWN: a failing task poisons only the futures it owns |
| C10 | F2: the oldest runnable task is not bypassed for ever |
| C11, C12 | F6: the waiter of a channel that has waited longest is served |
| C13 | v0.13: a send that finds room on an abandoned channel fails, as §3 says; §5 lets an implementation detect abandonment late, which would let the send through and show `out!0` (question C35 to the author, `plans/deferred.md`) |
| C14 | The dense plan of `ext(p)` (A8): a recursion over 256 constants whose rounds are products of bit matrices on the device (`streamlog plan` says `dense, n = 256`); on every device the reference machine's `out!256` |

They are not normative. Their required events are not derived by hand: the reference
machine establishes them, under every interleaving for C1–C9, C13 and C14, and under its round-robin
scheduler for C10–C12, which never end and are stopped at the event, as S6 is. C10–C12
show starvation only when a runtime has one worker; with more workers they pass trivially.

## The notation cases

Operator and list notation is concrete syntax, which the checker expands into calls of the
built-ins before anything runs ([`docs/language/syntax.md`](../docs/language/syntax.md), *Operators and
lists*); so are patterns and clause sets, which the front end translates into equations and
chains of `if` (*Patterns and clause sets*), and included files, which it puts together
into one program (*Included files*). The cases of §5 are written without it and test no front end, so `notation/` adds
the family O. The files that O38 and O39 include are in `notation/include/`; they are not
cases of their own. A case file is in either syntax and is one of:

- an **expansion** (`% expands-to: O1.core.sl`): the program it elaborates to must be the
  one in the named file, written without notation, up to the names of variables. Generated
  predicates are compared by name, since their names are part of the notation;
- a **run** (`% events:`), as in `examples/`; most cases are both;
- a **rejection** (`% expect: reject` with `% reason:`).

Each case is judged in its own syntax and, if the front end reads it, printed in the other
syntax with its notation, read back and judged again. `fmt` must read back to itself in
both. Cases that the parser rejects are judged in their own syntax; `O8-chain` and `O22`
have a KL1-flavoured twin.

| Cases | What they pin down |
| --- | --- |
| O1, O2, O3 | The calls of an expression go into `once`s before a send, a call and a spawn, and directly before the atom in a pure goal |
| O4 | Placement: `x div y` with `y = 0` in a condition takes *else*; in a send it fails the task |
| O5, O6 | Types first: `int::` or `rat::` by the type of the operands, `/` at `rat`, `div` at `int`; mixing them is refused |
| O7, O8, O21 | Precedence, associativity and signs; chained comparisons and `x / 3/4` are refused |
| O9 | Comparisons in the canonical order on strings, constructors and sets |
| O10, O11, O19 | Conditions and all queries of several atoms: generated predicates, their modes, the first answer |
| O12, O13, O22 | Places without room for calls, and an operand that is not ground |
| O14 | A generated name the program already uses gets a suffix |
| O15 | List notation, in programs and on input lines |
| O16 | Type parameters: `==` at `⋄α`, and a generated predicate with a type parameter |
| O17, O20 | Partial operators stay in the query; the two provisos of the exception; eligibility of generated predicates for `tabled all` and `@gpu all` |
| O18 | `==` against `=` |
| O23, O24 | The two rejections with messages of their own |
| O25, O26, O27 | Patterns in pure heads: the equations, inputs first, an output repeated at the end only when its variables are not ground by the inputs, the answer order; a bound output that fails at the head; repeated variables, `_`, and literals compared by value |
| O28, O29 | Rejections: an output pattern the body leaves unbound, `_` at an output, an operator in a pattern, a set pattern with a variable, a guard in a pure clause |
| O30 | GPU eligibility: a constant in the head keeps a predicate eligible, a constructor does not, and the message names the pattern |
| O31, O32 | Clause sets: the first clause that applies, guard bindings in the body, a guard calling a declared predicate, a channel taken out of a message; the guard bar against a send (`O31-bar`) |
| O33, O34 | Rejections: clauses that do not cover every value, a guarded last clause; a clause that can never apply, by value (`2/2` after `1`) and through a misspelt constant |
| O35, O36, O37 | Rejections: a pattern at a promise or output of a procedure; a clause that drops a promise, reported against the clause as written; clauses that do not stand together |
| O38 | Included files: three files in both syntaxes, one included twice and a cycle, each read once; printed, the root file with its include lines |
| O39 | Rejections: a name declared in two files, with both places; a clause apart from its declaration (`O39-clauses`); an initial process in an included file (`O39-main`); a missing file, at its include line (`O39-missing`) |
| O40 | The standard library: `listkit` and `mapkit`; a program's own `append` beside `listkit::append` (`O40-own`); rejections of a clash with a module (`O40-clash`) and of an unknown module (`O40-module`) |
| O41 | A condition without variables that needs a generated predicate: the predicate gets an input it does not use, called with 0 (found by the generated programs with notation) |
| O42 | What holds between a program and a library module it includes (§1.1, L1 to L4): its public names used, and names declared in the namespaces of modules that it does not include; rejections of a declaration in the module's namespace (`O42-declares`), of a predicate the module has for itself (`O42-helper`), of a hidden constructor (`O42-constructor`) and of the module's channel (`O42-channel`) |
| O43 | Open and closed types of a module: a last clause for the cases of `host::reply` that may come later, accepted after all of today's cases, and none needed for `host::link` or in a predicate; the rejection without it (`O43-closed`) |

Like the contract cases, they are not normative: the notation is not part of the
specification, and the reference machine establishes their traces.
