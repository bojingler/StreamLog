---
name: streamlog-programming
description: Write, extend, review or fix StreamLog programs, in the formal syntax (.sl) or the KL1-flavoured syntax (.kl1). StreamLog is a concurrent logic language with pure predicates and backtracking (pred), effectful procedures (proc), groundness modes, linear futures, bounded channels that close, groups of tasks that contain failures, spawn, the query forms once, if, all, tabled all and @gpu all, operator and list notation over the built-ins, patterns in clause heads with clause sets and guards for procedures, included files, and the standard library (listkit, mapkit, numkit, textkit, and host for the clock, timers, files, TCP, random numbers and arguments). Use this skill whenever a .sl or .kl1 file is written or edited, when someone asks how to express something in StreamLog, or when `streamlog check` rejects a program, even if they don't say "StreamLog".
---

# Writing StreamLog programs

StreamLog descends from the Fifth Generation languages (KL1, Guarded Horn Clauses,
Parlog), but it does not run their source code: a program in one of them has to be
rewritten. Treat StreamLog as a small, strict language: every program goes through a
type, mode and linearity checker before it runs, and the checker is right more often than
intuition from Prolog or Erlang. Write a little, run `streamlog check <file>`, and fix
before you go on.

## The model in eighteen rules

1. **Two kinds of code.** `pred` declares a *pure* predicate: it can backtrack, it has no
   effects, and its clauses use only equations, calls of pure predicates and `∃` (and,
   since v0.12, negated calls and aggregates: rule 18). `proc`
   declares a *procedure*: it is deterministic, commits to the first of its clauses that
   applies (rule 16), and does all the effects. Failure inside a search means backtracking. Failure in a procedure, for example
   an equation that does not unify, is an error, `err(fail)`.
2. **Effectful code reaches pure code only through a query form.** These are `once p(…)`
   (first answer, an error if none), `if p(…) then … else …`, `D = all(T : p(…))`,
   `D = tabled all(T : p(…))` and `D = @gpu all(T : p(…))`. Calling a `pred` directly as an
   action is rejected.
3. **Modes.** Every parameter is `+` (input: ground at the call) or `−` (output: ground
   when the clause succeeds). A predicate or procedure must ground all its outputs and,
   in pure clauses, every `∃` variable too. The analysis is conservative: if a variable
   is ground only by aliasing, the checker does not know it. At a call, an output argument
   may be any term, not only a fresh variable: a known value, which the answer must then
   match (`listkit::select(Y, L, R)` with `Y` known removes it from `L`), or a pattern
   with fresh variables (`set::min(S, pair(_, Best))`).
4. **Ground messages.** Whatever is sent on a channel, bound to a future or passed as a
   `+` argument must be ground.
5. **Futures.** `(νφ:τ)` (KL1: `new F : fut(τ)`) creates a future. The read side `φ` can be
   copied freely and read with `wait φ(x)`. The write side `φ!` is *linear*: on every path
   it is used exactly once: by `φ! := t`, by passing it to a `prom(τ)` parameter of a call,
   a `spawn` or a `group`, by naming a new group with it (`group φ! q(…)`), or by sending it
   in a message. Dropping it and using it twice are both rejected. If the task
   that owns `φ!` fails, `φ` is poisoned and its readers get `err(poisoned(e))`.
6. **Channels** are shared mailboxes with a capacity of at least 1: `(νc:τ, κ)` (KL1:
   `new C : ch(τ, κ)`). A send blocks while the mailbox is full; a receive blocks while it
   is empty. A mailbox is first in, first out. Channel names are ordinary values: put a
   reply channel inside a request. A channel also has two **ends**, `c⁺` to send and `c⁻` to
   receive (KL1 `C⁺`, `C⁻`; ASCII `c^+`, `c^-` in both), of types `snd(τ)` and `rcv(τ)`:
   hand each task the end it needs, and the channel closes by itself once no task can send
   any more, which `on c⁻(x) then … else …` sees as the end of the stream. A write
   capability is not a value; it travels beside one, after a semicolon: `c⟨t ; φ!⟩`.
   A **group** runs a call whose failure stays inside: `group φ! q(…)`, and `φ` holds the
   outcome. See references/syntax.md, *Ends, capabilities in messages, `on` and groups*,
   and idioms 15 for whole programs.
7. **Tasks.** `P | Q` in the initial process, and `spawn q(…)` anywhere, start tasks.
   A procedure body is sequential: no `|` in it, ever. A call of a procedure may stand
   anywhere in a body, not only last: its body runs in the same task, and then the actions
   after the call (`hanoi(N - 1, A, C, B), out ! move(A, C), hanoi(N - 1, C, B, A)`). Only
   a call that comes last keeps the nesting flat; the reference machine stops at 50,000
   levels. A spawned procedure gets ground value arguments and moved promises; it may not
   have `−` parameters (results come back through a future or a channel).
8. **Variables are task-local.** Tasks share only channels and futures. `|` copies
   variables, so binding `x` on one side does nothing to the other side.
9. **Tables** are sets of constant rows: `table edge : −node × −node rows (a,b), (b,c)`.
   They have no handwritten clauses, and their rows are enumerated in canonical order,
   not in the order written. Large tables come from files, read when the program is
   loaded: `table edge : −node × −node from "edges.tsv"` (KL1:
   `:- table edge(-node, -node) from "edges.tsv".`), the path relative to the declaring
   file; `.tsv`/`.tab`, `.json` and `.jsonl`/`.ndjson` by extension; UTF-8 unless the file
   starts with a byte order mark or the declaration says `encoding "utf-16le"` (also
   `utf-16be`, `utf-32le`, `utf-32be`). Columns are `int`, `rat`, `string` or a data type
   without arguments; a cell of a data-type column names a constant. See
   `references/syntax.md`.
10. **The environment** is reached through `Ext` channels (KL1: `:- ext name : ch(τ).`). Their
    payload types must be *external*: no channels or futures inside, and at least one value.
    With the command line, every `c!v` goes to standard output, and inputs come from standard
    input as lines `c?v` or `c v`.
11. **Built-ins are pure predicates.** Arithmetic, comparison, strings and sets are
    predicates with outputs, called like your own: `int::add(x, 1, y)`,
    `ord::lt(x, y)`, `string::concat(s, t, u)`, `set::card(s, n)`, and `member(x, s)`.
    Their `+` arguments must be ground. In a procedure, reach them through `once`, `if`
    or an `all` form, as every pure call. A call without an answer (`int::div(x, 0, q)`,
    `set::min({}, x)`) fails like a query with no matching clause: `once` reports
    `err(fail)`, `if` takes its `else`. Integers have no size limit. The table is in
    [references/syntax.md](references/syntax.md). Arithmetic and comparisons are
    usually written as operators (rule 15).
12. **Set values** come from the `all` forms, from the set built-ins, or written in the
    program: `{1, 2, 3}`, normalized (`{2, 1, 2}` is `{1, 2}`), with values only as
    elements. To put a variable in a set, use `set::insert(x, {}, s)`.
13. **Type parameters.** `data tree(α) = …` lists its parameters; `pred len : +list(α) ×
    −int` has those of its signature. A declaration is checked once, with `α` as a type of
    its own, and used at any type. Mark a parameter `⋄α` (`''a`) if the code compares it,
    puts it in a set, passes it to a set built-in, or passes it on to a marked parameter of
    another declaration: with `data bag(⋄α)`, write `data wrap(⋄α) = w(bag(⋄α))`, and a
    predicate that calls `same : +⋄α × +⋄α` on its argument needs `⋄α` too. Every program has `list(α)` (`nil`,
    `cons`), `option(α)` (`none`, `some`) and `pair(α, β)`; don't declare those names.
    Tables, `Ext` channels, `main` and predicates for `tabled all` / `@gpu all` use closed
    types. Each clause must fix the type of every term: where nothing does (`len(nil, n)`),
    write an ascription `(nil : list(int))`.
14. **Rationals.** `rat` is exact: literals `1/2`, `-7/2`, built-ins `rat::add`, `sub`,
    `mul`, `div`, `make`, `num`, `den`, `of_int`, `floor`. The integers are among its
    values (`4/2` is `2`), but `int` and `rat` never mix without a built-in. An integer
    literal is read at `int` unless only `rat` fits.
15. **Operators, conditions and lists are notation for the built-ins.** `x + 1`, `n * m`,
    `-x`, `q / 2` (`rat` only), `n div 2` and `n mod 2` (`int` only, floored); `x < y`,
    `x =< y`, `x > y`, `x >= y`, `x == y`, `x \== y` (`≤ ≥ ≠` in the formal syntax); `[]`,
    `[a, b]`, `[h | t]`. The type of the operands picks `int::` or `rat::`; they never
    mix. Operands must be ground where the calls stand: right before the atom in a pure
    clause, before the action in a process (a partial `div` there fails the task), inside
    the query after `if`, `once` or an all form (a failed `div` there means *else* or `{}`).
    Conditions may be sequences: `if x > 0 . x < 10 then …` (KL1: `if X > 0, X < 10 then`),
    `all(y : edge(x, y) . y > 3)`, `once (p(x, y) . y > 0)`. `==` tests ground values and
    binds nothing; `=` unifies. No expressions in clause heads, set values, table rows, or
    the template and destination of an all form. `streamlog fmt <file> --expand` prints
    what the notation expands to.
16. **Patterns and clause sets.** Clause heads take their arguments apart:
    `app([H | T], M, [H | U]) :- app(T, M, U).`, `d(num(_), num(0)).` A procedure may have
    several clauses, standing together, with patterns at its `+` value parameters and an
    optional guard before `|`: `serve(withdraw(N, C), In, B) :- N =< B | C ! paid(B - N), …`.
    The first clause that matches and whose guard holds is taken, for good. The clauses
    must cover every value and each must be reachable; a guarded clause covers nothing in
    that check, so the last clause has no guard, and is usually one of variables. `_` is a
    fresh variable at each occurrence; `streamlog check` warns about a named variable used
    only once.
17. **Files and the standard library.** `:- include("shapes.kl1").` or `include
    "shapes.sl"` adds a file, relative to the including one, in either syntax; each file is
    read once. Every name is declared in one file, its clauses with it, and `main` stands
    in the file you run. `:- include(listkit).` brings in a module of the library, built
    into the binary: `listkit` (lists), `mapkit` (maps as `set(pair(k, v))`), `numkit`
    (numbers), `textkit` (text: split, join, find, words, lines, trim), and `host` (the clock, timers, files, TCP, random numbers, arguments and
    environment variables of a run; see streamlog-run-and-test). Their names are qualified, `listkit::append`, so yours never clash. Before
    writing `append`, `reverse`, `nth`, `msort`, `sum`, `max`, `gcd`, `pow`, `between`, a
    map lookup, or anything that walks through a string, use the library's.
18. **Negation and aggregates (specification v0.12).** In a pure
    clause, `¬item(x)` (ASCII and KL1: `not item(X)`) holds when the call has no answer;
    every argument must be ground before it, and it binds nothing. `(n = count{y:node |
    move(x, y)})` (KL1: `N = count{Y | move(X, Y)}`; several tuple variables
    `count{X, Y, Z | tri(X, Y, Z)}`) counts the answers for the group, the atom's other
    variables, which must be ground before it; `sum`, `min` and `max` take the values of
    the first tuple variable. Tuple variables stand at output positions of the atom.
    **A group with no answers:** `count` and `sum` give `0`; `min` and `max` give no value,
    so the clause gives no row for that group. To get a row with `0` for every person, bind
    the group by another atom first: `deg(P, N) :- person(P), N = count{Y | knows(P, Y)}.`
    A predicate may not use its own recursive group negatively or under an aggregate
    (stratification). Both machines run them (`streamlog run`, `ref run`, `query`). v0.12
    also widened what `tabled all` and `@gpu all` accept: relation arguments `+set(ρ)`; negated calls of a predicate
    outside the recursion, also in recursive clauses; and, in predicates that are not recursive, aggregates and built-ins that compute
    (`X + 1`, `int::add`, `string::concat`). They run
    on both machines and every device: negated calls as anti-joins, counts, `min`, `max`,
    integer sums and integer arithmetic on the device itself; predicates that compute
    rationals or strings are computed on the CPU at load, and the instance of a predicate
    with relation arguments when a query first passes its sets. The grammar is in
    [references/syntax.md](references/syntax.md), *Negation and aggregates*. A negated call
    needs only the first answer of its search; an aggregate needs the whole search, so it
    must terminate, or the query runs for ever.

The full grammar of both syntaxes, the reserved words and the KL1 rules for implicit
variables are in [references/syntax.md](references/syntax.md). Read it before writing
anything non-trivial in a syntax you have not used in this conversation yet.

## Choosing the syntax

- **KL1-flavoured (`.kl1`)** is easier to write: capitalized variables, `,` between goals,
  implicit `∃` for variables whose type follows from the declarations.
- **Formal (`.sl`)** is the notation of the specification (`ν`, `∃`, `c⟨t⟩`, `. 0`). Every
  Unicode symbol has an ASCII spelling (`new`, `exists`, `<t>`, `-`, `*`, `main =`).

If a project already has files, keep to their syntax. `streamlog fmt <file> --kl1`,
`--formal` or `--ascii` converts a program, comments included, and is also a quick way to
see how the checker reads it: KL1 implicit variables come out as explicit `exists`.

## Workflow

1. Declare the data types, the `Ext` channels and the signatures first. The modes are
   where the design happens: decide for each argument who grounds it.
2. Write pure predicates for decisions and searches, procedures for effects and tasks.
3. Run `streamlog check <file>` after each change. A rejection names the clause, the
   construct and the rule, and points at the action or atom it is about (or at the
   start of the clause, when the problem is at its end). It reports all errors of syntax and
   of names together (the first 20 are printed), then, once there are none, one type error
   per clause. What may only follow from another error is left out, so check again after a fix.
   [references/rejections.md](references/rejections.md) gives the usual causes and fixes.
   Try a pure predicate on its own before building on it:
   `streamlog query <file> 'path(a, Y)'` prints its answers in search order, `no` if there
   are none (see **streamlog-run-and-test**).
4. Run it and pin down its behaviour as described in the **streamlog-run-and-test** skill.
   For queries over larger relations, see **streamlog-bulk-queries**. To drive a program
   from Rust, see **streamlog-embedding**.

## Idioms

[references/idioms.md](references/idioms.md) holds complete programs that pass the
checker and give the stated traces on both machines:

- delegating a result to a spawned task through a future;
- a producer and consumer on a bounded channel, with a stop message;
- a server that spawns one handler per request and is shut down cleanly;
- searching with `once`, and collecting with `all`;
- transitive closure with `tabled all` and `@gpu all`;
- a loop that serves inputs from the environment;
- consuming a set with `member`;
- counting with integers: a range of numbers by recursion with operators, a filtered
  `all`, and a test that chooses a branch;
- a generic predicate at two types, a fold over a set with `set::to_list`, and rationals;
- patterns in pure clauses, and a server whose requests are a clause set with a guard;
- the standard library: sorting, counting and looking up with `listkit`, `mapkit` and
  `numkit`, and which of their predicates enumerate (`host` is in streamlog-run-and-test);
- the classic shapes of tasks: a pipeline that grows a stage per value (the sieve), a
  tree of tasks that sums over futures, and a rewrite system in pure code (simplifying a
  derivative);
- negated calls and aggregates, and why a sum ranges over tuples, not values;
- a stream that ends when its writers are gone, a failure that a group contains, and a
  deadline that races the work;
- a server on TCP with a worker for each connection;
- shared state in channels, taken in one order so that no two tasks wait for each other;
- a binary search tree in the formal syntax: a recursive type and patterns in clause heads;
- taking text apart: lines, words and `key: value` with `textkit`, and a walk over the characters.

Branching on the shape of a value is done with a clause set (rule 16): one clause per
form of the value, each with its own pattern. Within one body, an equation is not a test:
in a procedure, an equation that fails makes the task fail; ask with `if` instead.

## What the language does not have

Don't invent these. Each has a usual workaround:

| Missing | Instead |
| --- | --- |
| operators on strings or sets, powers | the built-ins: `string::concat`, `set::union`, a recursive predicate |
| splitting, trimming or searching a string with a built-in | `textkit` of the library (idioms 19); for a walk of your own, the list of `textkit::codes` |
| a fold over a set (sum, product) | for a sum, a least or a greatest element, an aggregate over `member` (rule 18): `(t = sum{w:int \| member(w, s)})`; otherwise `set::to_list`, then `listkit::sum` or a recursion over the list |
| closing a channel by hand | hand out its ends: `spawn producer(C⁺)`, and the reader's `on C⁻ ? X then … else …` sees the end once nobody can send any more (rule 6, idioms 15); or a stop message in the data type (`item(int) \| stop`) |
| select over several channels | one channel carrying a data type with one constructor per source |
| a deadline or a budget for a group | a timer of the module `host` that races the work (idioms 15) |
| cut, assert | `if … then … else …`, or a negated call in pure code (rule 18); tables are fixed at load time (from the program or from files) |
| a commit to the first clause that matches, in pure code | order the clauses, the most specific first and a catch-all last, and take the first answer with `once` (idioms: a rewrite system); or decide in a procedure clause set, which commits |
| `map`, `filter`, `fold` over a list | no higher-order predicates: one recursive predicate per fold, as `listkit::sum` is |
| floating point | `rat`, exact; there is no conversion to or from strings yet |
| rendezvous channels | capacity 1 and a reply channel |
| private names, export lists | every name of every file of a program is visible to all of them; a namespace of your own (`geo::area`) keeps a family of names apart, but it is spelling only and opens no scope |

A server that waits on a channel by its one name, `C ? M`, after its last client has gone is
*deadlocked* in the sense of the language (exit status 2), not idle. Give it the receive end
and let it read with `on C⁻ ? M then … else …`, so that it ends when its clients have gone,
or stop it with a message.

## Reporting

When you hand over a program, say which syntax it is in, that `streamlog check` accepts
it, and what it printed when you ran it. If you could not run it, say so.
