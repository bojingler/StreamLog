# Why `streamlog check` rejects a program, and what to do

A rejected program makes the tool exit with status 65. Parse errors are reported as
`file:line:col: message`, type errors as `file:line:col: <where>: message (rule)`. `<where>` is
`main`, `clause of q` for a procedure, `clause n of p` for a pure predicate, and
`clause n of q` for a clause of a procedure's clause set. The rule in
parentheses is the typing rule of the specification that failed (`send`, `bind`, `spawn`,
`end`, `p-end`, `query`, `gpu`, …).

## Contents

- Groundness and modes
- Negation and aggregates
- Futures and promises (linearity)
- Tasks and procedures
- Channel ends, capabilities in messages and groups (v0.13)
- Queries and predicates
- Type parameters, the prelude and rationals
- Operators, comparisons and conditions
- Patterns, clause sets and `_`
- Included files and the library
- Declarations and syntax
- A program written for a version before Beta
- Examples the test suite keeps honest

## Groundness and modes

| Message (abridged) | Cause | Fix |
| --- | --- | --- |
| `the message x is not known to be ground (send)` | sending a variable nothing has bound | bind it first: receive it, `wait` for it, get it from `once`, or unify it with a ground term |
| `y must be ground when the body finishes and is not known to be (end)` | a `−` parameter of a procedure is never bound | bind every output on every path, including both branches of each `if` |
| the same, for `get(C, G) :- C ? G.` | a receive, `wait` or `∃` that names an output parameter binds a new variable of that name, which shadows the parameter; the output stays unbound | receive into a fresh name and bind the output: `C ? X, G = X` |
| `w must be ground when the body finishes … (p-end)` | in a pure clause, an output or an `∃` variable is left unbound, or only equated with other unbound variables | every local of a pure clause must end up ground; drop unused locals |
| `the input argument x of p is not known to be ground (query)` | a `+` argument of a query is unbound | ground it before the query, or make the parameter `−` |
| `argument 1 of q, x, is not known to be ground (spawn)` | a spawned call gets an unbound value | spawns take ground values only |

The analysis does not track aliasing: after `X = Y` with both unbound, binding `Y` later
does not make `X` known to be ground. Unify with the ground term directly.

## Negation and aggregates

| Message (abridged) | Cause | Fix |
| --- | --- | --- |
| `the argument x of the negated call ¬item(x) is not known to be ground (p-not)` | a negated call binds nothing; its argument is bound only after it | move the goal that binds `x` before the negation |
| `x is in the group of the aggregate … and is not known to be ground (p-agg)` | an aggregate counts for the group the clause has reached; it does not enumerate groups | bind the group first: `move(X, _), N = count{Y \| move(X, Y)}` |
| `in the aggregate …: the input argument y of ord::lt is not known to be ground (query)` | a tuple variable at an input position: nothing enumerates its values | aggregate over a predicate or table that produces them |
| `the tuple variable w does not occur in the atom of the aggregate (§1.4)`, or `… is not bound by the atom (p-agg)` | a tuple variable that does not occur in the atom | drop it, or put it where the atom gives it a value |
| `` `sum` adds numbers `` / `` `min` selects by the canonical order `` | `sum` at a type other than `int` or `rat`; `min` or `max` at an unrestricted parameter | sum numbers only; mark the parameter `⋄α` for `min` and `max` |
| `the argument _ of the negated call ¬likes(x, _) is not known to be ground … define a predicate without this parameter and negate that` | `_` asks for a value, and a negated call finds none | `likes_someone(x) :- likes(x, _)`, then `not likes_someone(x)` |
| `p uses itself negatively, in a negated call or as the atom of an aggregate: the program is not stratified (§1.6)` | recursion through `¬` or through an aggregate | split the relation: compute what the negation or aggregate asks about in a predicate that does not depend on the clause |
| ``expected a call, a comparison or an equation``, ``expected a term, found `¬` ``, or `a negated call or an aggregate is a goal of a pure clause, not an atom of a condition` | `¬` or an aggregate after `if`, `once` or in an all form | give the question a predicate of its own and query that |

## Futures and promises (linearity)

| Message (abridged) | Cause | Fix |
| --- | --- | --- |
| `the write capability φ! is never used … no weakening (newf, end)` | a future is created and never bound | bind it on every path, or pass it to a `prom` parameter or a `spawn` |
| `the write capability φ! is used more than once (bind)` | bound twice, or bound after it was passed on | one use per path; after `spawn q(φ!)` only the spawned task may bind it |
| `u is not a write capability: it is not a promise variable of Π (bind)` | a receive, `wait` or `∃` reuses the name of a promise parameter, which shadows it | give the binder another name |
| `expected >, found !` at `c⟨φ!⟩` | a write capability sent as a value | it travels after a semicolon, on a channel whose type says so: `(νc:int ; prom(int), 1)` and `c⟨0 ; φ!⟩`, in KL1 `C ! (0 ; F!)` (v0.13); or send a reply channel, or spawn the task that will bind the future |

## Tasks and procedures

| Message (abridged) | Cause | Fix |
| --- | --- | --- |
| `a procedure body is a sequential process: it contains no \| (§1.6)` | `\|` inside a procedure | use `spawn` for each extra task; `\|` is for the initial process |
| `q has a − value parameter and cannot be spawned (spawn)` | spawning a procedure with outputs | return the result through a `prom(τ)` parameter or a reply channel |
| `p is a pure predicate; effectful code reaches it only through once, if or an all form` | calling a `pred` as an action | write `once p(…)`, `if p(…) then … else …`, or an `all` form |

## Channel ends, capabilities in messages and groups (v0.13)

The checker knows these forms, and `streamlog run` and `streamlog ref run` run them.

| Message (abridged) | Cause | Fix |
| --- | --- | --- |
| `` `c⁻` is a receive end, of the type rcv(int); a send takes `ch(μ)` or `snd(μ)` (send) `` | sending on a receive end (or receiving on a send end) | use the other end, or the channel `c` itself |
| `` `c` has type ch(int), expected snd(int); there is no subtyping between channel types `` | passing the channel where an end is declared | pass `c⁺` (or `c⁻`) |
| `` `x⁺`: only a channel bound by `ν` has ends (§1.3) `` | an end of a variable or of an `Ext` channel | ends are written where the channel is created; pass the end itself on |
| `the write capability φ! is used more than once after it was moved into a message (send)` | binding a promise after sending it | the receiver binds it now |
| `the received capability u is never used … (recv, end)` | a capability received with a message and dropped | bind it, pass it on or send it on, on every path; in `on`, in the then-branch |
| `the write capability φ! is used more than once after it was moved to a group (group)` | binding the outcome future of a group yourself | the group binds it; `wait` on `φ` |
| `environment channel reply carries values only` | a capability in the message type of an `Ext` channel | names never cross the boundary |

## Queries and predicates

| Message (abridged) | Cause | Fix |
| --- | --- | --- |
| `q is not a declared pure predicate (query)` | the predicate is undeclared, or it is a `proc` used in `once`/`if`/`all` | declare it with `pred` or `table`; procedures cannot be queried |
| `p takes 1 argument(s), 2 given (query)` | wrong arity | match the signature |
| `p is not GPU-eligible … it has an input parameter (gpu, §3.6)` | `tabled all`/`@gpu all` over a predicate with a `+` parameter | make every parameter `−` and select with constants in the query; or, to hand the predicate facts that change, make it a relation parameter, `+set(ρ)`, read with `member` (streamlog-bulk-queries, *Knowledge that changes*) |
| `p is not GPU-eligible … in the equation x = w(z) the term w(z) is not a variable or a constant` | a reachable clause builds or matches a constructor or a set | move term building into the template of the query; keep clauses to variables and constants |
| `` `p` is not GPU-eligible … in a clause of `p`, it computes a value with `int::add`, and its group is recursive: only predicates outside recursion create values, or the extension could be infinite (§3.6) `` | arithmetic (`X + 1`), another computing built-in or an aggregate in a predicate of a recursive group that `tabled all` or `@gpu all` evaluates | compute in a predicate outside the recursion (over the finished relation), replace the computation by a table of its pairs (`succ(X, Y)` for the values that can occur), or compute with `all` or in the process around the query |
| `` … it calls the built-in `set::insert`, which is neither a test nor a computing built-in between base types (§3.6) `` | a built-in over sets or lists in such a predicate | keep set values out of the relation: tables of base values and constants, the set as a relation argument `+set(ρ)` read with `member` |
| `ord::less is in a reserved namespace and is not a built-in: the table of §1.8 has no such name, …` | a misspelt or invented built-in | see the table in [syntax.md](syntax.md), *Built-ins* |
| `set::card has no instance at these arguments: …` | an argument of the wrong shape: a non-set where the built-in wants a set, two arguments of different types where it wants one, or a channel where it wants a value | pass arguments of one type without channels or futures, and sets where the signature has `set(α)` |
| `the input argument y of int::add is not known to be ground (query)` | a `+` argument of a built-in that nothing has bound yet | bind it first: built-ins compute forward, from inputs to outputs |
| `int::add is a built-in pure predicate; use once, if or an all form (§0)` | a built-in called as an action of a process | `once int::add(x, 1, y)`, or `if ord::lt(x, y) then … else …` |
| `t is declared by table: … cannot head a handwritten clause` | clauses for a table | declare a `pred` that calls the table |

## Type parameters, the prelude and rationals

| Message (abridged) | Cause | Fix |
| --- | --- | --- |
| `open instance: the type of nil (or {}, or the instance of len at this call) is not determined …` | a term that has many types (`nil`, `{}`, `none`) meets a type parameter of a callee and nothing else fixes it: `len(nil, n)`, `ord::eq({}, {})` | write an ascription `(nil : list(int))`, or put the term in a variable with a declared type |
| `p has no instance at these arguments: … is not name-free …` | a value with a channel, future or unrestricted parameter `α` in it at a `⋄α` position: `ord::eq` on channels, `member` over `α`, a call of a predicate whose parameter is marked | mark the parameter `⋄α` in your signature if it is only ever compared or collected, or don't compare it |
| `… an integer literal has the type int or rat and not ⋄α … a type parameter is a type of its own` | a literal where the clause has a parameter type: `one(x) :- (x = 1)` for `one : −⋄α` | inside its clause `α` is no particular type; give the predicate a closed signature |
| `p uses q(…), a member of its own recursive group, at …: no polymorphic recursion` | a recursive call or a recursive data type at a type that is not one of the user's own parameters: `grow(cons(x, nil))` for `grow : +α`, `data nest(α) = … nest(list(α))` | recurse at the same parameters (permuting them is fine); restructure nested data types |
| `the type parameter α is not in scope here` | a binder in a clause mentions a parameter that its signature does not have | use the signature's parameters, or a closed type |
| `… types here must be closed: tables, environment channels, the initial process and GPU-eligible predicates have no parameters` | `table t : −list(α)`, `Ext: out : ch(α)`, a type parameter written in `main` | write the closed type |
| `set(α) is not a type: the element type of a set must be name-free` | a set of an unrestricted parameter | use `⋄α` |
| `wrap: bag(α): the parameter ⋄α of bag is name-free, and α is not a name-free type …; mark the parameter ⋄α in this declaration as well, since the mark propagates` | a data declaration passes its unmarked parameter on to a marked one: `data wrap(α) = w(bag(α))` for `data bag(⋄α)` | `data wrap(⋄α) = w(bag(⋄α))`; a predicate that passes its parameter on to `same : +⋄α × +⋄α` needs `⋄α` the same way |
| `nil is a name of the prelude and is reserved` | declaring `list`, `option`, `pair`, `nil`, `cons`, `none`, `some` | use the prelude's declaration, or another name |
| `` `set` is a built-in type, and its name is reserved: a data type cannot have it (§1.1) `` | a data type called `set`, `ch`, `snd`, `rcv`, `fut`, `prom`, `int`, `rat` or `string` | another name for the type; a predicate, a constant or a variable may have the name |
| `` `1.0` is not a number here: a rational is written as a fraction, such as `3/2` … `` | a decimal, or in the formal syntax a number and the end of the process written together | `3/2` for the number; `1 . 0` for the end |
| `` `1then` is neither a number nor a name: put a space between the two, `1 then` (§1.1) `` | a number directly followed by a letter or `_` (`1e5`, `2x`, `1_000`) | a space before the word; numbers have no exponent, unit or separator |
| `` `007` has a leading zero: a numeral is written without, `7` `` | a padded number, in a program or an input line | `7`; keep a code such as `007` as a string |
| `` expected a row `(…)`, found …: a table without rows is declared without `rows`, and no comma follows the last row `` | `rows` with nothing after it, or a comma after the last row | drop the word, or the comma |
| `` a receive binds a variable, which stands without parentheses of its own: `c(x)` `` | `c((x))` | `c(x)` |
| `` `φ` cannot name a data type: a name that begins with a small Greek letter is a type parameter … `` | `data φ = …` | a name in Latin letters |
| `` the tuple variable `y` of an aggregate must be a variable … `` (KL1) | `count{y \| p(y)}` | `count{Y \| p(Y)}` |
| `` `row` is a reserved word (§1.1) ``, or `the name bound by new … must be a variable` | a reserved word used as a name: `row`, `rows`, `main`, `data`, `table`, `wait` and the others listed in [syntax.md](syntax.md), *Restrictions* (natural names in grid programs) | another name: `line`, `Rows` |
| `1/0 is not a literal` | a rational literal with denominator zero | `rat::make(n, d, q)` divides at run time and has no answer for `d = 0` |
| `1/2 has type rat, expected int` | a rational literal, `4/2` included, where an `int` is needed | the types stay apart: `rat::floor`, `rat::num`, or an `int` literal |

## Operators, comparisons and conditions

Messages about notation quote it as written, never the built-in calls it expands to. A
condition or query that became a generated predicate is named as such (`main_all1 is the
predicate generated for the query … of the all form`); `streamlog fmt <file> --expand`
shows it.

| Message (abridged) | Cause | Fix |
| --- | --- | --- |
| `` `n + q` mixes int and rat: … convert an int `n` to a rat `r` with `rat::of_int(n, r)` first (operators) `` | an operator between an `int` and a `rat` | convert first: `once rat::of_int(n, r)`, then `r + q` |
| `` in `a / b`, `/` divides rationals, and `a` has type int: divide integers with `div` … `` | `/` on integers | `a div b` for the floored quotient, `rat::make(a, b, q)` for the exact one |
| `` in `p div q`, `div` works on int, and `p` has type rat: divide rationals with `/` `` | `div` or `mod` on rationals | `p / q`; `rat::floor` to round |
| `` the expression `y + 1` needs its operands ground where its calls stand, … and `y` is not known to be ground there (query) `` | an operand bound later than the expression is computed: `p(y + 1, z) . (y = x)` | bind the operand first; the calls stand right before the atom or action |
| `` the operand `x` of `x == y` is not known to be ground: a comparison tests two values and binds nothing; … write the equation `x = y` (query) `` | a comparison on an unbound variable | bind it first, or use `=` if you meant to bind |
| `` in the comparison `c == d`: … which is not name-free `` | comparing channels or futures | compare values; channels have no order |
| `comparisons do not chain: a < b < c is not a test; write two atoms` | `a < b < c` | `a < b . b < c` (KL1: `A < B, B < C`) in a condition |
| `` `x / 3/4` would read as `x / (3/4)`, … `` | a division by a rational literal | `x / (3/4)` or `x / 3 / 4` |
| `an expression has no place for its calls in a set value / a table row / the template / the destination of an all form` | `{x + 1}`, `rows (1 + 1)`, `all(x + 1 : p(x))`, `x + 1 = all(…)` | compute the value first into a variable; in a template, compute it in the query (`all(y : p(x) . y = x + 1)`) |
| `` the condition `x = y` binds neither `x` nor `y` to a value; … `` | `if x = y` with both unbound: a condition leaves ground what it binds | link them with `x = y` as an action before the `if` |
| `` the condition `…` mentions the type parameter `α` only in an ascription … `` | `if p(([] : list(α)))` inside a generic clause, in a condition that becomes a generated predicate | bind a variable of that type before the `if` and use it there |
| `` p_all1 is not GPU-eligible … p_all1 is the predicate generated for the query … `` | the query of a `tabled all` or `@gpu all` builds a constructor, or uses a value of the task other than as an argument that selects rows (`X > N`, `Y = X mod N`, with `N` received before): the value would be an input. Operators on the rows themselves are fine, `div` and `mod` too | build constructors in the template; hand the value over as a relation of one row, `once set::insert(N, {}, S), A = @gpu all(X : above(S, X))` with `:- pred above(+set(int), -int).` and `above(S, X) :- member(N, S), t(X), X > N.`; or compute the rest after the form |

## Patterns, clause sets and `_`

| Message (abridged) | Cause | Fix |
| --- | --- | --- |
| `a pattern has no operators: an expression would need calls, and a clause head has no place for them` | `p(x + 1) :- …`, `p([x + 1 \| t])` | write a variable in the head and compute the value in the body |
| `` the clauses of `q` do not cover every value: no clause applies to `q(ping, _)` `` | a clause set without a clause for some value; a guarded clause, or one with a variable twice in its head, covers nothing in this check | add a clause for the value named, usually a last clause of variables |
| `` …: `host::reply` is an open type, which may get more cases later `` | a clause set over `host::reply` that has clauses for some or all of its cases and none for the rest | end with a clause that has a variable there: `q(_) :- …` |
| `` `listkit::merge` is not a public name of the module `listkit` `` | a helper of a library module, or a constructor that it keeps to itself | use the names listed in `syntax.md`, *The standard library*, or write the helper yourself |
| `` `listkit::mine` is in the namespace of the module `listkit`, which this program includes `` | a declaration in the namespace of an included module | choose a namespace of your own |
| `` `host_out` is a channel of the module `host`, and only the module uses it `` | a send or receive on the host's channels in a program | call the procedures of `host` |
| `` clause 3 of `q` can never apply: clause 1 takes every value it matches `` | a clause after one that takes all its values, compared as values (`q(2/2)` after `q(1)`) | remove it, or move it before the clause that takes its values |
| `` …; `png` in clause 1 is a variable, since no constant of that spelling is declared `` | (formal syntax) a misspelt constant in a head, which is a variable and matches everything | fix the spelling |
| `` a pattern stands only at a `+` value parameter of a procedure: parameter 2 of `q` is a promise / an output `` | a pattern at a promise or `−` parameter of a `proc` | write a variable there and bind it in the body |
| `` the last clause of `q` has a guard `` / `do not cover every value` | a guard on the last clause of a clause set | end with a clause without a guard |
| `` the clauses of `q` do not stand together `` | another declaration or clause between two clauses of one procedure | move them next to each other |
| `` a clause of the pure predicate `p` has no guard `` | `p(X) :- X > 0 \| …` for a `pred` | write the test first in the body: `p(X) :- X > 0, …` |
| `` `_` stands at the output parameter 2 of `p` … it would never be bound `` | `_` at a `−` or promise parameter | write a variable and bind it |
| `a set in a pattern is a value and has no variables` | `p({1, x}, …)` | take a variable and test the set in the body (`member`, `set::` built-ins) |
| `` clause 1 of p: the output pattern `pair(x,z)` leaves `z` unbound: an output must be ground when the body finishes (p-end) `` | a variable of an output pattern that neither the inputs nor the body ground | bind it in the body, or drop it from the pattern |
| `` clause 2 of q: the promise parameter `R` is never bound or passed on (end) `` | one clause of a clause set leaves a promise unused | bind or pass on the promise in every clause |
| `` clause heads are linear: parameter `x` occurs twice in the head of `q` (§1.6) `` | a variable twice in a head where one position is a promise, or a procedure's output | use two names and compare them in a guard |
| `` `_` is the anonymous variable and cannot be bound by `∃` or `exists` `` | `(∃_:int)`, `exists _ : int` | write a name |

`streamlog check` also **warns**, without rejecting, about a named variable that occurs
only once in its clause: `warning: X occurs only once in its clause; write _ if nothing
else needs it, or check its spelling`. Fix the spelling, or write `_` (a name starting
with `_` is not warned about either).

## Included files and the library

A message about an included file starts with its name: `shapes.kl1:4:1: …`, or
`<listkit>:…` for a module of the library.

| Message (abridged) | Cause | Fix |
| --- | --- | --- |
| `` `area` is declared in two files: in the root file at 7:1, and here `` | a name declared in two files of one program | keep one declaration; a clash with a module is reported at your declaration |
| `` a clause of `area` stands apart from its declaration, which is in `shapes.sl` `` | clauses of a predicate or procedure in a file other than its declaration's | move the clauses next to the declaration |
| `the initial process stands in the root file, and this file is included` | `main` in an included file | keep `main` in the file you run; a file to include has none |
| `cannot read the included file` | a wrong path; it is relative to the including file | fix the path |
| `` the standard library has no module `lists`; its modules are … `` | a misspelt module | `listkit`, `mapkit`, `numkit`, `textkit` or `host` |
| `` would be read relative to the file that includes it, and this text was given without a directory `` | a host read text with `load_formal`/`load_kl1` | read the program with `Program::from_file(path)` |
| `the program has no initial process` | `streamlog check` on a file meant to be included | check the file that includes it |

## Declarations and syntax

| Message (abridged) | Cause | Fix |
| --- | --- | --- |
| `the payload type ch(int) of an environment channel must be external` | an `Ext` channel carries channels or futures, or an uninhabited type | only data, sets, `int`, `rat` and `string` cross the boundary |
| `a set written in a program holds values only, and x is not one` | a variable or a name inside `{…}` | `set::insert(x, {}, s)`, or an `all` form |
| `int::add is built in: a built-in cannot be declared and cannot head a clause (§1.6)` | a declaration or clause for a built-in | choose another name |
| `int::twice is not built in, and it is in the reserved namespace int, where nothing can be declared, bound or given clauses (§1.1)` | a declaration in one of the namespaces of the built-ins (`int`, `rat`, `string`, `ord`, `set`, `list`, `option`, `pair`, `ch`, `fut`, `prom`, `std`) | choose a namespace of your own, `ints::twice`, or a plain name |
| `x::y cannot be bound: variables, type parameters, channel names and future names are never qualified names ns::name (§1.1)` | a variable, channel or future spelled with `::` | only declared symbols may be qualified; use a plain name |
| `a mailbox capacity κ must be at least 1` | `(νc:τ, 0)` | rendezvous channels do not exist; use capacity 1 |
| `the type of Y cannot be inferred from the declarations; bind it with exists Y : τ` | a KL1 implicit variable with no typed position | write `exists Y : τ` |
| `expected ., found main` | a KL1 directive without its final full stop | end every KL1 item with `.` |
| `a program has one initial process` | two `main`/`P₀` | merge them, with `\|` or `spawn` |
| `the program nests more than 10000 levels deep here (terms in terms, or actions in one sequence)` | a term literal, a type or one sequence of actions nested that deep, such as a list of 10,000 elements written as `cons(…)` | build long data at run time (a recursive predicate, or input), and split long sequences into procedures |
| `the clause has more than 10000 implicit variables` | a KL1 clause with that many variables | split the clause |
| `constructor c belongs to a data declaration that has an error` | the declaration of `c`'s data type was itself rejected, for instance for an unknown argument type | fix the error reported for the `data` declaration |

## A program written for a version before Beta

What `0.4.0` to `0.4.10` accepted and Beta does not, and `streamlog test` with it:

| Before | Now |
| --- | --- |
| `007`, `1/02` | no leading zero: `7`, `1/2`, in input lines too |
| `X > 1then` | a blank after the number: `X > 1 then` |
| `listkit::reverse_onto(Xs, Acc, L)` and other helpers of a module | only the names in *The standard library*: `listkit::reverse(Xs, R)`, then `listkit::append(R, Acc, L)` |
| a library name without its `include` | `:- include(listkit).` |
| a clause set over `host::reply` that lists its cases | a last clause that takes every further case, `tell(_) :- …`: a later version may add one |
| `% event:`, an empty or indented `% events:` line | an error of the test; a run that shows nothing is `% events: none` |

## Examples the test suite keeps honest

Each block below must be rejected with a message that contains the text after
`% expect-error:`. If the implementation changes a message, the repository's test
fails and this page is updated with it.

```kl1
% expect-error: no clause applies to `take(stop, _)`
:- data msg = item(int) | stop.
:- ext out : ch(int).
:- proc take(+msg, +int).
take(item(N), M) :- N > M | out ! N.
take(item(_), _) :- out ! 0.
main :- take(item(3), 1).
```

```sl
% expect-error: can never apply
proc q : +rat
q(1) :- 0
q(2/2) :- 0
q(_) :- 0
P₀ = q(1/2) . 0
```

```sl
% expect-error: is never used
Ext: out : ch(int)
P₀ = (νφ:int) out⟨1⟩ . 0
```

```sl
% expect-error: is not known to be ground (send)
Ext: out : ch(int)
P₀ = (∃x:int) out⟨x⟩ . 0
```

```sl
% expect-error: is a receive end
P₀ = (νc:int, 1) c⁻⟨1⟩ . 0
```

```sl
% expect-error: cannot be spawned
Ext: out : ch(int)
proc make : −int
make(y) :- (y = 7) . 0
P₀ = (∃x:int) spawn make(x) . out⟨x⟩ . 0
```

```kl1
% expect-error: `listkit::sum` is declared in two files
:- include(listkit).
:- ext out : ch(int).
:- pred listkit::sum(+list(int), -int).
listkit::sum(_, 0).
main :- once listkit::sum([1], S), out ! S.
```

```sl
% expect-error: the standard library has no module `lists`
include lists
Ext: out : ch(int)
P₀ = out⟨1⟩ . 0
```

```kl1
% expect-error: effectful code reaches it only through
:- data d = a | b.
:- ext out : ch(d).
:- pred p(-d).
p(X) :- X = a.
main :- p(X), out ! X.
```

```sl
% expect-error: it has an input parameter
data node = a | b
Ext: out : ch(set(node))
table edge : −node × −node rows (a,b)
pred succ : +node × −node
succ(x, y) :- edge(x, y) . 0
P₀ = (∃s:set(node)) (∃y:node) (s = tabled all(y : succ(a, y))) . out⟨s⟩ . 0
```

```kl1
% expect-error: cannot be inferred
:- ext out : ch(int).
main :- X = Y, out ! 1.
```

```sl
% expect-error: open instance
Ext: out : ch(int)
pred len : +list(α) × −int
len(l, n) :- (l = nil) . (n = 0) . 0
len(l, n) :- (∃h:α) (∃t:list(α)) (l = cons(h, t)) . (∃m:int) len(t, m) . int::add(m, 1, n) . 0
P₀ = (∃n:int) once len(nil, n) . out⟨n⟩ . 0
```

```sl
% expect-error: since the mark propagates
data bag(⋄α) = bag(set(⋄α))
data wrap(α) = w(bag(α))
P₀ = 0
```

```sl
% expect-error: mixes int and rat
Ext: outq : ch(rat)
P₀ = (∃n:int) (∃q:rat) (n = 1) . (q = 1/2) . outq⟨n + q⟩ . 0
```

```kl1
% expect-error: needs its operands ground
:- pred p(+int, -int).
p(X, Z) :- Z = X.
:- pred r(+int, -int).
r(X, Z) :- exists Y : int, p(Y + 1, Z), Y = X.
main :- true.
```

```kl1
% expect-error: binds neither
:- ext out : ch(int).
main :- exists X : int, exists Y : int, if X = Y then out ! 1 else out ! 0.
```

```sl
% expect-error: no instance
pred same : +⋄α × +⋄α
same(x, y) :- ord::eq(x, y) . 0
proc q : +ch(int)
q(c) :- if same(c, c) then 0 else 0
P₀ = (νc:int, 1) q(c) . 0
```
