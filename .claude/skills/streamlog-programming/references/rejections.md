# Why `streamlog check` rejects a program, and what to do

A rejected program makes the tool exit with status 65. Parse errors are reported as
`file:line:col: message`, type errors as `file: <where>: message (rule)`. `<where>` is
`main`, `clause of q` for a procedure, or `clause n of p` for a pure predicate. The rule in
parentheses is the typing rule of the specification that failed (`send`, `bind`, `spawn`,
`end`, `p-end`, `query`, `gpu`, …).

## Contents

- Groundness and modes
- Futures and promises (linearity)
- Tasks and procedures
- Queries and predicates
- Type parameters, the prelude and rationals
- Operators, comparisons and conditions
- Declarations and syntax
- Examples the test suite keeps honest

## Groundness and modes

| Message (abridged) | Cause | Fix |
| --- | --- | --- |
| `the message x is not known to be ground (send)` | sending a variable nothing has bound | bind it first: receive it, `wait` for it, get it from `once`, or unify it with a ground term |
| `y must be ground when the body finishes and is not known to be (end)` | a `−` parameter of a procedure is never bound | bind every output on every path, including both branches of each `if` |
| `w must be ground when the body finishes … (p-end)` | in a pure clause, an output or an `∃` variable is left unbound, or only equated with other unbound variables | every local of a pure clause must end up ground; drop unused locals |
| `the input argument x of p is not known to be ground (query)` | a `+` argument of a query is unbound | ground it before the query, or make the parameter `−` |
| `argument 1 of q, x, is not known to be ground (spawn)` | a spawned call gets an unbound value | spawns take ground values only |

The analysis does not track aliasing: after `X = Y` with both unbound, binding `Y` later
does not make `X` known to be ground. Unify with the ground term directly.

## Futures and promises (linearity)

| Message (abridged) | Cause | Fix |
| --- | --- | --- |
| `the write capability φ! is never used … no weakening (newf, end)` | a future is created and never bound | bind it on every path, or pass it to a `prom` parameter or a `spawn` |
| `the write capability φ! is used more than once (bind)` | bound twice, or bound after it was passed on | one use per path; after `spawn q(φ!)` only the spawned task may bind it |
| `u is not a write capability: it is not a promise variable of Π (bind)` | a receive, `wait` or `∃` reuses the name of a promise parameter, which shadows it | give the binder another name |
| `expected >, found !` at `c⟨φ!⟩` | trying to send a write capability | send a reply channel instead, or spawn the task that will bind the future |

## Tasks and procedures

| Message (abridged) | Cause | Fix |
| --- | --- | --- |
| `a procedure body is a sequential process: it contains no \| (§1.6)` | `\|` inside a procedure | use `spawn` for each extra task; `\|` is for the initial process |
| `q has a − value parameter and cannot be spawned (spawn)` | spawning a procedure with outputs | return the result through a `prom(τ)` parameter or a reply channel |
| `p is a pure predicate; effectful code reaches it only through once, if or an all form` | calling a `pred` as an action | write `once p(…)`, `if p(…) then … else …`, or an `all` form |

## Queries and predicates

| Message (abridged) | Cause | Fix |
| --- | --- | --- |
| `q is not a declared pure predicate (query)` | the predicate is undeclared, or it is a `proc` used in `once`/`if`/`all` | declare it with `pred` or `table`; procedures cannot be queried |
| `p takes 1 argument(s), 2 given (query)` | wrong arity | match the signature |
| `p is not GPU-eligible … it has an input parameter (gpu, §3.6)` | `tabled all`/`@gpu all` over a predicate with a `+` parameter | make every parameter `−` and select with constants in the query |
| `p is not GPU-eligible … the equation x = w(z) is not function-free` | a reachable clause builds or matches a constructor or a set | move term building into the template of the query; keep clauses to variables and constants |
| `p is not GPU-eligible … it calls the built-in int::add, which has an output; of the built-ins only tests may occur (§3.6)` | arithmetic, `member` or another built-in with an output in a predicate that `tabled all` or `@gpu all` evaluates | keep only the `ord::` tests there; compute with `all` or in the process around the query |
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
| `a clause head has variables only, so an expression has no place for its calls there` | `p(x + 1) :- …` | write `p(y)` and compute in the body |
| `` the condition `x = y` binds neither `x` nor `y` to a value; … `` | `if x = y` with both unbound: a condition leaves ground what it binds | link them with `x = y` as an action before the `if` |
| `` the condition `…` mentions the type parameter `α` only in an ascription … `` | `if p(([] : list(α)))` inside a generic clause, in a condition that becomes a generated predicate | bind a variable of that type before the `if` and use it there |
| `` p_all1 is not GPU-eligible … p_all1 is the predicate generated for the query … `` | a `tabled all` or `@gpu all` query with `/`, `div` or `mod` in it, or with an input the predicate needs | keep only `+ - *` on values bound before the form and comparisons in such a query; compute the rest after |

## Declarations and syntax

| Message (abridged) | Cause | Fix |
| --- | --- | --- |
| `the payload type ch(int) of an environment channel must be external` | an `Ext` channel carries channels or futures, or an uninhabited type | only data, sets, `int`, `string` cross the boundary |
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

## Examples the test suite keeps honest

Each block below must be rejected with a message that contains the text after
`% expect-error:`. If the implementation changes a message, the repository's test
fails and this page is updated with it.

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
% expect-error: cannot be spawned
Ext: out : ch(int)
proc make : −int
make(y) :- (y = 7) . 0
P₀ = (∃x:int) spawn make(x) . out⟨x⟩ . 0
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
