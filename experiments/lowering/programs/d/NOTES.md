# Assumptions of `check.py`

Sources: `TASK.md`, `FORMAT.md`, the programs in `cases/` (without verdicts) and general knowledge of logic languages, linear types and Datalog. Where a case and its variants allow only one sensible reading, the case is named. **(unsure)** marks guesses that could well be otherwise.

## Names and declarations

- Predicates, tables, procedures and built-ins share one set of names, each declared once. Data types are another set, constructors a third (N38: type and constructor `bag`). Alternative: procedures apart from predicates.
- Qualified names (`lists::len`) are ordinary names (N40). The name spaces `int rat string set ord std` belong to the language, and a program declares nothing in them. Alternative: only an exact collision is an error.
- A word of the notation such as `fut` may name a predicate (N69).
- Prelude: `list` (`nil`, `cons`), `pair`, `std::outcome` (`std::done`; any other `std::` constructor is taken to belong to it), `member(-α, +set α)`, and built-ins whose inputs come first and whose result is last.
- A built-in of a reserved name space that the program does not know is let through, with its first argument complete. Alternative: reject.
- Every type, constructor, predicate, variable and name used must exist, with the right number of arguments. Parameters of a clause differ from each other.

## Types

- Equality of types only, no subtyping. A whole channel does not pass as its send end; the end must be taken (N67, N67-end). **(unsure)** Alternative: `ch ≤ snd, rcv`. One may send and receive on a whole channel (N59-one-name).
- An integer literal is an `int` or a `rat`, as its context demands, and `int` without one (N32, N31-integral, N70-control). A rational literal is a `rat` only. Variables are never converted.
- Every type within one goal must be determined by that goal (N19, N22 reject; N20 with an ascription accept). Alternative: default to anything.
- Name-free: no channel, end or future inside, also not through a data type. Needed for the elements of sets, all `ord::` predicates, tuples of aggregates, name-free parameters, columns of tables and the payload of external channels (the last two are guesses). Plain unification needs no name-free type.
- Type parameters come from the signature or the data declaration; none in tables, `ext` and `main` (N30, N35). Within a definition they are opaque (N37).
- Polymorphic recursion is allowed as long as the set of instances stays finite: a cycle in which a parameter grows is rejected (N23, N24), a swap of parameters is accepted (N25). **(unsure)** Alternative: every recursion must be uniform; then N25 is rejected.

## Modes

- Strictly from left to right (N43 against N44). Inputs are complete at the call, outputs may be any term and are complete after it, and every output parameter is complete at the end of each clause and each branch.
- Equations pass completeness on in both directions, also later: `z = cons(h, r), app(t, y, r)` completes `z`. Alternative: one side must be complete at once.
- `not` needs all arguments complete. An aggregate needs all variables complete apart from its tuple, which the query has to bind (N47, N49).
- Elements of a set literal are complete where it stands.
- `once` binds its variables afterwards, `if` binds them in the first branch. Alternative: `if` takes complete queries only.
- `all` binds its destination alone; other open variables of the query are local to it. The query must bind the template.
- Values that are sent or given to a future are complete.
- The branches of a `par` do not see each other's bindings; at the end both count. Alternative: a branch must not bind outer variables.

## Promises

- Exactly once on every path: not twice, not never, the same in both branches of `if` and `on`, in one side only of `par`. `new future` makes one, `receive` and `on` bind those of the message (the second branch of `on` has none).
- Sending a promise, passing it to `call`, `spawn` or `group`, and using it as the outcome of a `group` consume it (N60, N64).
- A promise is no value and no parameter of a predicate.
- `spawn` and `group` take procedures without outputs only (N07, N12); results come back through futures. **(unsure)** Alternative: allowed with an open variable that never becomes complete.
- The capacity of a channel is at least 1. **(unsure)** for 0.

## Negation and aggregates

- No predicate may depend on itself through `not` or an aggregate, checked for the whole program (N45, N45-win, N46). Alternative: well-founded semantics.
- `count` gives an `int`; `sum` needs `int` or `rat`; `min` and `max` any name-free type. With a tuple of several variables the first is taken, or another one if only that fits the destination.

## `tabled all` and `@gpu all`

The same conditions for both, for the predicate and all it reaches. `all` has none.

- No values computed by built-ins and no terms built in a clause that calls its own recursion (N52 reject). Outside of a recursion both are fine (N18, N53 accept). **(unsure)** The variants of N18 read as controls of a rejected case, but N52 as a case of its own makes sense only if arithmetic without recursion is allowed, and N53 has the same shape as N18. Alternative: no arithmetic at all; then N18 and N53 are rejected.
- Range restriction: each variable of a clause is bound by a relation, or computed from such variables, in any order. Inputs do not count as bound. **(unsure)** Alternative: they do, as in the other modes.
- An input of a set type is a relation: it may stand as the second argument of `member` or be passed on to such an input, and is no value otherwise (N54 accept, N55 reject). `member(p, e)` with a variable for the whole element is accepted (N55-both). **(unsure)** in both N55 and N55-both.
- No names in the columns.

## Anything else

Whatever has not the form of `FORMAT.md` is rejected as malformed. Missing lists (`data`, `ext`, …) count as empty; a missing `main` is an error.
