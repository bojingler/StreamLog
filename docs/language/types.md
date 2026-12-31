# Types and values

Every variable has a type, and the checker finds it: only the parameters of predicates and procedures, tables, channels and data types are written with types. This page lists what there is; the rules are §1.2 and §2 of the
[specification](../../spec/foundation_specification.md).

| Type | Its values | |
| --- | --- | --- |
| `int` | all integers, exact and without a limit | `-3`, `0`, `12` |
| `rat` | all rational numbers, exact; the integers are among them | `1/2`; `4/2` is `2` |
| `string` | texts in Unicode | `"harbour"` |
| a data type | what its constructors build | `add(5)`, `get` |
| `list(T)`, `option(T)`, `pair(A, B)` | data types that every program has | `[1, 2]`, `some(3)`, `pair("a", 1)` |
| `set(T)` | finite sets, without order and repetition | `{2, 1, 2}` is `{1, 2}` |
| `ch(T)`, `snd(T)`, `rcv(T)` | a channel, its send end, its receive end | `C`, `C⁺`, `C⁻` |
| `fut(T)` | a result that is there or still to come | `A` |

There are no floating-point numbers. The right to give a future its value, `prom(T)`, is not a value: it can be handed on, but not kept in a structure or a set ([modes.md](modes.md)).

## Data types

```kl1
% events: out!7 ✓
:- data tree('a) = leaf | node(tree('a), 'a, tree('a)).
:- ext out : ch(int).

:- pred total(+tree(int), -int).
total(leaf, 0).
total(node(L, V, R), S) :- total(L, A), total(R, B), S = A + V + B.

main :- once total(node(node(leaf, 1, leaf), 2, node(leaf, 4, leaf)), S), out ! S.
```

`tree('a)` has a **type parameter**: the declaration is checked once and used with any type for `'a`. Predicates and procedures may have type parameters, too. One written `''a` stands for name-free types only (below). Which instance is meant must follow from the
clause; where nothing says it, as for an empty list that is only counted, it is written: `([] : list(int))`.

A clause takes a value apart by a **pattern**, as `node(L, V, R)` does above. For a procedure the front end proves that its clauses cover every value and that each of them can apply ([syntax.md](syntax.md#patterns-and-clause-sets)).

## One order for everything

All values without a channel or future in them stand in one fixed order, the **canonical order**: numbers by size, strings by their characters, data by the order in which the constructors are declared, then by their arguments, sets by
their elements. `<` and `=<` compare by it, `min` and `max` choose by it, a set is written in it, and a search goes through a table in it. So a program shows the same on every machine.

A type is **name-free** if no channel and no future can occur in its values. Only such values can be compared and put into a set, since a channel has no place in the order.

## What may leave the program

The channels of the environment (`ext`) carry **external** types: numbers, strings, and data and sets of them. A channel, an end or a future never leaves a program and never comes in from outside. How the values are written, as text or JSON, is in
[host-protocol.md](../reference/host-protocol.md#values).

## What the checker makes sure of, and what not

A program that `streamlog check` accepts never sends a number where a string is expected, never uses a value that is not there yet, never keeps a promise twice and never forgets one. That is Theorem 1 of the specification, proved in Lean for the language; that the
checker in Rust follows the rules is tested.

It does not find everything: a program can still fail (`once` without an answer, a division by zero), run for ever, or end in a deadlock. For these there are tests and the exploration of all orders ([testing.md](../reference/testing.md)).
