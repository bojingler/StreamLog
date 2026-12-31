# Programs written for Soufflé

[Soufflé](https://souffle-lang.github.io) is a Datalog engine that many program analyses are written for. [`tools/from-souffle.py`](../../tools/from-souffle.py)
translates such a program, with its fact files, into a StreamLog program, so that you can try your rules here without writing them again. It needs Python 3.8 and nothing else.

```text
python3 tools/from-souffle.py reach.dl --facts facts --out reach
```

It writes `reach/reach.kl1`, a table for each relation that the program reads, and prints the command that runs it. The command writes a tab-separated file for each `.output`,
as Soufflé does, with the rows in StreamLog's own order. With `--sizes` the program prints the number of rows of these relations instead.

A relation becomes a predicate and a rule a clause, with names as near as the two languages allow:

```text
.decl edge(x: symbol, y: symbol)
.input edge
.decl path(x: symbol, y: symbol)
.output path
path(x, y) :- edge(x, y).
path(x, y) :- path(x, z), edge(z, y).
```

```text
:- table edge(-string, -string) from "edge.tsv".
:- pred path(-string, -string).
path(X, Y) :- edge(X, Y).
path(X, Y) :- path(X, Z), edge(Z, Y).
```

From there it is a StreamLog program like any other: `streamlog explain` says why a row is there, `streamlog plan` how it is computed, and a task can ask the rules and act on the answers.
[Which form is fast](../performance/choosing-a-form.md) helps if a rule is slow.

## What it translates

- Numbers (`number`, `unsigned`) and symbols, and types made from them.
- Rules with several heads, with `;` and with parentheses; negation; comparisons; `_`.
- `+ - * / %`, `cat`, `strlen`, `to_number`, `to_string`, and `min` and `max` of two values.
- `count`, `sum`, `min` and `max` over a body, also an empty one.
- `.input` and `.output` of files, with a delimiter and a file name, and `.printsize`.

Conditions may stand in any order in Soufflé. Here a comparison or a negated atom needs values that are known, so the translator moves it behind the atoms that bind them.

## What it refuses

It writes nothing and names the line for anything else. Some of it StreamLog does not have: floating-point numbers, components, choice domains, subsumption, functors of your own, and
**values computed inside a recursion**, such as the length of a path that grows with each step (specification, §3.6). Some of it StreamLog could express, and the translator cannot yet: records, algebraic types, relations declared
`eqrel`, `match` and `contains`. Run the C preprocessor over a program with `#define` or `#include` first (`cpp -P`).

Two things differ without a refusal. Numbers have no size limit here, while Soufflé's wrap around at 32 or 64 bits. And `/` and `%` round down here and towards zero there, which matters if one operand is negative; the program says so in a comment at its top.

## How well it does

Soufflé's repository has test programs with the results that they must give. Of those of version 2.5 we ran the 149 in `tests/evaluation` and the 117 in `tests/example`:

| | `evaluation` | `example` |
| --- | ---: | ---: |
| the same results | 54 | 55 |
| only sizes, not compared | 2 | 0 |
| not finished in 40 seconds | 1 | 0 |
| refused | 92 | 60 |
| fact files not in the repository | 0 | 2 |
| **another result** | **0** | **0** |

The one that did not finish asks for a single pair of a relation with hundreds of millions of rows. Soufflé computes only what the question needs there (*magic sets*); StreamLog does so for predicates that take a set as an argument.

How fast the two are is measured in [`public-data/souffle`](../../public-data/souffle/README.md).
