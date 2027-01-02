# Which check stands behind which sentence

The specification says what an implementation must do. This table says, for each of its sentences, **what would fail if an implementation did otherwise**, and where nothing would.

| File | What it holds |
| --- | --- |
| `units.py`, `units.tsv` | the normative sections (§1, §2 without the cases of §2.6, §3 without its examples, §4.4, §5) cut into 1,193 numbered units: each sentence, each rule, each row of a table |
| `table.tsv` | for each unit what kind of demand it makes, how well it is held, by which checks, and what would go unnoticed |
| `programs/` | small programs for units that nothing held when the table was first made. Each names its unit, and what must happen |

## How it stands

| A demand on | direct | partly | compared | none |
| --- | ---: | ---: | ---: | ---: |
| programs | 183 | 75 | 0 | 0 |
| runs | 250 | 33 | 9 | 0 |
| the implementation | 35 | 23 | 2 | 6 |
| mathematics | 50 | 21 | 0 | 21 |

485 further units are definitions, notation, motives and examples that demand nothing beyond what other units say.

- **direct**: a check fixes what the unit says, and would fail if an implementation did otherwise.
- **partly**: it does so for a part of it, or for one case of several.
- **compared**: nothing fixes it, but random programs compare two of our machines that could differ there. This does not help if both read the unit wrongly.
- **none**: nothing would fail. Among the demands on the implementation these are mostly rules for later versions of the library, which no program can test. Mathematical claims are held by the proofs,
  and some remarks are not proven.

## How it was made

On 1 January 2027 two AI agents who got the specification and all tests, but not the program, judged every unit apart from each other. They named a common check in 496 of 532 cases where both named one, and agreed
on the strength in 89 % of the units that both took for demands (by chance it would be 58 %). Where they differ, the weaker judgement stands here. **No person has judged it yet**, and both readers are of the family of models that wrote
the program and the tests.

For 29 units at least one of them found no check at all, apart from mathematical claims. Nearly all were about what the type checker must refuse. A program was written for each that a program can reach, and the implementation did the right thing in all of them.

**The table was tested.** From the entries that are *direct* and about programs or runs, 14 were drawn by chance, and for 12 of them the program was broken so that it violated the unit. In 10 cases a check that the table names failed. In the other two (1.4:010 and 2.4:016) another rule still refused the
same programs, rightly, so the language was not violated.

## What it does not show

That a check exists does not mean that it is strong, and that a unit is held does not mean that it was understood. Where the program and its tests share a mistake, the table says *direct*. Against this there are
[readers who do not know the program](../../docs/verification/README.md#errors-that-code-and-tests-share), and the [package for a check by another model](../../experiments/outside-check/owner/README.md).

## When the specification changes

`cargo test -p streamlog --test coverage` fails then. `python3 -I conformance/coverage/units.py` cuts the text anew. Each unit has a fingerprint, and an entry of the table that was made for another text is an error
until somebody has judged the unit again. The same test fails if a check that the table names is gone, if a rule of execution is used by no case any more, or if the numbers above are wrong.
