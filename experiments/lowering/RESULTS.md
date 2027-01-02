# Results

1 January 2027. The rules are in [RULES.md](RULES.md); they were sealed before the first implementation existed, and the controls were added before any result was looked at. The set of programs is made again at commit `d448b00`, the one that sealed the rules; with a later state of the conformance suite it is another one. The five programs and the notes of their writers are in `programs/`, as they were handed in.

| Program | Specification | Lines | Time | SHA-256 of `check.py` |
| --- | --- | ---: | ---: | --- |
| A | yes | 1,536 | 14 min | `b6063105ea3a7a64…` |
| B | yes | 1,342 | 15 min | `64d93f38a1ec7e4c…` |
| C | yes | 1,542 | 14 min | `4bc8c6757785bd07…` |
| D (control) | no | 1,188 | 8 min | `55b704460f363bcc…` |
| E (control) | no | 1,270 | 9 min | `18ae3a4558ea749e…` |

Any two of A, B and C have 81 to 107 lines in common (of 935 to 1,131 different lines longer than twelve characters, comments left out).

## By the rules fixed in advance

- **Required cases**: A, B, C 83 of 83; D and E 82 of 83, both wrong at the same one (`N55-both`).
- **Hidden programs**: A, B, C and our checker give the same verdict on **1,000 of 1,000**. So there was nothing to decide by the text, and no error of one or of several was seen.
- **Controls**: D agrees with the others on 891, E on 971, D and E with each other on 900. **Both are wrong on 19; with these rates 3.2 would be expected by chance.**

By the table in RULES.md this *supports the claim for this part of the language*. The controls are clearly below the three, E by 2.9 percentage points only.

## What was tried afterwards, to refute it

A perfect result may mean that the test was too easy. None of the following was fixed in advance.

**More programs** of the same kind from four other ranges of seeds: 29,028 (with the hidden ones 25,922 different programs). A, B, C and our checker agree on **all of them**. D is right in 80.6 %, E in 90.5 %. Both are wrong on 2,379; by chance 532 would be expected.

**Programs changed in the neutral form itself** (`mutate.py`), so that they hold what our front ends would not write: 24,000. Our side is here the front end and the checker together, on the program written out and read again.

| | Programs |
| --- | ---: |
| all four agree | 23,722 |
| A, B, C differ among themselves | 26 |
| A, B, C agree, and our front end refuses what they accept | 242 |
| artifacts of our writing and reading (a type left out by the printer) | 10 |

The causes:

| Cause | Programs | By the text |
| --- | ---: | --- |
| a channel written with an ascription, `(c : τ)!…`: A accepts, B, C and ours refuse | 17 | open: §1.5 allows a name or a variable there, §1.3 an ascription "wherever a term may" stand |
| a channel of `Ext` called `member`: B accepts, A, C and ours refuse | 9 | **an error of B**: the classes of names are disjoint (§1.1), and `member` is a predicate |
| a constant with an ascription in the row of a table: ours refuses | 91 | open: rows hold constants (§1.6); all three point to §1.3 |
| a data type without constructors: ours refuses | 93 | open: the grammar of §1.2 gives no lower bound |
| one of the eight reserved words as the name of a channel: ours refuses | 39 | by the letter of §1.1 allowed: the words "are not constructors, predicates or procedures" |
| such a word as the name of a data type: ours refuses | 19 | the same |

So our front end refuses four things that the text allows or leaves open. No accepted program is concerned. (On 2 January 2027 the author decided all four in v0.13.15, each as our front end has it.)

**Sixteen programs for the points at which A, B and C had called themselves least sure** (`probes/`): all four give the same verdict, and the one that had been written down before.

## What it found in the specification

- **§1.9, *No polymorphic recursion*: the list of uses leaves out the call in `group w q(ē)`.** By the letter a procedure could call itself at ever larger types through `group`, and Lemma 10(c), finitely many instances, would be false. A, B, C and our checker all count it as a use. All three reported the gap. It is erratum E10 (`spec/ERRATA.md`), corrected by the author in v0.13.13 on the same day; the three checkers and ours agree on the new case N71 and on its control.
- Appendix C, *Operator notation*, still says that a `+` parameter makes a predicate ineligible, which §3.6 has allowed for relations since v0.12. Appendix C is not normative.

## Rule 1

The record of every command of the five agents was searched (`programs/` has what they wrote). None read anything outside of its folder, and none used the web. But their sessions showed each of them, unasked, an index of the project's notes, with a few phrases about the language. All five reported it. That may have helped the controls, too.

## What it does not show

What stands in RULES.md holds. Above all: one model, one part of the language, programs from our own generators. Where all four agree they may all be wrong; our checker was written by models of the same family. What the experiment does show is that the agreement does not come from that alone, since the controls are of the same model and did not reach it.
