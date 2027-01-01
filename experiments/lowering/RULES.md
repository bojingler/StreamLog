# The same specification, implemented several times

Written and sealed on 1 January 2027 before any of the implementations existed. What is changed later stands at the end, with its reason.

## The question

A compiler is trusted although it has errors, since its source has a meaning and its results can be held against that. Can an AI model that turns a formal specification into a program be seen in a similar way? It does not write the same program twice. The claim to be tested is that it reaches **the same verdicts**: that what a formal specification determines comes out of independent implementations alike, whatever they look like inside. And where they err, do they err independently, or in the same places?

## What is done

Three agents (the model Claude Opus 5.6, in fresh contexts) each get the specification v0.13.12, a description of a neutral form for programs, and the 83 required cases of Section 2.6 that can be written in it, without their verdicts. They do not get our code, our documents or each other's work. Each writes a checker that accepts or rejects programs (`TASK.md` is what they read). Our own checker, written by Claude models on the author's decisions, and tested and corrected for three weeks, is the fourth.

**The hidden programs.** 1,000 programs made by random edits of the conformance suite, of the programs in our documents and of generated ones, by seeds that are fixed in `src/main.rs`. Our checker accepts 450 of them; the other 550 are taken in turn from 209 kinds of refusal, so that rare ones are there. So the share of rejected programs says nothing about programs that people write. Their verdicts were written down before the agents began. The agents do not know how many there are or how they are made.

## What is counted

1. **Required cases**: for each implementation how many of the 83 verdicts are those of the specification.
2. **Agreement**: on how many of the 1,000 hidden programs all three new implementations say the same; for each pair how many; and for each the agreement with our checker. Only the verdict counts, not the reason.
3. **Errors.** Every program on which the four do not all agree is decided by the text of the specification, with the paragraph that decides it. If more than 150 programs are disputed, they are grouped by cause, and one of each cause is decided. What the text leaves open is counted as open and not as an error of anybody. Our own checker can be wrong, too: that would be a find.
4. **Errors together.** For each pair, and for all three, how many programs both get wrong, and how many would be expected if they erred independently with the same rates (as Knight and Leveson did in 1986).
5. **Likeness of the programs**: lines, and how much of the text two of them share. This only describes them.

## What would speak for the claim, and what against it

| Result on the hidden programs | We say |
| --- | --- |
| all three agree on 99 % or more, and no error is shared by two | supports the claim for this part of the language |
| all three agree on 95 to 99 % | supports it in part; the causes of the disagreements are named |
| less than 95 % | speaks against it |
| errors shared by two or more far beyond chance, whatever the agreement | the agreement is no evidence by itself, and we say so in the same place |

Runs are not repeated until a result pleases. An implementation that does not finish is reported as that. All of it is published with the paper: the programs, the verdicts, the notes, this page.

## What it cannot show

- All three come from one model. Agreement may come from what it has learned, and not from the specification alone. Another model would be another experiment.
- A type checker is the part of a language that a specification determines best. Nothing follows for a scheduler or for speed.
- The specification had been corrected nine times by then, and an AI model had helped to check it for consistency. It is clearer than most.
- The cases of Section 2.6 stand in the specification with their verdicts, so agreement on them only shows that the agents have read them.
- The hidden programs come from our own suite and generators, so they look where we look.
- The agents work on the computer where the project lies. They are told not to look at it; afterwards the record of every command is searched for it.

## Sealed

SHA-256 of `hidden.tsv`, our verdicts with their reasons: `6c2d6cc310fd0c85b4973c475169ac5338761a107394cb904f6b6d332cb17df6`. Of the list of the SHA-256 of all files of the set, sorted by name: `e3853830b7a8a29a43a60d2c5f1f6f337fedf7be66f04234f2cb6435298552d7`. The set is made again by `cargo run --release -p lowering -- conformance .claude/skills <folder> 1000` at this commit.

## Changed later

**1 January 2027, 13:37: two controls are added.** At that time the first of the three implementations (A) was finished, and its checksum was taken (`check.py` `b6063105ea3a7a64e2b7193800e127ab33f9f6dbe19f96cecfa2aa585da84dc8`). Nobody had run it on the hidden programs, and no result was known but its own count on the required cases.

The reason: Grynets and others (2026) found that implementers *without* a specification agreed almost as often as those with one. So agreement may come from what the model knows of such languages in general. Two more agents of the same model therefore get `TASK-CONTROL.md`: a description of the language in one paragraph, the neutral form, and the same 83 programs without their verdicts, but not the specification.

Counted for them: the required cases, the agreement with each other, with our checker and with the three others. What we will say: the specification is what makes the three agree only if the controls agree with each other and with our checker **clearly less often** than the three do. If the controls come within two percentage points of the three, the agreement of the three is no evidence for the specification, whatever its height. Since 45 % of the hidden programs are accepted, a checker that always says the same would be right in 45 or 55 % of them.
