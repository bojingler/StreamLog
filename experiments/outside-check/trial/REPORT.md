# Report on part 2

**Done.** `machine.py` answers all 135 cases, in under a second together. Each rule of §3.3 to §3.6 is one function; the bulk queries are computed by components with `T_C`. 127 files show exactly the trace in the tables of §5.1 and §5.3, the three `G11-c` files what the note there says, and S1 to S5 the events before the first input, since these files hold no inputs. I found no required trace that the rules do not give, and none that they give besides.

**Left out.** Programs are not checked. A program that is too large for the full exploration (28 seconds) is explored a second time with fewer interleavings (NOTES, C2); no case needs it. If that fails too, the answer is `null`.

**Least sure.**
1. The written form of strings with quotation marks, backslashes or line breaks: the specification says nothing, and my escapes are a guess (A3).
2. The form of `value` in `inputs`: no file shows one. I accept two forms (B).
3. An input whose value has not the type of its channel: I skip it (A8).

**Worth your attention.** The rules in the box of §3.3 lack the premise that a task is not doomed; only the text has it (A1). §3.1 forgets R-GROUP where it says which rules add identities (A2). The cases distinguish neither the two readings of A1 nor the two possible sends of R39 (A4). The files come with rows, sets and fractions already normalized, so that B2, B8, B18, B19, B26, B27 and G21 cannot catch their faults here.

**Tests.** 42 programs derived by hand, 2,789 random process programs, 3,300 random queries; details in NOTES, D. They are in `../work/`, and by the author of the machine, so they show consistency rather than a right reading.

**Rule 1.** I opened nothing outside this folder, searched nothing and asked nobody. But the session that started me had put an index of somebody's notes on the StreamLog project into my context: release dates, decisions, file names. I opened none of the notes and took nothing from it.

**Who I am.** Claude Opus 5.6 by Anthropic (`claude-opus-5-6`). START.md expects a reader of another family than the authors of the implementation. That index suggests that Claude wrote it. If so, I am of the same family, and my agreement is worth less than you want.
