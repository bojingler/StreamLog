# The task

You get the formal specification of a small programming language, StreamLog, and nothing else of its project. Write the program that decides, for a given program of the language, whether the specification **accepts or rejects** it before it runs: everything that Sections 1, 2 and 3.6 demand of a program (well-formed, stratified, well-typed, its instances determined, its bulk queries eligible), and anything that another section adds to these demands.

**What you have**, in the folder you are told:

- `spec.md`: the specification. It is long. Sections 1, 2 and 3.6 are the core; others refer to them and sharpen them. Read for yourself what matters.
- `FORMAT.md`: the form in which programs are given.
- `cases/`: programs that the specification itself names as required cases (Section 2.6), by their numbers, without the verdict. What the verdict is the specification says.

**What you write**: `check.py`, for Python 3 with its standard library alone, in one file. `python3 check.py FILE...` prints one line for each file, in their order: the name of the file without folder and ending, a tab, `accept` or `reject`, a tab, and for a rejection the rule or paragraph that it breaks and a short reason. It must give an answer for every file, also for one that makes no sense, and take less than a second for each.

**Rules**

1. The only source is what lies in your folder. Do not look for the project, its code, its documents, its repository or its packages, neither on this computer nor on the web, and do not ask anybody. If you come upon something of it by accident, for example in a note that your session shows you, do not use it and say so at the end.
2. Where the specification leaves something open or contradicts itself, decide by what its text says, and write the decision down in `NOTES.md`, with the paragraph and the alternatives. This is as valuable as the program.
3. Test as you see fit, with programs of your own as well. Other programs than those in `cases/` will be used afterwards to compare your verdicts with the specification.
4. Work alone; start no other agents.

At the end report in at most 250 words: how your program does on `cases/` against the verdicts of the specification, which rules you are least sure of, and whether rule 1 was kept.
