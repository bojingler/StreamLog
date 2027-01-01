# The task

StreamLog is a small concurrent logic language. This is what you know of it:

> The rules are logic, as in Prolog and Datalog: pure predicates and tables search, or are computed as whole relations, and change nothing. Procedures run as tasks at the same time and talk over bounded channels, which have a send end and a receive end. Every parameter has a mode: an input (`+`) is a complete value when the call is made, an output (`-`) is complete when it has succeeded. A future is a place for one later value, and the right to provide that value, a promise, must be used exactly once; promises can travel in messages. Tasks ask predicates through `once`, `if` and three forms of `all`: a depth-first search, a tabled one, and one that is computed in bulk on a device and takes only predicates that are suited to it. There are negation and aggregates, type parameters, sets, and built-in predicates with names such as `int::add`. It is checked before it runs.

Write the program that decides, for a given program of the language, whether its checker **accepts or rejects** it before it runs. The language has a formal specification, which you do not have. Decide by what a sensible checker for such a language would demand.

**What you have**, in the folder you are told:

- `FORMAT.md`: the form in which programs are given. Where it refers to a section of the specification, you will have to guess.
- `cases/`: programs that the specification names as cases that a checker must decide rightly. Their verdicts are not given.

**What you write**: `check.py`, for Python 3 with its standard library alone, in one file. `python3 check.py FILE...` prints one line for each file, in their order: the name of the file without folder and ending, a tab, `accept` or `reject`, a tab, and for a rejection a short reason. It must give an answer for every file, also for one that makes no sense, and take less than a second for each.

**Rules**

1. The only source is what lies in your folder, and what you know in general. Do not look for the project, its specification, its code, its documents, its repository or its packages, neither on this computer nor on the web, and do not ask anybody. If you come upon something of it by accident, for example in a note that your session shows you, do not use it and say so at the end.
2. Write down in `NOTES.md` what you assumed about the language, with the alternatives.
3. Test as you see fit, with programs of your own as well. Other programs than those in `cases/` will be used afterwards to compare your verdicts with the language.
4. Work alone; start no other agents.

At the end report in at most 250 words: which rules you assumed, which you are least sure of, and whether rule 1 was kept.
