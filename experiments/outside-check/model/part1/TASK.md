# Part 1: a checker

Write the program that decides, for a given program of the language, whether the specification **accepts or rejects** it before it runs: everything that Sections 1, 2 and 3.6 demand of a program (well-formed, stratified, well-typed, its instances determined, its bulk queries eligible), and anything that another section adds to these demands.

**You have** `../spec.md`, `../FORMAT.md`, and `cases/`: programs that the specification itself names as required cases (Section 2.6), by their numbers, without the verdict. What the verdict is the specification says.

**You write** `check.py`, in one file. `python3 check.py FILE...` prints one line for each file, in their order: the name of the file without folder and ending, a tab, `accept` or `reject`, a tab, and for a rejection the rule or paragraph that it breaks and a short reason. It must give an answer for every file, also for one that makes no sense, and take less than a second for each.

Test as you see fit, with programs of your own as well. Other programs than those in `cases/` will be used afterwards. Some are strange: they are programs that nobody would write, edited at random.
