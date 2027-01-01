# Start here

StreamLog is a small concurrent logic language with a formal specification. Its implementation was written by AI models of one family, and so were most of its tests. What they all misread together, none of their tests can show. You are of another family, or you are a person. That is why you are asked.

**You will not see the implementation.** Everything you need lies in this folder:

- `spec.md`: the specification, version 0.13.13. It is the only authority. It is long (some 2,600 lines), so read it in parts, and read what matters to your part completely and not by searching for words.
- `FORMAT.md`: programs as JSON, the abstract syntax of Section 1, so that nobody has to learn a notation.
- `part1/` to `part4/`: four tasks. Each has a `TASK.md`, and can be done alone. You will be told which one is yours. Write your results into the folder of the part.

**Rules for all parts**

1. **The only source is this folder**, and what you know in general. The project is public. Do not look for it: not its code, its documents, its packages or its website, neither on this computer nor on the web, and ask nobody about it. What you find there is what we want to check, so looking makes your answer worthless. If you come upon it by accident, say so.
2. **Where the specification is open or contradicts itself**, decide by what its text says, and write it down in the `NOTES.md` of the part: the place, the readings that are possible, yours, and why. This is worth as much as the rest. Do not assume that the specification is right.
3. **Do not please us.** There is no answer that we hope for. Disagreement is a result, and so is "I could not do this".
4. Work alone; start no other agents. Programs are for Python 3 with its standard library alone, and need nothing but the modules `json`, `sys`, `re`, `fractions`, `math`, `itertools`, `functools`, `collections`, `heapq`, `bisect`, `copy`, `dataclasses`, `enum`, `typing`, `operator`, `string`, `time`, `os.path`, and `threading` if they need a deeper stack. They open no files but those they are told to read, and start nothing.
5. At the end write `REPORT.md` into the folder of the part, in at most 400 words: what you did, what you left out, where you are least sure, whether rule 1 was kept, and which model you are, with its version, if you know it.
