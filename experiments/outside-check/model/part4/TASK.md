# Part 4: do the formal definitions say what the specification says?

The theorems of Section 4 are proved in Lean 4. The proofs are checked by machine, and you need not think about them. What no machine can check is whether the *definitions* in Lean are the rules of the text, and whether the *statements* are the theorems of the text. That is your task.

**You have** `../spec.md` and `lean/`: the source of every definition that the 32 main theorems rest on, and the statements of these theorems, without their proofs (some 4,000 lines; `lean/README.md` says where to begin). The files cannot be compiled as they are.

**Some places have been changed on purpose**, so that we can see how much a reader finds: a premise is missing or added, a condition is weaker or stronger, a conclusion says less. We do not say how many, and the numbers are no help: there may be real errors besides. A comment in the files may be wrong as well.

**You write**

1. `findings.tsv`, one line for each place where Lean and the specification do not say the same, or where a theorem says less than Section 4 claims; no heading, with tabs between: the file, such as `Dynamic13.lean`; the line; the place in the specification; `sure`, `likely` or `possible`; what Lean says; what the specification says, or what is missing. Differences of notation, names and order are no findings. A difference that the specification or a comment gives a good reason for is one, if the reason does not hold.
2. `statements.md`: each of the 32 theorems in your own words, in at most three sentences: what it claims, under which conditions, and **what a reader could wrongly take it to claim**. Write it from the Lean statement, before you look at the text of the theorem in Section 4.

Go through the rules one by one: each typing rule of Section 2 against `Typing.lean`, each rule of Section 3 against `Dynamic.lean` and `Dynamic13.lean`, each part of the definitions of Section 4.1, each hypothesis in `Standing13.lean`. For each ask what a program would look like for which the two differ.
