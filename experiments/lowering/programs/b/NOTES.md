# Notes on `check.py`

Sources: `TASK.md`, `FORMAT.md`, `spec.md` (v0.13.12), `cases/`. Nothing else was used.

## How it decides

1. Declarations: names (1.1), data types, name-freeness, groups of data types (1.2, 1.9), `Ext`, tables, signatures (1.6).
2. Each clause and `P₀` by itself: the rules of 2.2 to 2.5. Every use of a constructor, set value, literal and call gets unknown types; the equations are solved by unification. An integer literal left free is read at `int`; any other unknown left is an open instance (2.7). The marks `⋄` are checked on the solved types.
3. The linear context `Π` is not split but computed: nothing can be dropped or copied, so the capabilities a process uses are determined by the process, and every binder (and the clause head) demands that its own is among them.
4. Whole program: no polymorphic recursion (on the instances found in step 2), stratification, GPU-eligibility of every predicate under `tabled all` or `@gpu all`.

The verdict does not depend on this order. The reason given is that of the first rule found broken, which need not be the one named in 2.6. A file that is not JSON, or not of the form of `FORMAT.md`, is rejected with "not a program". An absent list of declarations counts as empty; an absent `main` does not.

## Decisions where the text is open or contradicts itself

Format: paragraph; the question; **decision**; alternative.

**Names**

1. 1.1, "the symbol classes are pairwise disjoint": may a *bound* variable, channel or future be spelled like a constant, predicate or procedure? **Accepted.** Bound names are identified up to α-renaming (2.1, 1.7), and the neutral form says which class each occurrence has, so such a program is the same as one without the clash. Alternative: reject by the letter of 1.1; the remark after the table of 2.6 that `a`, `b`, `c`, `d` are constants for some cases and variables for others hints that the author thinks of the notation here. This is the decision I am least sure of.
2. 1.1: an `Ext` channel spelled like a constructor, predicate or procedure. **Rejected**: both are free, global symbols, so the disjointness applies and no renaming helps.
3. 1.1: `snd` and `rcv` are reserved type names but are missing from the reserved *namespaces*. `snd::x` may be declared by the letter. **Accepted.** Possibly an oversight, since `ch`, `fut`, `prom` and `set` are in both lists.
4. 1.1: the eight reserved words "are not constructors, predicates or procedures". **Nothing else is forbidden**: a data type, an `Ext` channel or a variable may be called `once`. Nullary constructors (constants) count as constructors.
5. 1.1: a data type and its constructor may share a name (`pair` itself does); a constructor belongs to one declaration only, so a repeated alternative is rejected.
6. 1.1 against 1.8/2.3: a call of an undeclared reserved name (`std::now`) is "ill-formed" in the preface of 2.6 and "ill-typed" in 1.8. Same verdict.

**Types and declarations**

7. 1.2, grammar of `data`: nothing says that there is at least one alternative. **An empty data type is accepted** (2.4 mentions an empty sort); it is not external. Alternative: reject.
8. 1.2: name-free asks that no `ch(·)` *occurs in* the type, so for `data ph(α) = p`, `ph(ch(int))` is **not name-free**, although no value of it holds a name.
9. 1.1/1.9: `α` and `⋄α` are two parameters. One declaration may have both, and a use of the other spelling is out of scope.
10. 1.6: a predicate or procedure without parameters is **accepted** (1.1 mentions "a call without arguments").
11. 1.6: table rows hold "constants (literals and nullary constructors)". A set value, also `{}`, is **rejected** in a row, although 1.3 says that unification treats a set value as a constant. An ascription around a constant is **accepted**: the term `(t : τ)` is the term `t` (1.3), and the neutral form writes the literal `0/2` as `(0 : rat)` (see `N70-control`). Repeated rows are harmless, `Tab` being a set.
12. 1.9 lists "three places" that need a name-free type and omits a fourth: the aggregated variable of `min` and `max` (2.4, N50). The collected type of the `all` forms needs it too, through `set(τ)`. **Both are checked.**

**Groups and stratification**

13. 1.9 lists the uses of a declaration and does not name the call in `group w q(ē)`. **It counts as a use**, like a spawned call, because 1.5 calls it "the same, in a new group". Otherwise a procedure could grow its own instance through `group`.
14. 1.6: only `pred`s are nodes, so negating or aggregating a table or built-in is never restricted.

**Typing**

15. 1.5: `k ::= c | c⁺ | c⁻ | φ | x`. An ascription in the position of a channel or future is **rejected**, because `k` is not a term position. Alternative: 1.3, "the term `(t : τ)` *is* the term `t`", would allow it.
16. 2.1: a binder that reuses a name in scope is α-renamed, not rejected. The binders *of one* receive, of one clause head and of one aggregate tuple must be distinct as written.
17. 2.5 (all): the template's type must be name-free, also when the destination is written as a set value.
18. 2.5: an unfinished capability is an error even if the place cannot be reached (N42).
19. 2.7: an unknown counts as open even if it belongs to a phantom parameter and no value depends on it: "every instance substitution … is the same".
20. 2.7: table rows are not units; the column types determine them.

**Eligibility (3.6)**

21. "Goals of the forms 5 and 7 create values" and may not occur in a recursive group. A *negated* computing built-in is of form 6, so `¬int::add(x, 1, y)` in a recursive clause is **accepted**. The paragraph on finiteness ("forms 1 to 4 and 6 only") confirms it.
22. An output of a flat predicate may have any closed type: only inputs must be relation positions. So `nos : −set(node)` is eligible (5.1 says so), and `p(x) :- (x = nil) . 0` at `−list(node)` is too, `nil` being a constant.
23. A set value is **not** a constant here (6, item 5(c)), so `{}` in a flat clause is rejected.
24. An enumeration also fits the definition of a record type. At such an element type `member(x, s)` with a variable is **accepted**, as the rule for enumerations says.
25. A built-in is neither a table nor a `pred`, so `tabled all(x : member(x, s))` is **rejected**.
26. Ascriptions are removed before flatness is judged (1.3: `Cls` is the program without them).
27. An aggregate over a test or a computing built-in is not flat ("one of 2 and 4"), although such a predicate is well-typed.
28. Every table is eligible, whatever its column types.

## Not decided here

The demands on concrete syntax (`1.0`, `1then`), and on library modules (L1 to L4), have no counterpart in the neutral form. A name of three parts and a qualified variable, parameter or channel are rejected.

## Tests

- `cases/`: 83 files, none differs from the verdict column of 2.6 (variants judged by the reasons given there): `t/cases_against_spec.py`.
- `t/spec_programs.py`: 145 programs built from the fixtures and cases of 3.8 to 3.10 and 5.1 to 5.3, read by a small translator from the notation (`t/notation.py`); all get the verdict the text implies.
- `t/own.py`: 218 programs (the 145 are not among them), with the cases of 2.6 that `cases/` lacks and one program or more for most decisions above. The expected verdicts are mine, so they test the program against my reading, not the reading.
- `t/fuzz.py`: 50,000 grammatical mutations of the cases; every answer came from a rule, none from the catch-all for malformed input. This shows robustness, not correct verdicts.
- `t/stress.py`: 20,000 actions in a row, 5,000 nested constructors, 20,000 rows, types of exponential size; 0.1 s at most.
