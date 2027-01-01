# Notes on `check.py`

## How the program decides

1. Names and declarations: §1.1, §1.2, §1.6, §1.9 (classes of symbols, types, recursive groups of data types, name-free and external types, rows, exactly one clause for a procedure).
2. Stratification (§1.6) on the groups of the dependency graph.
3. Each clause and `P₀` as a unit of its own (§2.7). Instances are open types that equations between types close; an integer literal is an open type that can only be `int` or `rat`, and is read at `int` if nothing forces `rat`. Groundness, obligations and the linear context are followed along the text as the rules of §2.4 and §2.5 say. At the end of a unit: every instance determined (§2.7), every marked parameter at a name-free type, and every use inside the own group at type parameters (§1.9).
4. GPU-eligibility (§3.6) for the predicates that some `tabled all` or `@gpu all` asks, and for all predicates they reach.

A linear context needs no search: by Lemma 2(iii) the context of each side of `P | Q` is the set of its free capabilities.

## Where the specification is open, or says two things

**1. A bound variable with the spelling of a constant (or of another symbol).** §1.1 makes the classes of symbols, variables among them, pairwise disjoint; §2.1 and §3.1 identify programs up to the renaming of binders, and §2.6 itself uses `a`, `b`, `c`, `d` as constants in some cases and as variables in others. *Decision:* no rejection, since a binder can be renamed and the neutral form says of each occurrence what it is. Declared symbols (constants, constructors, predicates, tables, procedures, channels of `Ext`) must be pairwise distinct, whatever their class. *Alternative:* reject every clash with a variable or a ν-bound name.

**2. Shadowing.** §2.1 forbids a binder to reuse a name in scope and at once renames it. *Decision:* the inner binder hides the outer one, which is the same thing. Repetitions inside one head, one receive or one aggregate tuple are rejected (§1.6, §2.1, §1.4). By FORMAT.md `u` and `u#1` are two variables, so a head `(u, u#1)` is linear.

**3. Reserved words.** §1.1: the eight words "are reserved and are not constructors, predicates or procedures". Constants are not in that list. *Decision:* a constant cannot have such a name either (§1.6 calls constants nullary constructors, and "reserved" comes first). A channel of `Ext` may, except `member`, `nil`, `cons`, `none`, `some`, `pair`, which already belong to another class. A data type may have them: the names of types are a class of their own.

**4. `data nil = …`, and constants called `list`, `option`, `set`, ….** "The names … of the prelude are reserved as well" could be read for every class. The sentences after it are precise: twelve names for types, five for symbols. *Decision:* follow those.

**5. `group` in the dependency graph.** §1.9 lists the uses of a procedure: call, negated call, aggregate, spawned call, query form. `group w q(ē)` is not in the list. *Decision:* it is a use, as `spawn` is: §1.5 calls it "the same, in a new group", and without it Lemma 10(c) (finitely many instances) would be false. *Alternative by the letter:* polymorphic recursion through `group` is accepted.

**6. A closed type at a use inside the own group.** "Every type argument of that use is a type parameter of the using declaration." *Decision:* literally, so `p(1)` inside a clause of `p : +α` is rejected, although finitely many instances would remain. The reading of literals comes first: the argument is `int`.

**7. Is a set value a constant in a flat clause?** §1.3 says that unification treats it "as an atomic constant"; §1.1 and §1.6 mean literals and nullary constructors by constants; §6, item 5(c), and Appendix C say that set values are not constants and cannot occur in an eligible clause. *Decision:* not a simple term, so `(x = {1})` or `member(x, {1})` in a clause makes the predicate ineligible. In the query itself any ground set may be a relation argument.

**8. Row patterns at an enumeration.** An enumeration is by the letter also a record type (each constructor is a constant). §3.6, item 4, would then ask for a simple term and for a constant. *Decision:* the first half of the sentence holds: a simple term, a variable included.

**9. Output positions of a flat predicate.** §3.6 explains that columns hold constants only, but demands nothing of their types. *Decision:* no demand (`nos : −set(node)` and the table `tag` of §5.1 are eligible). Likewise `∃` may have any closed type, and a variable bound by it at a set type is not a relation parameter: it is a simple term, and it may not stand in a relation position.

**10. Negated computing built-in.** Item 6 allows the negation of form 5, and only the forms 5 and 7 "create values". *Decision:* `¬int::add(x, 1, y)` may stand in a recursive group.

**11. `tabled all` over a built-in.** *Decision:* rejected; only tables and `pred`s are GPU-eligible by definition, although `member` is harmless inside a clause.

**12. Ascriptions in rows and in flat clauses.** An ascription stands "wherever a term may"; a row consists of constants. §1.3 says that `(t : τ)` *is* `t`, and §3 speaks of the program without ascriptions. *Decision:* an ascribed constant is allowed in a row, if the type fits, and ascriptions do not count for flatness. (The neutral form writes `4/2` as `(2 : rat)`, N31.) At a channel or future position, where §1.5 allows a name or a variable only, an ascription is rejected.

**13. Rows.** Only literals and nullary constructors (§1.6): no set value, `{}` included, and no constructed term, even where the column type has such values.

**14. A data declaration without alternatives.** The grammar of §1.2 does not say that there must be one. *Decision:* accepted; the type is name-free and not inhabited, hence not external.

**15. The term `tuple` of FORMAT.md.** §1.3 has no such term and §3.4 calls `tup` internal. *Decision:* rejected in every program.

**16. Names in pure clauses.** §2.1 says that clause bodies may mention `Ext` channels, §1.4 that pure goals contain no names as literals. *Decision:* §1.4; only procedure clauses and `P₀` mention them.

**17. Capacities, numerals, strings.** κ ≥ 1 (§1.1) is a condition on programs. Numerals: §1.2 (no leading zero, no zero denominator, `-0` allowed). A `rat` literal whose text is an integer is read as a rational one. Strings contain no surrogates.

**18. Order of `all` and its destination.** By the rules the destination is typed before the query's success (`Γ`), the template after it (`Γ₁`), and the continuation knows only the destination to be ground. No freshness of the destination is asked.

**19. Library modules (L1 to L3, O1 to O3).** The neutral form does not say what came from a module, so nothing is checked; by L4 the union is checked as an ordinary program.

**20. What does not make sense** (no JSON, a missing field, an unknown form) is rejected as no program of §1. A missing list counts as an empty one; a missing `main` does not.

## Tests

`own/` holds them; none is needed by `check.py`.

- `own/verdicts.py`: the 83 files of `cases/` against the table of §2.6, and 203 small programs: the cases of §2.6 that `cases/` does not hold, and my own with the verdict I derive from the text.
- `own/spec_programs.py`: the programs of §3.8 to §3.10 and of the suites §5.1 to §5.3, read from `spec.md` itself. The specification runs them, so all must be accepted.
- `own/mutate.py SEED N [SAMPLE [REGEX]]`: accepted programs changed at random, to look for failures inside the checker and to read samples of the verdicts.
- `own/notation.py`, `own/show.py`: from the notation of the specification to the neutral form, and back.

Not verified: the verdicts of my own programs are my reading of the text; nothing independent confirmed them.
