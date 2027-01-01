# Notes on check.py

`check.py` decides by the text of `spec.md` (v0.13.12) alone. Below: how it works in short, and every place where the text left a choice, with the paragraph, the decision and the alternatives.

## How it decides

1. Declarations: names and their classes (§1.1), types as instances (§1.2, §1.9), recursive groups of data, name-free by reachability, inhabited by a least fixpoint (§1.2, for `Ext`), signatures, rows.
2. Dependency graph of predicates and procedures: groups, stratification (§1.6, §1.9), sequential bodies.
3. Each unit (clause, initial process): scope, modes and capabilities follow §2.4 and §2.5 step by step. Binders carry types, so only the instances of constants, constructors, set values, integer literals and calls are unknown; they are found by unification. At the end of the unit the literals that are still free are read at `int`; an unknown that is left is an open instance (§2.7). Then the marks `⋄` and the rule on recursive groups are checked on the types found.
4. Eligibility (§3.6) is checked for the predicates that stand in `tabled all` or `@gpu all`, and only for those, since being ineligible is no fault by itself.

The first broken rule is printed. A program may break several; the order is the one above and says nothing about their weight.

## Contradictions and slips in the text

| Where | What | Decision |
| --- | --- | --- |
| §3.6 against App. C, *Operator notation* | App. C: "a `+` parameter makes the predicate ineligible". §3.6, N54 and G31 allow `+` at a relation position. | §3.6. App. C says of itself that nothing in it is a requirement; the sentence is from before v0.12. |
| §2.6, first paragraph | N4, N16, N56, N66, N68 and N70 are not in the list of well-formedness rejections, though N66 is called one in its row. | No effect on a verdict, only on the rule that is named. |
| §2.6, text before the declarations | `a` to `d` are constants there and variables elsewhere, though §1.1 has the classes of variables and constants disjoint. | See *bound names* below. |

## Open places

**Names (§1.1)**

- *Classes are disjoint.* Constants, constructors, channels of `Ext`, predicates, tables, built-ins and procedures of one program may not share a name, also across kinds (`pred f` and `proc f`; `Ext: out` and `pred out`). The text says "pairwise disjoint", and §4 repeats it. Alternative: clashes that the position always resolves are harmless, and accepted.
- *Bound names.* A variable, or a channel or future bound by `ν`, that is spelled like a constant, a predicate or a channel of `Ext` is accepted: binders are taken up to renaming (§2.1), and the neutral form marks what a name is. Alternative: reject by the sentence on classes.
- *The eight reserved words* are refused for constants too, since a constant is a "nullary constructor" (§1.1, table). They are not refused for data types ("form classes of their own") nor for channels of `Ext`, which the sentence does not name; only `member` is refused as a channel, because it is a built-in predicate symbol. Alternative: reserved everywhere.
- `snd` and `rcv` are reserved type names but not reserved namespaces; `snd::x` can be declared.
- `α` and `⋄α` are two parameters, so one declaration may have both, and neither stands for the other.
- A name of three parts, or with an empty part, is refused. What else a name may consist of is concrete syntax and is not checked.

**Declarations (§1.2, §1.6, §1.9)**

- *Data without alternatives* is accepted: the grammar gives no lower bound, and §2.4 speaks of empty sorts. Its type is not inhabited, hence not external. Alternative: at least one alternative.
- *Empty signatures* (predicates, procedures without parameters) are accepted; no lower bound is given.
- *A parameter that the declaration does not use* (`data ph(α) = ph`) is accepted. `ph(ch(int))` is not name-free, because `ch(·)` occurs in it, though no value holds a name.
- *`set(τ)` is inhabited* for every name-free `τ`, also an empty one, by the value `{}`.
- *Rows.* A constant with an ascription counts as a constant, if the type is that of the column: an ascription "may stand wherever a term may" and *is* the term (§1.3), and the neutral form writes `4/2` as `2` ascribed to `rat`. Set values, `{}` included, are not constants (§1.1: literals of base types and nullary constructors), so a column of type `set(τ)` has no rows. Alternatives: no ascriptions; `{}` as a constant.
- A row is no unit in the sense of §2.7, but its column types are closed, so nothing can be open in it.
- *The library rules L1 to L4* are not checked: the neutral form does not say what was included, and after the checks the program is an ordinary one (L4).

**Terms and types (§1.3, §2.2)**

- *Channel positions.* The grammar of `k` has names and variables only. An ascribed name or variable is accepted there, because the rules type `k` as a term. Alternative: ill-formed.
- *A set value* is typed without variables, so a variable anywhere in it, also under a constructor or an ascription, is an error. Names in it fail by their type.
- *Names in pure goals* are refused anywhere in the goal, inside ascriptions too (§1.4); queries in processes may pass them.
- *Destination of `all`.* `set(τ)` is a type only for a name-free `τ`, so a template of type `ch(int)` is refused for the destination `{}` as well.

**Modes (§2.4, §2.5)**

- No aliasing is tracked, exactly as §2.1 says: `(x = y) . (y = 1)` does not ground `x`.
- *Destination of an aggregate.* It is typed outside the braces, so a tuple variable does not reach it.
- The two readings of a tuple variable that is missing in the atom (§1.4, and `gr_Γ₁(z)` in (p-agg)) agree; §1.4 is named.

**Recursive groups (§1.9)**

- `group w q(ē)` counts as a use of `q`, like a spawned call; the list of uses does not mention it, and (group) is "(spawn) with one more capability".
- "Every type argument of that use" is taken after the reading of literals: `p(1)` inside the group of `p : +α` uses `p` at `int` and is refused.
- A use by a declaration without parameters of a member of its own group that has some is always refused: no argument can be a parameter of the user.

**Instances (§2.7)**

- "Every occurrence of a term" includes terms in equations that no call touches: `(nil = nil) . 0` has an open instance and is refused. Alternative: only calls matter.
- An integer literal and a parameter that only literals reach are read together: `ord::lt(1, 2)` is at `int`, `ord::eq(4/2, 2)` at `rat`.

**Eligibility (§3.6)**

- *Negated computing built-in in a recursive group.* `¬int::add(x, 1, 3)` is a goal of form 6, and only forms 5 and 7 "create values", so it is accepted; the paragraph on finiteness lists form 6 for recursive components. Alternative: every atom of form 5 is refused there.
- *Built-ins in the query.* `tabled all(x : member(x, s))` is refused: eligible are tables and declared predicates only, although `member` is harmless in a clause.
- *Output types are free.* A `−` position may have any closed type (`nos : −set(node)`, `tag : −arg` in §5.1), also a channel type.
- *Constants* in a simple term are literals and nullary constructors, `nil` included; a set value is not a constant, so `member(x, {1})`, `q({1}, x)` and `(s = {})` make a clause not flat.
- *A relation position wants a relation parameter of the clause*: a local variable of the right type, bound by another call, is refused there and as the second argument of `member`.
- *Enumeration* is tried before *record type*, which it satisfies too, so a variable is a row pattern at an enumeration.
- *Ascriptions* are removed before the shape of a goal is looked at (§1.3).
- *Computing built-ins* are those of `int`, `rat` and `string` with an output; the set built-ins have a set type at every instance, `set::min` too.
- The query itself is not restricted: constructed arguments, set values and repeated variables are allowed in it (§5.1, G2, G18, G31).

**Files that are no programs**

- Unreadable files, other JSON, unknown nodes, and declarations without `signature`, `clauses`, `rows`, `parameters` or `alternatives` are rejected with `§1`. A missing top-level list counts as empty; a missing `main` is a rejection, since a program is a quadruple with `P₀`. Keys that FORMAT.md does not name are ignored.
- Literals are checked as §1.2 writes them, so `007`, `1/0`, `1/02` and a string with a surrogate are refused if a file holds them. `capabilities`/`promises` at a channel of `Ext` are refused (N66).

## Tests

All 83 files of `cases/` get the verdict of §2.6. `tests/` holds what else was run; nothing in it is needed by `check.py`:

- `spec_cases.py` reads the programs of §3.8 to §3.10 and §5.1 to §5.3 out of `spec.md` (through `notation.py`) and expects them accepted, G16 with a tabled form rejected: 155 programs, no difference.
- `own_cases.py`: 380 programs, among them the cases of §2.6 that are not in `cases/` (N4, N11, N16, N33, N34, N41, N56, N66, N68, N70), with the expected verdict and mostly the expected rule. The verdicts are my reading of the text.
- `enumerate.py` lists all typing derivations over a finite stock of types, applies §2.7 literally and compares: 123000 random units, no difference. It covers instances only, not modes or capabilities.
- `fuzz.py`, `mutants.py`: random changes to `cases/`; the slowest answer took 0.008 s.
