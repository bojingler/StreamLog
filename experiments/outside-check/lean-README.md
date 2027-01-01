# The Lean sources

Everything here is the source of a definition that the statement of one of the 32 main theorems rests on, directly or through others; a program of Lean has worked out which. The proofs are left out, and so is every definition that only proofs use. So the files cannot be compiled.

**Where to begin**

| File | What it holds | In the specification |
| --- | --- | --- |
| `Syntax.lean` | types, terms, goals, processes, substitution | §1 |
| `Typing.lean` | the typing rules | §2 |
| `Dynamic.lean` | errors, tasks, the search (S-rules), the reference traversal; also older forms of some definitions, from before channels had ends and tasks had groups | §3.1, §3.4 |
| `Dynamic13.lean` | states with groups and channel ends, the rules R-…, settling | §3.1 to §3.3, §3.5 |
| `LeastModel.lean`, `Perfect.lean`, `Flat13.lean`, `Rounds13.lean`, `Evaluation13.lean`, `Extension.lean` | models, eligible predicates, `ext(p)` | §3.4, §3.6 |
| `ConfigTyping.lean`, `ConfigTyping13.lean` | the typing of a state, `Δ ⊢ S` | §4.1 |
| `Theorem3v13.lean` | executions and fairness | §3.7 |
| `Standing13.lean` | the hypotheses, and Theorems 1 to 3 | §4, §4.3 |
| `Theorems45v13.lean` | Theorems 4 and 5, Corollary 1.1 | §4.3 |
| `Evaluation13.lean` | Lemma 7(a) and (b) | §4.2 |

**How to read it.** Variables and names are numbers, binders are written with names, and there is no renaming behind the scenes: where the text says "fresh", Lean has a premise. `Γ x = none` means that `x` is not in the context. `.g` and `.u` are the marks for ground and unbound. `Ident` are the identities of tasks. A program (`Program`) has parameters for what the text takes as given: the order `≺`, the built-ins, the outcomes of negated calls and aggregates; `Standing13.lean` says what is asked of them. One reading was chosen on purpose and is known to us: Theorem 2 speaks of a state up to the renaming of its binders.
