/-
StreamLog v0.10.1, §4: statements that are formulated and **not proved**.

This file is not imported by the root module `StreamLog`; it is the only
place where a `sorry` may stand, each with a note on what blocks it. Build it
with `lake build StreamLog.Open`.

At present no formulated statement is open. The two facts about first-order
unification that stood here, (A3) for most general unifiers and the existence
of mgus, are proved in `Unify.lean` (`mguTyped`, `exists_mgu`) and
`SearchProgress.lean` (`mguExists`).

Not formulated at all, and therefore not here (see `README.md`):
Lemma 5(e3), Lemma 6(a), the part of Lemma 6(b) that rests on 6(a),
Lemma 6(c), Lemma 8 (I2), (I3) and its second part. They need variant
equivalence `≐` on raw goals (a renaming that also renames binders),
concrete clause variants in place of the abstract `predVariants`, uniqueness
of mgus up to renaming, and the ordered search tree `𝒯(p(ū))` with paths.

Also not formulated (v0.10): Lemma 10(c), finitely many instances, and R28,
which checks it. The statement is about the set `Inst` of pairs of a
declaration and a closed instance, closed under "`d` uses `d'` at `σ'`"
(§1.9), starting from the admissible typing of `P₀` (§2.7). The development
has neither the dependency graph of declarations and its groups, nor the
"uses" relation, nor §2.7; its declarations are maps without a program text
to read uses from.
-/
import StreamLog.SearchProgress

namespace StreamLog.Open

end StreamLog.Open
