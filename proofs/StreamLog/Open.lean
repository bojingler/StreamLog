/-
StreamLog v0.8, §4: statements that are formulated and **not proved**.

This file is not imported by the root module `StreamLog`; it is the only
place where a `sorry` may stand, each with a note on what blocks it. Build it
with `lake build StreamLog.Open`.

Both statements below are facts about first-order unification that the
specification uses by reference ("the standard argument", convention before
Lemma 1). The development takes them as explicit hypotheses wherever they
are used (`MguTyped D` in Lemma 5, Lemma 4(iii) and Theorem 1; `MguExists`
in `lemma5_b_progress`), so nothing that the root imports depends on this
file.

Not formulated at all, and therefore not here (see `README.md`):
Lemma 5(e3), Lemma 6(a), the part of Lemma 6(b) that rests on 6(a),
Lemma 6(c), Lemma 8 (I2), (I3) and its second part. They need variant
equivalence `≐` on raw goals (a renaming that also renames binders),
concrete clause variants in place of the abstract `predVariants`, uniqueness
of mgus up to renaming, and the ordered search tree `𝒯(p(ū))` with paths.
-/
import StreamLog.SearchProgress

namespace StreamLog.Open

/-- (A3) for most general unifiers: the mgu of two lists of terms that are
typed at the same types under `Γ;Δ` is type-preserving on `Γ` (§4.2, the
paragraph after (A3): "by the standard argument for many-sorted unification
with occurs-check").

Blocked by: a theory of unification. `IsMgu` characterizes an mgu abstractly
(unifier, `θσ = σ` for every unifier `σ`, variables among those of the
problem); type preservation is an invariant of the unification *algorithm*
(every binding `x ↦ t` is made between two terms of one type), and
transferring it to an arbitrary `IsMgu` needs that algorithm, its
termination, and uniqueness of idempotent mgus up to renaming. Note for
whoever proves it: the term language is not literally many-sorted, because
the empty set value has type `set(τ)` for every `τ`; the argument should
still go through, since a term with more than one type is variable-free. -/
theorem mguTyped (D : Decls) : MguTyped D := by
  sorry

/-- Unifiable terms have a most general unifier in the sense of `IsMgu`
(idempotent, variables among those of the two terms).

Blocked by: the same missing development, a unification algorithm with its
termination and correctness proof (Robinson, or Martelli–Montanari). -/
theorem mguExists : MguExists := by
  sorry

end StreamLog.Open
