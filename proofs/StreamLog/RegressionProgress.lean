/-
Before Theorem 2 (§4.3, progress): what the mechanization's R-NEWC asks of a binder.

§3.3 says "`c` fresh" and identifies processes up to α-conversion, so a task at
`(νc:τ,κ) P` always has a step. The mechanization does not quotient processes: R-NEWC
(`LStep.newc`) takes the binder's own name and asks that it be unallocated and not a
binder of another task. Two tasks whose pending binders share a name therefore have no
step here, although each would have one after renaming. The example below is such a
state, typable task by task (each binder is unallocated); Theorem 2 assumes
`State.BindersApart`, which excludes it.
-/
import StreamLog.RegressionDyn

namespace StreamLog

namespace RegressionProgress

open FxD

/-- Two tasks, `0` and `1`, both at `(ν5:int,1) 0`. -/
def S₂ : State :=
  ⟨fun _ => none, fun _ => none,
    fun i => if i = 0 ∨ i = 1 then some ⟨.newc 5 (.base .int) 1 .nil, .run⟩ else none⟩

/-- Task `0` has no transition: R-NEWC needs a binder that task `1` does not have, and
no other rule applies to `(ν5:int,1) 0`. -/
example : ¬ ∃ ℓ S', TStep Pd S₂ ℓ 0 S' := by
  rintro ⟨ℓ, S', h⟩
  cases h with
  | «local» hi hl =>
    simp only [S₂, true_or, ite_true, Option.some.injEq] at hi
    subst hi
    cases hl with
    | newc _ hno =>
      exact hno ⟨1, ⟨.newc 5 (.base .int) 1 .nil, .run⟩, by decide, by simp [S₂], by simp [Proc.bn]⟩
    | query hq => cases hq
  | done hi => simp [S₂] at hi
  | par hi _ _ _ => simp [S₂] at hi
  | spawn hi _ => simp [S₂] at hi
  | error hi hr =>
    simp only [S₂, true_or, ite_true, Option.some.injEq] at hi
    subst hi
    cases hr

end RegressionProgress

end StreamLog
