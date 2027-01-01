/-
StreamLog v0.13.14, §1.7: **a variant of a clause keeps the channels of the environment.**

Found on 2027-01-01, in the proof that a task has only one step up to names: until 1.0.0-beta.28 the variants were those of a renaming `ν`
with `Ext ν = Ext`, and that holds of the exchange of two channels of one type. The clause `p :- 0!7` had the variant `p :- 1!7`.
-/
import StreamLog.ProcVariants

namespace StreamLog.RegressionVariants

/-- A program with two channels of the environment, 0 and 1, both of type `ch(int)`, and the clause `p :- 0!7`. -/
def D (D₀ : Decls) : Decls := { D₀ with
  ext := fun n => if n = 0 ∨ n = 1 then some (.ch (.base .int)) else none
  procClause := fun q => if q = "p" then some ([], .act (.sendc (.name 0) (.const (.int 7)) []) .nil) else none }

/-- The exchange of the two leaves `Ext` as it is, as a function. -/
example (D₀ : Decls) : (D D₀).ext.ren (Ren.swap 0 1) = (D D₀).ext := by
  funext n
  show (D D₀).ext ((Ren.swap 0 1).g n) = (D D₀).ext n
  simp only [Ren.swap, D]
  by_cases h0 : n = 0
  · subst h0; rfl
  · by_cases h1 : n = 1
    · subst h1; rfl
    · simp [h0, h1]

/-- **`p :- 1!7` is no variant of `p :- 0!7`.** -/
example (D₀ : Decls) (σ : Inst) :
    ¬ procVariants (D D₀) ⟨"p", σ⟩ [] (.act (.sendc (.name 1) (.const (.int 7)) []) .nil) := by
  rintro ⟨_, _, ys₀, B₀, hc, ρ, ν, hν, _, e⟩
  have hc : some ([], Proc.act (.sendc (.name 0) (.const (.int 7)) []) .nil) = some (ys₀, B₀) := hc
  cases hc
  simp only [Proc.ren, Action.ren, Term.ren, Proc.tsubst, Action.tsubst, Proc.act.injEq, Action.sendc.injEq, Term.name.injEq] at e
  have h₀ : ν.f 0 = 0 := hν 0 (by simp [D])
  have h₁ := e.1.1
  rw [h₀] at h₁
  cases h₁

end StreamLog.RegressionVariants
