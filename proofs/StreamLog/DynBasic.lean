/-
StreamLog v0.10.1, §3: first facts about the definitions of `Dynamic.lean` that
the regression cases need: a fresh variable exists, and binding a variable to
a term in which it does not occur is a most general unifier.
-/
import StreamLog.Dynamic
import StreamLog.Basic

namespace StreamLog

/-- Variables (and names, identities) are drawn from an infinite set: every
finite list misses one. -/
theorem exists_fresh (l : List Nat) : ∃ x, x ∉ l := by
  have h : ∀ l : List Nat, ∃ n, ∀ x, x ∈ l → x < n := by
    intro l
    induction l with
    | nil => exact ⟨0, fun x hx => by cases hx⟩
    | cons a l ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨max n (a + 1), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with hxa | hx
      · rw [hxa]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.le_max_right n (a + 1))
      · exact Nat.lt_of_lt_of_le (hn x hx) (Nat.le_max_left n (a + 1))
  obtain ⟨n, hn⟩ := h l
  exact ⟨n, fun hmem => Nat.lt_irrefl n (hn n hmem)⟩

/-- `[x ↦ v]` is an mgu of `x` and `v` when `x` does not occur in `v`. -/
theorem IsMgu.bind {x : Var} {v : Term} (hx : x ∉ v.vars) :
    IsMgu (Subst.single x v) [.var x] [v] where
  unif := by
    have h1 : (Term.var x).subst (Subst.single x v) = v := by
      show (Subst.single x v).app x = v
      simp [Subst.app, Subst.single]
    have h2 : v.subst (Subst.single x v) = v :=
      Term.subst_eq_self (fun z hz => Subst.single_other v (fun e => hx (e ▸ hz)))
    show [(Term.var x).subst (Subst.single x v)] = [v.subst (Subst.single x v)]
    rw [h1, h2]
  mg := by
    intro σ hσ z
    have hσ' : [σ.app x] = [v.subst σ] := hσ
    have hx' : σ.app x = v.subst σ := (List.cons.inj hσ').1
    by_cases hz : z = x
    · rw [hz]
      have e : (Subst.single x v).app x = v := by simp [Subst.app, Subst.single]
      rw [e, hx']
    · have e : (Subst.single x v).app z = .var z :=
        Subst.app_of_none (Subst.single_other v hz)
      rw [e]
      rfl
  dom := by
    intro z hz
    by_cases h : z = x
    · rw [h]
      exact Or.inl (by simp [Term.varsL, Term.vars])
    · exact absurd (Subst.single_other v h) hz
  rng := by
    intro z t hzt y hy
    by_cases h : z = x
    · rw [h] at hzt
      have e : v = t := by simpa [Subst.single] using hzt
      rw [← e] at hy
      exact ⟨Or.inr (by simp [Term.varsL, hy]),
        Subst.single_other v (fun e' => hx (e' ▸ hy))⟩
    · rw [Subst.single_other v h] at hzt
      cases hzt

end StreamLog
