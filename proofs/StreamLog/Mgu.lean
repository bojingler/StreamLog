/-
StreamLog v0.13.14, §1.7: **most general unifiers, as a function that computes**.

`Unify.lean` proves that two unifiable lists of terms have a most general unifier. Here is the
function that finds it (`unify`), by the same steps, which are those of A. Martelli and U. Montanari,
*An Efficient Unification Algorithm* (1982), without their sharing, with the proof that what it gives is one
(`unify_some`), and that it gives none only if there is none (`unify_none`).
-/
import StreamLog.Unify
import StreamLog.Values

namespace StreamLog

/-- The variable, if the term is one. -/
def Term.asVar : Term → Option Var
  | .var x => some x
  | _ => none

theorem Term.asVar_some {t : Term} {x : Var} (h : t.asVar = some x) : t = .var x := by
  cases t <;> simp [Term.asVar] at h
  rw [h]

theorem Term.asVar_none {t : Term} (h : t.asVar = none) : t.hd ≠ none := by
  cases t <;> simp [Term.asVar, Term.hd] at h ⊢

/-! ### The number of variables -/

/-- Without repetitions. -/
def distinct : List Var → List Var
  | [] => []
  | x :: xs => if x ∈ xs then distinct xs else x :: distinct xs

theorem mem_distinct {x : Var} : ∀ {l : List Var}, x ∈ distinct l ↔ x ∈ l
  | [] => by simp [distinct]
  | y :: ys => by
    unfold distinct
    split
    · rename_i h
      rw [mem_distinct (l := ys)]
      constructor
      · exact List.mem_cons_of_mem _
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h
        · exact hx
    · simp [mem_distinct (l := ys)]

theorem nodup_distinct : ∀ l : List Var, (distinct l).Nodup
  | [] => List.nodup_nil
  | y :: ys => by
    unfold distinct
    split
    · exact nodup_distinct ys
    · rename_i h
      exact List.nodup_cons.mpr ⟨fun hy => h (mem_distinct.mp hy), nodup_distinct ys⟩

/-- How many variables a problem has. -/
def varCount (ts us : List Term) : Nat := (distinct (Term.varsL ts ++ Term.varsL us)).length

theorem varCount_le {ts us ts' us' : List Term}
    (h : ∀ z, z ∈ Term.varsL ts' ∨ z ∈ Term.varsL us' → z ∈ Term.varsL ts ∨ z ∈ Term.varsL us) :
    varCount ts' us' ≤ varCount ts us :=
  (nodup_distinct _).length_le_of_subset (fun z hz =>
    mem_distinct.mpr (List.mem_append.mpr (h z (List.mem_append.mp (mem_distinct.mp hz)))))

theorem varCount_lt {ts us ts' us' : List Term} {x : Var}
    (h : ∀ z, z ∈ Term.varsL ts' ∨ z ∈ Term.varsL us' →
      (z ∈ Term.varsL ts ∨ z ∈ Term.varsL us) ∧ z ≠ x)
    (hx : x ∈ Term.varsL ts ∨ x ∈ Term.varsL us) : varCount ts' us' < varCount ts us := by
  have hm : x ∈ distinct (Term.varsL ts ++ Term.varsL us) :=
    mem_distinct.mpr (List.mem_append.mpr hx)
  have := (nodup_distinct (Term.varsL ts' ++ Term.varsL us')).length_le_of_subset
    (l₂ := (distinct (Term.varsL ts ++ Term.varsL us)).erase x) (fun z hz => by
      obtain ⟨h₁, h₂⟩ := h z (List.mem_append.mp (mem_distinct.mp hz))
      exact (List.mem_erase_of_ne h₂).mpr (mem_distinct.mpr (List.mem_append.mpr h₁)))
  rw [List.length_erase_of_mem hm] at this
  have := List.length_pos_of_mem hm
  unfold varCount
  omega

theorem vars_decomp {t u : Term} {ts us : List Term} (ht : t.hd ≠ none) (hu : u.hd ≠ none) (z : Var)
    (hz : z ∈ Term.varsL (t.args ++ ts) ∨ z ∈ Term.varsL (u.args ++ us)) :
    z ∈ Term.varsL (t :: ts) ∨ z ∈ Term.varsL (u :: us) := by
  rcases hz with hz | hz
  · rcases Term.mem_varsL_append.mp hz with hz | hz
    · rw [← Term.vars_eq_args ht] at hz
      exact Or.inl (Term.mem_varsL_cons.mpr (Or.inl hz))
    · exact Or.inl (Term.mem_varsL_cons.mpr (Or.inr hz))
  · rcases Term.mem_varsL_append.mp hz with hz | hz
    · rw [← Term.vars_eq_args hu] at hz
      exact Or.inr (Term.mem_varsL_cons.mpr (Or.inl hz))
    · exact Or.inr (Term.mem_varsL_cons.mpr (Or.inr hz))

theorem vars_tail {t u : Term} {ts us : List Term} (z : Var)
    (hz : z ∈ Term.varsL ts ∨ z ∈ Term.varsL us) :
    z ∈ Term.varsL (t :: ts) ∨ z ∈ Term.varsL (u :: us) :=
  hz.imp (fun h => Term.mem_varsL_cons.mpr (Or.inr h)) (fun h => Term.mem_varsL_cons.mpr (Or.inr h))

/-! ### The function -/

set_option linter.unusedVariables false in -- `ht`, `hu` and `hh` are read by the proof that it ends
/-- **The most general unifier of two lists of terms**, or none: delete `x = x`, eliminate a variable
that does not occur on the other side, take equal heads apart. -/
def unify (ts us : List Term) : Option Subst :=
  match ts, us with
  | [], [] => some Subst.empty
  | t :: ts, u :: us =>
    match ht : t.asVar, hu : u.asVar with
    | some x, _ =>
      if u = .var x then unify ts us
      else if x ∈ u.vars then none
      else (unify (Term.substL (Subst.single x u) ts) (Term.substL (Subst.single x u) us)).map
        (Subst.single x u).comp
    | none, some y =>
      if y ∈ t.vars then none
      else (unify (Term.substL (Subst.single y t) ts) (Term.substL (Subst.single y t) us)).map
        (Subst.single y t).comp
    | none, none =>
      if t.hd = u.hd then unify (t.args ++ ts) (u.args ++ us) else none
  | _, _ => none
termination_by (varCount ts us, Term.sizeL ts + Term.sizeL us)
decreasing_by
  · rcases Nat.lt_or_eq_of_le (varCount_le (ts := t :: ts) (us := u :: us) vars_tail) with h | h
    · exact Prod.Lex.left _ _ h
    · rw [h]
      refine Prod.Lex.right _ ?_
      have := Term.size_pos t
      have := Term.size_pos u
      simp only [Term.sizeL]
      omega
  · rename_i hxu
    obtain rfl := Term.asVar_some ht
    exact Prod.Lex.left _ _ (varCount_lt (fun z hz => vars_elim hxu hz)
      (Or.inl (Term.mem_varsL_cons.mpr (Or.inl (by simp [Term.vars])))))
  · rename_i hyt
    obtain rfl := Term.asVar_some hu
    refine Prod.Lex.left _ _ (varCount_lt (x := y) (fun z hz => ?_)
      (Or.inr (Term.mem_varsL_cons.mpr (Or.inl (by simp [Term.vars])))))
    have h := vars_elim hyt hz
    exact ⟨mem_varsL_swap h.1, h.2⟩
  · rename_i hh
    have ht' := Term.asVar_none ht
    have hu' := Term.asVar_none hu
    rcases Nat.lt_or_eq_of_le (varCount_le (vars_decomp (ts := ts) (us := us) ht' hu')) with h | h
    · exact Prod.Lex.left _ _ h
    · rw [h]
      refine Prod.Lex.right _ ?_
      rw [Term.sizeL_append, Term.sizeL_append]
      simp only [Term.sizeL]
      rw [Term.size_eq_args ht', Term.size_eq_args hu']
      omega

/-! ### What it finds -/

/-- Taking equal heads apart changes no unifier. -/
theorem decomp_iff {t u : Term} {ts us : List Term} (ht : t.hd ≠ none) (hu : u.hd ≠ none)
    (hh : t.hd = u.hd) (σ : Subst) : Term.substL σ (t :: ts) = Term.substL σ (u :: us) ↔
      Term.substL σ (t.args ++ ts) = Term.substL σ (u.args ++ us) := by
  rw [substL_cons_eq, Term.subst_eq_iff ht hu σ]
  simp only [Term.substL_eq_map, List.map_append]
  constructor
  · rintro ⟨⟨_, h₁⟩, h₂⟩
    rw [h₁, h₂]
  · intro e
    have hl : (t.args.map (Term.subst σ)).length = (u.args.map (Term.subst σ)).length := by
      simp [Term.length_args_of_hd hh]
    obtain ⟨h₁, h₂⟩ := List.append_inj e hl
    exact ⟨⟨hh, h₁⟩, h₂⟩

theorem swap_iff {t u : Term} {ts us : List Term} (σ : Subst) :
    Term.substL σ (t :: ts) = Term.substL σ (u :: us) ↔
      Term.substL σ (u :: ts) = Term.substL σ (t :: us) := by
  rw [substL_cons_eq, substL_cons_eq]
  exact ⟨fun e => ⟨e.1.symm, e.2⟩, fun e => ⟨e.1.symm, e.2⟩⟩

/-- A unifier of `x = s` and the rest unifies the rest with `s` for `x`. -/
theorem unifiable_elim {x : Var} {s : Term} {ts us : List Term}
    (h : Unifiable (.var x :: ts) (s :: us)) :
    Unifiable (Term.substL (Subst.single x s) ts) (Term.substL (Subst.single x s) us) := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨hhd, htl⟩ := substL_cons_eq.mp hσ
  have hη := Term.single_app_subst (σ := σ) (x := x) (s := s) hhd
  exact ⟨σ, by rw [Term.substL_subst_of hη, Term.substL_subst_of hη]; exact htl⟩

/-- **What `unify` gives is a most general unifier; if it gives none, there is none.** -/
theorem unify_spec (ts us : List Term) :
    match unify ts us with
    | some θ => IsMgu θ ts us
    | none => ¬ Unifiable ts us := by
  fun_induction unify ts us with
  | case1 => exact IsMgu.nil
  | case2 t ts us x ht ih =>
    obtain rfl := Term.asVar_some ht
    have hequiv : ∀ σ : Subst, Term.substL σ (.var x :: ts) = Term.substL σ (.var x :: us) ↔
        Term.substL σ ts = Term.substL σ us := fun σ => by
      rw [substL_cons_eq]
      exact ⟨fun e => e.2, fun e => ⟨rfl, e⟩⟩
    split at ih
    · exact IsMgu.of_equiv ih hequiv vars_tail
    · exact fun ⟨σ, hσ⟩ => ih ⟨σ, (hequiv σ).mp hσ⟩
  | case3 t ts u us x ht hux hxu =>
    obtain rfl := Term.asVar_some ht
    exact fun ⟨σ, hσ⟩ => Term.occurs_no_unifier hxu hux σ (substL_cons_eq.mp hσ).1
  | case4 t ts u us x ht hux hxu ih =>
    obtain rfl := Term.asVar_some ht
    split at ih
    · rename_i h
      rw [h]
      exact IsMgu.elim hxu ih
    · rename_i h
      rw [h]
      exact fun hun => ih (unifiable_elim hun)
  | case5 t ts u us y ht hu hyt =>
    obtain rfl := Term.asVar_some hu
    have hty : t ≠ .var y := fun e => by rw [e] at ht; simp [Term.asVar] at ht
    exact fun ⟨σ, hσ⟩ => Term.occurs_no_unifier hyt hty σ (substL_cons_eq.mp hσ).1.symm
  | case6 t ts u us y ht hu hyt ih =>
    obtain rfl := Term.asVar_some hu
    split at ih
    · rename_i h
      rw [h]
      exact IsMgu.of_equiv (IsMgu.elim hyt ih) swap_iff (fun z hz => mem_varsL_swap hz)
    · rename_i h
      rw [h]
      exact fun ⟨σ, hσ⟩ => ih (unifiable_elim ⟨σ, (swap_iff σ).mp hσ⟩)
  | case7 t ts u us ht hu hh ih =>
    have ht' := Term.asVar_none ht
    have hu' := Term.asVar_none hu
    split at ih
    · exact IsMgu.of_equiv ih (decomp_iff ht' hu' hh) (vars_decomp ht' hu')
    · exact fun ⟨σ, hσ⟩ => ih ⟨σ, (decomp_iff ht' hu' hh σ).mp hσ⟩
  | case8 t ts u us ht hu hh =>
    exact fun ⟨σ, hσ⟩ => hh ((Term.subst_eq_iff (Term.asVar_none ht) (Term.asVar_none hu) σ).mp
      (substL_cons_eq.mp hσ).1).1
  | case9 ts us h₁ h₂ =>
    intro hun
    have hl := hun.length_eq
    cases ts <;> cases us <;> simp at hl
    · exact h₁ rfl rfl
    · exact h₂ _ _ _ _ rfl rfl

theorem unify_some {ts us : List Term} {θ : Subst} (h : unify ts us = some θ) : IsMgu θ ts us := by
  have := unify_spec ts us
  rw [h] at this
  exact this

theorem unify_none {ts us : List Term} (h : unify ts us = none) : ¬ Unifiable ts us := by
  have := unify_spec ts us
  rw [h] at this
  exact this

end StreamLog
