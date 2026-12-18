import StreamLog.Preservation
import StreamLog.Expand
import StreamLog.Realize
import StreamLog.Consumers
import StreamLog.Witness

/-!
# Corollary 1.1: ground outputs on normal return (§4.3)

A call `q(ē) . P` of a task `i` returns normally when the steps of `i` have
executed the body of `q`, and nothing else of `i`: the task stands at
`P[x̄ ↦ r̄ₙ]`. The corollary says that then every output actual `u ∈ out(ē)`
has become a value, `uθ` with the return map `θ = [x̄ ↦ r̄ₙ]`, typed in the
world of the final state, and that `θ` realizes the post-call context.

The entry variables `x̄` have no identity of their own after the first step
(§3.1): the statement carries them in a **tracked call** `⟨r̄ ; B⟩`, which
represents the process `B ▹ P[x̄ ↦ r̄]`. A step of `i` acts on the head of
`B`; when it applies a substitution `θ'` to the process, it applies it to
`r̄` as well. This file has

* the substitution lemmas of `▹` and of the represented process;
* `BStep`, the steps of a body with the substitution they apply;
* their soundness: a step of the body is a step of the represented process;
* the invariant of the sketch and its preservation;
* the corollary for tracked executions.
-/

namespace StreamLog

/-! ### `▹` under a substitution that reaches the continuation -/

/-- `(B ▹ Q)θ = Bθ ▹ Qθ` when no binder of `B` occurs in `Q`: under each
binder the substitution loses that variable, which `Q` does not have. -/
theorem Proc.thread_subst_gen (Q : Proc) : ∀ (B : Proc) (θ : Subst),
    (∀ y, y ∈ B.bv → y ∉ Q.vars) →
    (B ▹ Q).subst θ = (B.subst θ) ▹ (Q.subst θ)
  | .nil, _, _ => rfl
  | .act a B, θ, h => by
    show Proc.act (a.subst θ) ((B ▹ Q).subst (θ.under a)) =
      Proc.act (a.subst θ) ((B.subst (θ.under a)) ▹ Q.subst θ)
    have hB : ∀ y, y ∈ B.bv → y ∉ Q.vars := fun y hy => h y (by simp [Proc.bv, hy])
    rw [Proc.thread_subst_gen Q B (θ.under a) hB]
    have e : Q.subst (θ.under a) = Q.subst θ := by
      apply Proc.subst_congr
      intro x hx
      unfold Subst.under
      cases hy : a.bv with
      | none => rfl
      | some y =>
        have hyQ : y ∉ Q.vars := h y (by simp [Proc.bv, hy])
        have hxy : x ≠ y := fun e => hyQ (e ▸ hx)
        simp [Subst.erase, hxy]
    rw [e]
  | .ite p ū B₁ B₂, θ, h => by
    show Proc.ite p (Term.substL θ ū) ((B₁ ▹ Q).subst θ) ((B₂ ▹ Q).subst θ) =
      Proc.ite p (Term.substL θ ū) ((B₁.subst θ) ▹ Q.subst θ) ((B₂.subst θ) ▹ Q.subst θ)
    rw [Proc.thread_subst_gen Q B₁ θ (fun y hy => h y (by simp [Proc.bv, hy])),
      Proc.thread_subst_gen Q B₂ θ (fun y hy => h y (by simp [Proc.bv, hy]))]
  | .par _ _, _, _ => rfl
  | .newc c τ κ B, θ, h => by
    show Proc.newc c τ κ ((B ▹ Q).subst θ) = Proc.newc c τ κ ((B.subst θ) ▹ Q.subst θ)
    rw [Proc.thread_subst_gen Q B θ h]
  | .newf φ τ B, θ, h => by
    show Proc.newf φ τ ((B ▹ Q).subst θ) = Proc.newf φ τ ((B.subst θ) ▹ Q.subst θ)
    rw [Proc.thread_subst_gen Q B θ h]
  | .ex x τ B, θ, h => by
    show Proc.ex x τ ((B ▹ Q).subst (θ.erase x)) =
      Proc.ex x τ ((B.subst (θ.erase x)) ▹ Q.subst θ)
    rw [Proc.thread_subst_gen Q B (θ.erase x) (fun y hy => h y (by simp [Proc.bv, hy]))]
    have hxQ : x ∉ Q.vars := h x (by simp [Proc.bv])
    have e : Q.subst (θ.erase x) = Q.subst θ := by
      apply Proc.subst_congr
      intro z hz
      have hzx : z ≠ x := fun e => hxQ (e ▸ hz)
      simp [Subst.erase, hzx]
    rw [e]
  | .recvc k x ys B, θ, h => by
    show Proc.recvc (k.subst θ) x ys ((B ▹ Q).subst (θ.erase x)) =
      Proc.recvc (k.subst θ) x ys ((B.subst (θ.erase x)) ▹ Q.subst θ)
    rw [Proc.thread_subst_gen Q B (θ.erase x) (fun y hy => h y (by simp [Proc.bv, hy]))]
    have hxQ : x ∉ Q.vars := h x (by simp [Proc.bv])
    have e : Q.subst (θ.erase x) = Q.subst θ := by
      apply Proc.subst_congr
      intro z hz
      have hzx : z ≠ x := fun e => hxQ (e ▸ hz)
      simp [Subst.erase, hzx]
    rw [e]
  | .on k x ys B₁ B₂, θ, h => by
    show Proc.on (k.subst θ) x ys ((B₁ ▹ Q).subst (θ.erase x)) ((B₂ ▹ Q).subst θ) =
      Proc.on (k.subst θ) x ys ((B₁.subst (θ.erase x)) ▹ Q.subst θ) ((B₂.subst θ) ▹ Q.subst θ)
    rw [Proc.thread_subst_gen Q B₁ (θ.erase x) (fun y hy => h y (by simp [Proc.bv, hy])),
      Proc.thread_subst_gen Q B₂ θ (fun y hy => h y (by simp [Proc.bv, hy]))]
    have hxQ : x ∉ Q.vars := h x (by simp [Proc.bv])
    have e : Q.subst (θ.erase x) = Q.subst θ := by
      apply Proc.subst_congr
      intro z hz
      have hzx : z ≠ x := fun e => hxQ (e ▸ hz)
      simp [Subst.erase, hzx]
    rw [e]
  | .newce c cp cm τ κ B, θ, h => by
    show Proc.newce c cp cm τ κ ((B ▹ Q).subst θ) = Proc.newce c cp cm τ κ ((B.subst θ) ▹ Q.subst θ)
    rw [Proc.thread_subst_gen Q B θ h]

/-! ### Helpers: the empty substitution, variables and associativity of `▹` -/

theorem Subst.erase_empty (x : Var) : Subst.empty.erase x = Subst.empty := by
  funext y
  unfold Subst.erase
  split <;> rfl

theorem Subst.under_empty (a : Action) : Subst.empty.under a = Subst.empty := by
  unfold Subst.under
  cases a.bv <;> simp [Subst.erase_empty]

theorem Actual.subst_empty : ∀ e : Actual, e.subst Subst.empty = e
  | .tm t => by simp [Actual.subst, Term.subst_empty]
  | .cap _ => rfl

theorem Action.subst_empty : ∀ a : Action, a.subst Subst.empty = a
  | .send k t => by simp [Action.subst, Term.subst_empty]
  | .recv k x => by simp [Action.subst, Term.subst_empty]
  | .unify t₁ t₂ => by simp [Action.subst, Term.subst_empty]
  | .bind w t => by simp [Action.subst, Term.subst_empty]
  | .wait k x => by simp [Action.subst, Term.subst_empty]
  | .call q args => by
    simp only [Action.subst]
    congr 1
    exact List.map_id'' Actual.subst_empty args
  | .spawn q args => by
    simp only [Action.subst]
    congr 1
    exact List.map_id'' Actual.subst_empty args
  | .once p ū => by simp [Action.subst, Term.substL_empty]
  | .all kd d t p ū => by simp [Action.subst, Term.subst_empty, Term.substL_empty]
  | .sendc k t ws => by simp [Action.subst, Term.subst_empty]
  | .group w q args => by
    simp only [Action.subst]
    congr 1
    exact List.map_id'' Actual.subst_empty args

theorem Proc.subst_empty : ∀ P : Proc, P.subst Subst.empty = P
  | .nil => rfl
  | .act a P => by
    show Proc.act (a.subst Subst.empty) (P.subst (Subst.empty.under a)) = _
    rw [Action.subst_empty, Subst.under_empty, Proc.subst_empty P]
  | .ite p ū P Q => by
    show Proc.ite p (Term.substL Subst.empty ū) (P.subst Subst.empty) (Q.subst Subst.empty) = _
    rw [Term.substL_empty, Proc.subst_empty P, Proc.subst_empty Q]
  | .par P Q => by
    show Proc.par (P.subst Subst.empty) (Q.subst Subst.empty) = _
    rw [Proc.subst_empty P, Proc.subst_empty Q]
  | .newc c τ κ P => by
    show Proc.newc c τ κ (P.subst Subst.empty) = _
    rw [Proc.subst_empty P]
  | .newf φ τ P => by
    show Proc.newf φ τ (P.subst Subst.empty) = _
    rw [Proc.subst_empty P]
  | .ex x τ P => by
    show Proc.ex x τ (P.subst (Subst.empty.erase x)) = _
    rw [Subst.erase_empty, Proc.subst_empty P]
  | .recvc k x ys P => by
    show Proc.recvc (k.subst Subst.empty) x ys (P.subst (Subst.empty.erase x)) = _
    rw [Term.subst_empty, Subst.erase_empty, Proc.subst_empty P]
  | .on k x ys P Q => by
    show Proc.on (k.subst Subst.empty) x ys (P.subst (Subst.empty.erase x))
      (Q.subst Subst.empty) = _
    rw [Term.subst_empty, Subst.erase_empty, Proc.subst_empty P, Proc.subst_empty Q]
  | .newce c cp cm τ κ P => by
    show Proc.newce c cp cm τ κ (P.subst Subst.empty) = _
    rw [Proc.subst_empty P]

/-- A substitution undefined on the variables of `P` leaves it alone. -/
theorem Proc.subst_eq_self {θ : Subst} {P : Proc} (h : ∀ x, x ∈ P.vars → θ x = none) :
    P.subst θ = P := by
  rw [Proc.subst_congr P θ Subst.empty (fun x hx => by rw [h x hx]; rfl), Proc.subst_empty]

theorem Proc.mem_vars_thread (Q : Proc) (x : Var) :
    ∀ (B : Proc), x ∈ (B ▹ Q).vars → x ∈ B.vars ∨ x ∈ Q.vars
  | .nil, h => Or.inr h
  | .act a B, h => by
    have h' : x ∈ a.vars ++ (B ▹ Q).vars := h
    rcases List.mem_append.mp h' with h | h
    · exact Or.inl (List.mem_append.mpr (Or.inl h))
    · rcases Proc.mem_vars_thread Q x B h with h | h
      · exact Or.inl (List.mem_append.mpr (Or.inr h))
      · exact Or.inr h
  | .ite p ū B₁ B₂, h => by
    have h' : x ∈ Term.varsL ū ++ (B₁ ▹ Q).vars ++ (B₂ ▹ Q).vars := h
    simp only [List.mem_append] at h'
    rcases h' with (h | h) | h
    · exact Or.inl (by simp [Proc.vars, h])
    · rcases Proc.mem_vars_thread Q x B₁ h with h | h
      · exact Or.inl (by simp [Proc.vars, h])
      · exact Or.inr h
    · rcases Proc.mem_vars_thread Q x B₂ h with h | h
      · exact Or.inl (by simp [Proc.vars, h])
      · exact Or.inr h
  | .par _ _, h => Or.inl h
  | .newc _ _ _ B, h => Proc.mem_vars_thread Q x B h
  | .newf _ _ B, h => Proc.mem_vars_thread Q x B h
  | .ex y τ B, h => by
    have h' : x ∈ y :: (B ▹ Q).vars := h
    rcases List.mem_cons.mp h' with e | h
    · exact Or.inl (by simp [Proc.vars, e])
    · rcases Proc.mem_vars_thread Q x B h with h | h
      · exact Or.inl (by simp [Proc.vars, h])
      · exact Or.inr h
  | .recvc k y ys B, h => by
    have h' : x ∈ (y :: (ys ++ k.vars)) ++ (B ▹ Q).vars := h
    rcases List.mem_append.mp h' with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · rcases Proc.mem_vars_thread Q x B h with h | h
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr h
  | .on k y ys B₁ B₂, h => by
    have h' : x ∈ (y :: (ys ++ k.vars)) ++ (B₁ ▹ Q).vars ++ (B₂ ▹ Q).vars := h
    rcases List.mem_append.mp h' with h | h
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl (List.mem_append_left _ (List.mem_append_left _ h))
      · rcases Proc.mem_vars_thread Q x B₁ h with h | h
        · exact Or.inl (List.mem_append_left _ (List.mem_append_right _ h))
        · exact Or.inr h
    · rcases Proc.mem_vars_thread Q x B₂ h with h | h
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr h
  | .newce _ _ _ _ _ B, h => Proc.mem_vars_thread Q x B h

theorem Proc.thread_assoc (B C : Proc) : ∀ A : Proc, (A ▹ B) ▹ C = A ▹ (B ▹ C)
  | .nil => rfl
  | .act a A => by
    show Proc.act a ((A ▹ B) ▹ C) = Proc.act a (A ▹ (B ▹ C))
    rw [Proc.thread_assoc B C A]
  | .ite p ū A₁ A₂ => by
    show Proc.ite p ū ((A₁ ▹ B) ▹ C) ((A₂ ▹ B) ▹ C) = Proc.ite p ū (A₁ ▹ (B ▹ C)) (A₂ ▹ (B ▹ C))
    rw [Proc.thread_assoc B C A₁, Proc.thread_assoc B C A₂]
  | .par _ _ => rfl
  | .newc c τ κ A => by
    show Proc.newc c τ κ ((A ▹ B) ▹ C) = Proc.newc c τ κ (A ▹ (B ▹ C))
    rw [Proc.thread_assoc B C A]
  | .newf φ τ A => by
    show Proc.newf φ τ ((A ▹ B) ▹ C) = Proc.newf φ τ (A ▹ (B ▹ C))
    rw [Proc.thread_assoc B C A]
  | .ex x τ A => by
    show Proc.ex x τ ((A ▹ B) ▹ C) = Proc.ex x τ (A ▹ (B ▹ C))
    rw [Proc.thread_assoc B C A]
  | .recvc k x ys A => by
    show Proc.recvc k x ys ((A ▹ B) ▹ C) = Proc.recvc k x ys (A ▹ (B ▹ C))
    rw [Proc.thread_assoc B C A]
  | .on k x ys A₁ A₂ => by
    show Proc.on k x ys ((A₁ ▹ B) ▹ C) ((A₂ ▹ B) ▹ C) = Proc.on k x ys (A₁ ▹ (B ▹ C)) (A₂ ▹ (B ▹ C))
    rw [Proc.thread_assoc B C A₁, Proc.thread_assoc B C A₂]
  | .newce c cp cm τ κ A => by
    show Proc.newce c cp cm τ κ ((A ▹ B) ▹ C) = Proc.newce c cp cm τ κ (A ▹ (B ▹ C))
    rw [Proc.thread_assoc B C A]

theorem paramSubst_none : ∀ (ys : List Var) (es : List Actual) {x : Var},
    x ∉ ys → paramSubst ys es x = none
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | y :: ys, .tm t :: es, x, h => by
    show ((paramSubst ys es).upd y t) x = none
    have hxy : x ≠ y := fun e => h (by simp [e])
    have hr : paramSubst ys es x = none :=
      paramSubst_none ys es (x := x) (fun hm => h (List.mem_cons_of_mem y hm))
    simp [Subst.upd, hxy, hr]
  | y :: ys, .cap _ :: es, x, h => by
    show paramSubst ys es x = none
    exact paramSubst_none ys es (x := x) (fun hm => h (List.mem_cons_of_mem y hm))

theorem paramCSubst_none : ∀ (ys : List Var) (es : List Actual) {x : Var},
    x ∉ ys → paramCSubst ys es x = none
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | y :: ys, .cap w :: es, x, h => by
    show (if x = y then some w else paramCSubst ys es x) = none
    have hxy : x ≠ y := fun e => h (by simp [e])
    have hr : paramCSubst ys es x = none :=
      paramCSubst_none ys es (x := x) (fun hm => h (List.mem_cons_of_mem y hm))
    simp [hxy, hr]
  | y :: ys, .tm _ :: es, x, h => by
    show paramCSubst ys es x = none
    exact paramCSubst_none ys es (x := x) (fun hm => h (List.mem_cons_of_mem y hm))

/-- R-PROC on a call before a continuation: the expansion is the clause's
body before the rest of the body, then the continuation, which the variant
does not touch. -/
theorem expand_thread {ys : List Var} {Bq B₁ Q : Proc} {es : List Actual}
    (hbv : ∀ y, y ∈ (Bq ▹ B₁).bv → y ∉ Q.vars)
    (hys : ∀ x, x ∈ Q.vars → x ∉ ys)
    (hpv : ∀ y, Cap.pvar y ∈ Q.fcaps → y ∉ ys) :
    expand ys Bq es (B₁ ▹ Q) = expand ys Bq es B₁ ▹ Q := by
  unfold expand
  rw [← Proc.thread_assoc B₁ Q Bq, Proc.thread_subst_gen Q (Bq ▹ B₁) _ hbv]
  have e₁ : Q.subst (paramSubst ys es) = Q :=
    Proc.subst_eq_self (fun x hx => paramSubst_none ys es (hys x hx))
  rw [e₁, Proc.thread_csubst Q _ _ (fun ρ' hρ' => Proc.csubst_id Q (fun y hy => by
    by_cases h : ρ' y = none
    · exact h
    · exact absurd (paramCSubst_none ys es (hpv y hy)) (hρ' y h)))]

/-! ### The represented process `B ▹ P[x̄ ↦ r̄]` -/

/-- A step's substitution applied to the represented continuation is the
continuation at the substituted tuple, when it leaves alone the variables of
`P` that are not entry variables (its binders). -/
theorem Proc.subst_zip_subst {Pc : Proc} {xs : List Var} {r : List Term} {θ : Subst}
    (hbv : ∀ y, y ∈ Pc.bv → θ y = none)
    (hfree : ∀ x, x ∈ Pc.vars → Subst.zip xs r x = none → θ x = none) :
    (Pc.subst (Subst.zip xs r)).subst θ = Pc.subst (Subst.zip xs (Term.substL θ r)) := by
  rw [Proc.subst_comp Pc (Subst.zip xs r) θ (fun y hy hθ => absurd (hbv y hy) hθ)]
  apply Proc.subst_congr
  intro x hx
  rw [Subst.zip_substL]
  unfold Subst.comp
  cases hz : Subst.zip xs r x with
  | some t => rfl
  | none => exact hfree x hx hz

theorem Proc.mem_bv_thread (Q : Proc) (x : Var) :
    ∀ (B : Proc), x ∈ (B ▹ Q).bv → x ∈ B.bv ∨ x ∈ Q.bv
  | .nil, h => Or.inr h
  | .act a B, h => by
    have h' : x ∈ (match a.bv with | some x => [x] | none => []) ++ (B ▹ Q).bv := h
    rcases List.mem_append.mp h' with h | h
    · exact Or.inl (List.mem_append.mpr (Or.inl h))
    · rcases Proc.mem_bv_thread Q x B h with h | h
      · exact Or.inl (List.mem_append.mpr (Or.inr h))
      · exact Or.inr h
  | .ite p ū B₁ B₂, h => by
    have h' : x ∈ (B₁ ▹ Q).bv ++ (B₂ ▹ Q).bv := h
    rcases List.mem_append.mp h' with h | h
    · rcases Proc.mem_bv_thread Q x B₁ h with h | h
      · exact Or.inl (List.mem_append.mpr (Or.inl h))
      · exact Or.inr h
    · rcases Proc.mem_bv_thread Q x B₂ h with h | h
      · exact Or.inl (List.mem_append.mpr (Or.inr h))
      · exact Or.inr h
  | .par _ _, h => Or.inl h
  | .newc _ _ _ B, h => Proc.mem_bv_thread Q x B h
  | .newf _ _ B, h => Proc.mem_bv_thread Q x B h
  | .ex y τ B, h => by
    have h' : x ∈ y :: (B ▹ Q).bv := h
    rcases List.mem_cons.mp h' with e | h
    · exact Or.inl (by simp [Proc.bv, e])
    · rcases Proc.mem_bv_thread Q x B h with h | h
      · exact Or.inl (List.mem_cons_of_mem y h)
      · exact Or.inr h
  | .recvc _ y ys B, h => by
    have h' : x ∈ y :: (ys ++ (B ▹ Q).bv) := h
    rcases List.mem_cons.mp h' with e | h
    · exact Or.inl (by simp [Proc.bv, e])
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl (by simp [Proc.bv, h])
      · rcases Proc.mem_bv_thread Q x B h with h | h
        · exact Or.inl (by simp [Proc.bv, h])
        · exact Or.inr h
  | .on _ y ys B₁ B₂, h => by
    have h' : x ∈ y :: (ys ++ ((B₁ ▹ Q).bv ++ (B₂ ▹ Q).bv)) := h
    rcases List.mem_cons.mp h' with e | h
    · exact Or.inl (by simp [Proc.bv, e])
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl (by simp [Proc.bv, h])
      · rcases List.mem_append.mp h with h | h
        · rcases Proc.mem_bv_thread Q x B₁ h with h | h
          · exact Or.inl (by simp [Proc.bv, h])
          · exact Or.inr h
        · rcases Proc.mem_bv_thread Q x B₂ h with h | h
          · exact Or.inl (by simp [Proc.bv, h])
          · exact Or.inr h
  | .newce _ _ _ _ _ B, h => Proc.mem_bv_thread Q x B h

theorem Proc.mem_bn_thread (Q : Proc) (c : Name) :
    ∀ (B : Proc), c ∈ (B ▹ Q).bn → c ∈ B.bn ∨ c ∈ Q.bn
  | .nil, h => Or.inr h
  | .act _ B, h => Proc.mem_bn_thread Q c B h
  | .ite p ū B₁ B₂, h => by
    have h' : c ∈ (B₁ ▹ Q).bn ++ (B₂ ▹ Q).bn := h
    rcases List.mem_append.mp h' with h | h
    · rcases Proc.mem_bn_thread Q c B₁ h with h | h
      · exact Or.inl (List.mem_append.mpr (Or.inl h))
      · exact Or.inr h
    · rcases Proc.mem_bn_thread Q c B₂ h with h | h
      · exact Or.inl (List.mem_append.mpr (Or.inr h))
      · exact Or.inr h
  | .par _ _, h => Or.inl h
  | .newc d τ κ B, h => by
    have h' : c ∈ d :: (B ▹ Q).bn := h
    rcases List.mem_cons.mp h' with e | h
    · exact Or.inl (by simp [Proc.bn, e])
    · rcases Proc.mem_bn_thread Q c B h with h | h
      · exact Or.inl (List.mem_cons_of_mem d h)
      · exact Or.inr h
  | .newf d τ B, h => by
    have h' : c ∈ d :: (B ▹ Q).bn := h
    rcases List.mem_cons.mp h' with e | h
    · exact Or.inl (by simp [Proc.bn, e])
    · rcases Proc.mem_bn_thread Q c B h with h | h
      · exact Or.inl (List.mem_cons_of_mem d h)
      · exact Or.inr h
  | .ex _ _ B, h => Proc.mem_bn_thread Q c B h
  | .recvc _ _ _ B, h => Proc.mem_bn_thread Q c B h
  | .on _ _ _ B₁ B₂, h => by
    have h' : c ∈ (B₁ ▹ Q).bn ++ (B₂ ▹ Q).bn := h
    rcases List.mem_append.mp h' with h | h
    · rcases Proc.mem_bn_thread Q c B₁ h with h | h
      · exact Or.inl (List.mem_append.mpr (Or.inl h))
      · exact Or.inr h
    · rcases Proc.mem_bn_thread Q c B₂ h with h | h
      · exact Or.inl (List.mem_append.mpr (Or.inr h))
      · exact Or.inr h
  | .newce d dp dm τ κ B, h => by
    have h' : c ∈ d :: dp :: dm :: (B ▹ Q).bn := h
    rcases List.mem_cons.mp h' with e | h
    · exact Or.inl (by simp [Proc.bn, e])
    · rcases List.mem_cons.mp h with e | h
      · exact Or.inl (by simp [Proc.bn, e])
      · rcases List.mem_cons.mp h with e | h
        · exact Or.inl (by simp [Proc.bn, e])
        · rcases Proc.mem_bn_thread Q c B h with h | h
          · exact Or.inl (by simp [Proc.bn, h])
          · exact Or.inr h

theorem QForm.thread {Q : Proc} {H : Proc} {p : PredSym} {ū : List Term} {ot : Option Term}
    (h : QForm H p ū ot) : QForm (H ▹ Q) p ū ot := by
  cases h with
  | once => exact .once
  | ite => exact .ite
  | all => exact .all

/-! ### The steps of a body -/

/-- The rules of `LStep` read on the head of a body `B`, with the substitution
`θ` they apply to the whole process (empty for a rule that applies none) and
the variables `zs` and names `ns` they introduce. The continuation and the
tuple are not mentioned: by `bstep_sound` a step of `B` is a step of
`B ▹ Q` that applies `θ` to `Q`. -/
inductive BStep (P : Program) (others : Name → Prop) :
    FStore → MBoxes → Task → Label → Subst → List Var → List Name →
      FStore → MBoxes → Task → Prop where
  | newc {Φ : FStore} {M : MBoxes} {c : Name} {τ : Ty} {κ : Nat} {B : Proc} :
      Unalloc P Φ M c → ¬ others c →
      BStep P others Φ M ⟨.newc c τ κ B, .run⟩ .tau Subst.empty [] []
        Φ (setAt M c (some ([], κ))) ⟨B, .run⟩
  | newf {Φ : FStore} {M : MBoxes} {φ : Name} {τ : Ty} {B : Proc} :
      Unalloc P Φ M φ → ¬ others φ →
      BStep P others Φ M ⟨.newf φ τ B, .run⟩ .tau Subst.empty [] []
        (setAt Φ φ (some .unbound)) M ⟨B, .run⟩
  | ex {Φ : FStore} {M : MBoxes} {x : Var} {τ : Ty} {B : Proc} {x' : Var} :
      x' ≠ x → x' ∉ B.vars →
      BStep P others Φ M ⟨.ex x τ B, .run⟩ .tau (Subst.single x (.var x')) [x'] []
        Φ M ⟨B.subst (Subst.single x (.var x')), .run⟩
  | unify {Φ : FStore} {M : MBoxes} {t₁ t₂ : Term} {B : Proc} {θ : Subst} :
      IsMgu θ [t₁] [t₂] →
      BStep P others Φ M ⟨.act (.unify t₁ t₂) B, .run⟩ .tau θ [] [] Φ M ⟨B.subst θ, .run⟩
  | send {Φ : FStore} {M : MBoxes} {c : Name} {t : Term} {B : Proc} {q : List Term}
      {κ : Nat} :
      M c = some (q, κ) → q.length < κ → t.vars = [] →
      BStep P others Φ M ⟨.act (.send (.name c) t) B, .run⟩ .tau Subst.empty [] [] Φ
        (setAt M c (some (q ++ [t], κ))) ⟨B, .run⟩
  | sendBlk {Φ : FStore} {M : MBoxes} {c : Name} {t : Term} {B : Proc} {q : List Term}
      {κ : Nat} :
      M c = some (q, κ) → q.length = κ →
      BStep P others Φ M ⟨.act (.send (.name c) t) B, .run⟩ .tau Subst.empty [] [] Φ M
        ⟨.act (.send (.name c) t) B, .blk c⟩
  | out {Φ : FStore} {M : MBoxes} {c : Name} {t : Term} {B : Proc} :
      P.D.ext c ≠ none → t.vars = [] →
      BStep P others Φ M ⟨.act (.send (.name c) t) B, .run⟩ (.out c t) Subst.empty [] []
        Φ M ⟨B, .run⟩
  | recv {Φ : FStore} {M : MBoxes} {c : Name} {x : Var} {B : Proc} {v : Term}
      {q : List Term} {κ : Nat} :
      M c = some (v :: q, κ) →
      BStep P others Φ M ⟨.act (.recv (.name c) x) B, .run⟩ .tau (Subst.single x v) [] [] Φ
        (setAt M c (some (q, κ))) ⟨B.subst (Subst.single x v), .run⟩
  | recvEmpty {Φ : FStore} {M : MBoxes} {c : Name} {x : Var} {B : Proc} {κ : Nat} :
      M c = some ([], κ) →
      BStep P others Φ M ⟨.act (.recv (.name c) x) B, .run⟩ .tau Subst.empty [] [] Φ M
        ⟨.act (.recv (.name c) x) B, .waitc c⟩
  | inp {Φ : FStore} {M : MBoxes} {c : Name} {x : Var} {B : Proc} {v : Term} {τ : Ty} :
      P.D.ext c = some (.ch τ) → HasTy P.D NCtx.empty Ctx.empty v τ →
      BStep P others Φ M ⟨.act (.recv (.name c) x) B, .run⟩ (.inp c v) (Subst.single x v)
        [] [] Φ M ⟨B.subst (Subst.single x v), .run⟩
  | bind {Φ : FStore} {M : MBoxes} {φ : Name} {t : Term} {B : Proc} :
      Φ φ = some .unbound → t.vars = [] →
      BStep P others Φ M ⟨.act (.bind (.fut φ) t) B, .run⟩ .tau Subst.empty [] []
        (setAt Φ φ (some (.val t))) M ⟨B, .run⟩
  | waitReady {Φ : FStore} {M : MBoxes} {φ : Name} {x : Var} {B : Proc} {v : Term} :
      Φ φ = some (.val v) →
      BStep P others Φ M ⟨.act (.wait (.name φ) x) B, .run⟩ .tau (Subst.single x v) [] []
        Φ M ⟨B.subst (Subst.single x v), .run⟩
  | waitSusp {Φ : FStore} {M : MBoxes} {φ : Name} {x : Var} {B : Proc} :
      Φ φ = some .unbound →
      BStep P others Φ M ⟨.act (.wait (.name φ) x) B, .run⟩ .tau Subst.empty [] [] Φ M
        ⟨.act (.wait (.name φ) x) B, .waitf φ⟩
  | wakeF {Φ : FStore} {M : MBoxes} {B : Proc} {φ : Name} {f : FutVal} :
      Φ φ = some f → f ≠ .unbound →
      BStep P others Φ M ⟨B, .waitf φ⟩ .tau Subst.empty [] [] Φ M ⟨B, .run⟩
  | wakeC {Φ : FStore} {M : MBoxes} {B : Proc} {c : Name} {q : List Term} {κ : Nat} :
      M c = some (q, κ) → q ≠ [] →
      BStep P others Φ M ⟨B, .waitc c⟩ .tau Subst.empty [] [] Φ M ⟨B, .run⟩
  | wakeB {Φ : FStore} {M : MBoxes} {B : Proc} {c : Name} {q : List Term} {κ : Nat} :
      M c = some (q, κ) → q.length < κ →
      BStep P others Φ M ⟨B, .blk c⟩ .tau Subst.empty [] [] Φ M ⟨B, .run⟩
  | proc {Φ : FStore} {M : MBoxes} {q : Ref} {es : List Actual} {B : Proc}
      {ys : List Var} {Bq : Proc} :
      P.procVariant q ys Bq →
      (∀ z, z ∈ ys ++ Bq.vars → z ∉ (Proc.act (.call q es) B).vars) →
      (∀ c, c ∈ Bq.bn → Unalloc P Φ M c ∧ c ∉ B.bn) →
      BStep P others Φ M ⟨.act (.call q es) B, .run⟩ .tau Subst.empty (ys ++ Bq.vars) Bq.bn
        Φ M ⟨expand ys Bq es B, .run⟩
  | query {Φ : FStore} {M : MBoxes} {H : Proc} {p : PredSym} {ū : List Term}
      {ot : Option Term} :
      QForm H p ū ot →
      BStep P others Φ M ⟨H, .run⟩ .tau Subst.empty [] [] Φ M ⟨H, .srch [rootBranch p ū] []⟩
  | search {Φ : FStore} {M : MBoxes} {H : Proc} {p : PredSym} {ū : List Term}
      {ot : Option Term} {Ξ Ξ' : Stack} {A : List Term} :
      QForm H p ū ot → SStep P Ξ Ξ' →
      BStep P others Φ M ⟨H, .srch Ξ A⟩ .tau Subst.empty [] [] Φ M ⟨H, .srch Ξ' A⟩
  | onceYes {Φ : FStore} {M : MBoxes} {p : PredSym} {ū : List Term} {B : Proc}
      {r : List Term} {Ξ : Stack} {A : List Term} {θ : Subst} :
      IsMgu θ ū r →
      BStep P others Φ M ⟨.act (.once p ū) B, .srch ((r, .nil) :: Ξ) A⟩ .tau θ [] [] Φ M
        ⟨B.subst θ, .run⟩
  | ifYes {Φ : FStore} {M : MBoxes} {p : PredSym} {ū : List Term} {B₁ B₂ : Proc}
      {r : List Term} {Ξ : Stack} {A : List Term} {θ : Subst} :
      IsMgu θ ū r →
      BStep P others Φ M ⟨.ite p ū B₁ B₂, .srch ((r, .nil) :: Ξ) A⟩ .tau θ [] [] Φ M
        ⟨B₁.subst θ, .run⟩
  | ifNo {Φ : FStore} {M : MBoxes} {p : PredSym} {ū : List Term} {B₁ B₂ : Proc}
      {A : List Term} :
      BStep P others Φ M ⟨.ite p ū B₁ B₂, .srch [] A⟩ .tau Subst.empty [] [] Φ M ⟨B₂, .run⟩
  | allAns {Φ : FStore} {M : MBoxes} {d t : Term} {p : PredSym} {ū : List Term}
      {B : Proc} {r : List Term} {Ξ : Stack} {A : List Term} {η : Subst} :
      IsMgu η ū r →
      BStep P others Φ M ⟨.act (.all .dfs d t p ū) B, .srch ((r, .nil) :: Ξ) A⟩ .tau
        Subst.empty [] [] Φ M ⟨.act (.all .dfs d t p ū) B, .srch Ξ (A ++ [t.subst η])⟩
  | allDone {Φ : FStore} {M : MBoxes} {d t : Term} {p : PredSym} {ū : List Term}
      {B : Proc} {A : List Term} {s : Term} {θ : Subst} :
      SetOf P (fun v => v ∈ A) s → IsMgu θ [d] [s] →
      BStep P others Φ M ⟨.act (.all .dfs d t p ū) B, .srch [] A⟩ .tau θ [] [] Φ M
        ⟨B.subst θ, .run⟩
  | bulkAll {Φ : FStore} {M : MBoxes} {kd : AllKind} {d t : Term} {p : Ref}
      {ū : List Term} {B : Proc} {s : Term} {θ : Subst} :
      kd ≠ .dfs → SetOf P (BulkAns P t p.sym ū) s → IsMgu θ [d] [s] →
      BStep P others Φ M ⟨.act (.all kd d t (.user p) ū) B, .run⟩ .tau θ [] [] Φ M
        ⟨B.subst θ, .run⟩

/-- **Soundness of the body steps.** A step of `B` is a step of `B ▹ Q` that
applies its substitution to `Q`, when the binders of `B` and what the step
introduces are apart from `Q`, and `Q` has no promise variable (it is part of
a task, §3.1). -/
theorem bstep_sound {P : Program} {others : Name → Prop} {Φ : FStore} {M : MBoxes}
    {B : Proc} {s : Status} {ℓ : Label} {θ : Subst} {zs : List Var} {ns : List Name}
    {Φ' : FStore} {M' : MBoxes} {B' : Proc} {s' : Status} {Q : Proc}
    (h : BStep P others Φ M ⟨B, s⟩ ℓ θ zs ns Φ' M' ⟨B', s'⟩)
    (hbv : ∀ y, y ∈ B.bv → y ∉ Q.vars) (hzs : ∀ z, z ∈ zs → z ∉ Q.vars)
    (hns : ∀ c, c ∈ ns → c ∉ Q.bn) (hpv : ∀ y, Cap.pvar y ∉ Q.fcaps) :
    LStep P others Φ M ⟨B ▹ Q, s⟩ ℓ Φ' M' ⟨B' ▹ Q.subst θ, s'⟩ := by
  cases h with
  | newc hu ho => rw [Proc.subst_empty]; exact .newc hu ho
  | newf hu ho => rw [Proc.subst_empty]; exact .newf hu ho
  | @ex x τ B₁ x' h₁ h₂ =>
    rw [← Proc.thread_subst_gen Q B₁ _ (fun y hy => hbv y (List.mem_cons_of_mem x hy))]
    refine .ex h₁ (fun hm => ?_)
    rcases Proc.mem_vars_thread Q x' B₁ hm with hm | hm
    · exact h₂ hm
    · exact hzs x' (List.mem_singleton.mpr rfl) hm
  | @unify t₁ t₂ B₁ θ hθ =>
    rw [← Proc.thread_subst_gen Q B₁ θ (fun y hy => hbv y (by simp [Proc.bv, hy]))]
    exact .unify hθ
  | send hc hl hv => rw [Proc.subst_empty]; exact .send hc hl hv
  | sendBlk hc hl => rw [Proc.subst_empty]; exact .sendBlk hc hl
  | out he hv => rw [Proc.subst_empty]; exact .out he hv
  | @recv c x B₁ v q κ hc =>
    rw [← Proc.thread_subst_gen Q B₁ _ (fun y hy => hbv y (by simp [Proc.bv, hy]))]
    exact .recv hc
  | recvEmpty hc => rw [Proc.subst_empty]; exact .recvEmpty hc
  | @inp c x B₁ v τ he hv =>
    rw [← Proc.thread_subst_gen Q B₁ _ (fun y hy => hbv y (by simp [Proc.bv, hy]))]
    exact .inp he hv
  | bind hφ hv => rw [Proc.subst_empty]; exact .bind hφ hv
  | @waitReady φ x B₁ v hφ =>
    rw [← Proc.thread_subst_gen Q B₁ _ (fun y hy => hbv y (by simp [Proc.bv, hy]))]
    exact .waitReady hφ
  | waitSusp hφ => rw [Proc.subst_empty]; exact .waitSusp hφ
  | wakeF hφ hf => rw [Proc.subst_empty]; exact .wakeF hφ hf
  | wakeC hc hq => rw [Proc.subst_empty]; exact .wakeC hc hq
  | wakeB hc hq => rw [Proc.subst_empty]; exact .wakeB hc hq
  | @proc q es B₁ ys Bq hv hfr hbn =>
    rw [Proc.subst_empty]
    have hzQ : ∀ z, z ∈ ys ++ Bq.vars → z ∉ Q.vars := hzs
    rw [← expand_thread (fun y hy => ?_) (fun x hx hy => hzQ x (List.mem_append.mpr (Or.inl hy)) hx)
      (fun y hy _ => hpv y hy)]
    · refine .proc hv (fun z hz hm => ?_) (fun c hc => ⟨(hbn c hc).1, fun hm => ?_⟩)
      · have hm' : z ∈ Actual.varsL es ++ (B₁ ▹ Q).vars := hm
        rcases List.mem_append.mp hm' with hm | hm
        · exact hfr z hz (List.mem_append.mpr (Or.inl hm))
        · rcases Proc.mem_vars_thread Q z B₁ hm with hm | hm
          · exact hfr z hz (List.mem_append.mpr (Or.inr hm))
          · exact hzQ z hz hm
      · rcases Proc.mem_bn_thread Q c B₁ hm with hm | hm
        · exact (hbn c hc).2 hm
        · exact hns c hc hm
    · rcases Proc.mem_bv_thread B₁ y Bq hy with hy | hy
      · exact hzQ y (List.mem_append.mpr (Or.inr (Proc.mem_vars_of_mem_bv hy)))
      · exact hbv y (by simp [Proc.bv, hy])
  | query hq => rw [Proc.subst_empty]; exact .query hq.thread
  | search hq hs => rw [Proc.subst_empty]; exact .search hq.thread hs
  | @onceYes p ū B₁ r Ξ A θ hθ =>
    rw [← Proc.thread_subst_gen Q B₁ θ (fun y hy => hbv y (by simp [Proc.bv, hy]))]
    exact .onceYes hθ
  | @ifYes p ū B₁ B₂ r Ξ A θ hθ =>
    rw [← Proc.thread_subst_gen Q B₁ θ (fun y hy => hbv y (List.mem_append.mpr (Or.inl hy)))]
    exact .ifYes hθ
  | ifNo => rw [Proc.subst_empty]; exact .ifNo
  | allAns hη => rw [Proc.subst_empty]; exact .allAns hη
  | @allDone d t p ū B₁ A s θ hs hθ =>
    rw [← Proc.thread_subst_gen Q B₁ θ (fun y hy => hbv y (by simp [Proc.bv, hy]))]
    exact .allDone hs hθ
  | @bulkAll kd d t p ū B₁ s θ hk hs hθ =>
    rw [← Proc.thread_subst_gen Q B₁ θ (fun y hy => hbv y (by simp [Proc.bv, hy]))]
    exact .bulkAll hk hs hθ

/-! ### The invariant of the sketch -/

theorem Subst.zip_isSome : ∀ (xs : List Var) (r : List Term) {x : Var},
    x ∈ xs → xs.length = r.length → ∃ t, Subst.zip xs r x = some t
  | [], _, _, h, _ => absurd h List.not_mem_nil
  | _ :: _, [], _, _, hl => by simp at hl
  | y :: ys, u :: us, x, h, hl => by
    show ∃ t, ((Subst.zip ys us).upd y u) x = some t
    unfold Subst.upd
    by_cases e : x = y
    · exact ⟨u, by simp [e]⟩
    · simp only [e, ite_false]
      exact Subst.zip_isSome ys us (List.mem_of_ne_of_mem e h) (by simpa using hl)

theorem Subst.zip_mem : ∀ (xs : List Var) (r : List Term) {x : Var} {t : Term},
    Subst.zip xs r x = some t → t ∈ r
  | [], [], _, _, h => by cases h
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | y :: ys, u :: us, x, t, h => by
    have h' : ((Subst.zip ys us).upd y u) x = some t := h
    unfold Subst.upd at h'
    by_cases e : x = y
    · simp only [e, ite_true] at h'
      rw [← Option.some.inj h']
      exact List.mem_cons_self
    · simp only [e, ite_false] at h'
      exact List.mem_cons_of_mem u (Subst.zip_mem ys us h')

/-- The obligations of the body: the variables of the output actuals at the
current tuple, `vars(out(ē)[x̄ ↦ r̄])`. -/
def Obl (xs : List Var) (outs r : List Term) : VSet :=
  VSet.act (fun x => x ∈ Term.varsL outs) (Subst.zip xs r)

section Obl

variable {xs : List Var} {outs r : List Term}

theorem Obl.sub_vars (hxs : ∀ x, x ∈ Term.varsL outs → x ∈ xs) (hlen : xs.length = r.length)
    {z : Var} (h : Obl xs outs r z) : z ∈ Term.varsL r := by
  obtain ⟨x, hx, hz⟩ := h
  obtain ⟨t, ht⟩ := Subst.zip_isSome xs r (hxs x hx) hlen
  have e : (Subst.zip xs r).app x = t := by simp [Subst.app, ht]
  rw [e] at hz
  exact Term.mem_varsL.mpr ⟨t, Subst.zip_mem xs r ht, hz⟩

/-- A step's substitution moves the obligations as it moves the tuple. -/
theorem Obl.act (hxs : ∀ x, x ∈ Term.varsL outs → x ∈ xs) (hlen : xs.length = r.length)
    (θ : Subst) : ∀ z, (Obl xs outs r).act θ z ↔ Obl xs outs (Term.substL θ r) z := by
  intro z
  constructor
  · rintro ⟨y, ⟨x, hx, hy⟩, hz⟩
    obtain ⟨t, ht⟩ := Subst.zip_isSome xs r (hxs x hx) hlen
    refine ⟨x, hx, ?_⟩
    have e : (Subst.zip xs (Term.substL θ r)).app x = t.subst θ := by
      simp [Subst.app, Subst.zip_substL, ht]
    rw [e]
    have e' : (Subst.zip xs r).app x = t := by simp [Subst.app, ht]
    rw [e'] at hy
    exact (Term.mem_vars_subst t).mpr ⟨y, hy, hz⟩
  · rintro ⟨x, hx, hz⟩
    obtain ⟨t, ht⟩ := Subst.zip_isSome xs r (hxs x hx) hlen
    have e : (Subst.zip xs (Term.substL θ r)).app x = t.subst θ := by
      simp [Subst.app, Subst.zip_substL, ht]
    rw [e] at hz
    obtain ⟨y, hy, hz⟩ := (Term.mem_vars_subst t).mp hz
    have e' : (Subst.zip xs r).app x = t := by simp [Subst.app, ht]
    exact ⟨y, ⟨x, hx, by rw [e']; exact hy⟩, hz⟩

end Obl

theorem TyL.mono {D : Decls} {Δ Δ' : NCtx} {Γ Γ' : Ctx}
    (h : ∀ t τ, HasTy D Δ Γ t τ → HasTy D Δ' Γ' t τ) {ts : List Term} {τs : List Ty}
    (hts : TyL D Δ Γ ts τs) : TyL D Δ' Γ' ts τs := by
  induction hts with
  | nil => exact .nil
  | cons h₁ _ ih => exact .cons (h _ _ h₁) ih

theorem TyL.substL {D : Decls} {Δ Δ' : NCtx} {Γ Γ' : Ctx} {θ : Subst}
    (h : ∀ t τ, HasTy D Δ Γ t τ → HasTy D Δ' Γ' (t.subst θ) τ) {ts : List Term} {τs : List Ty}
    (hts : TyL D Δ Γ ts τs) : TyL D Δ' Γ' (Term.substL θ ts) τs := by
  induction hts with
  | nil => exact .nil
  | @cons t τ ts τs h₁ _ ih =>
    show TyL D Δ' Γ' (t.subst θ :: Term.substL θ ts) (τ :: τs)
    exact .cons (h _ _ h₁) ih

theorem TyL.length {D : Decls} {Δ : NCtx} {Γ : Ctx} {ts : List Term} {τs : List Ty}
    (h : TyL D Δ Γ ts τs) : ts.length = τs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- The invariant of the corollary's sketch for a tracked call `⟨r̄ ; B⟩`:
`Oₖ;Γₖ;Δₖ;Πₖ ⊢ Bₖ` with `Oₖ = vars(out(ē)[x̄ ↦ r̄ₖ])` and `Γₖ` all-`ᵘ`, and
`Γₖ;Δₖ ⊢ rⱼ : τⱼ` for every entry variable. The promise context `Πₖ` of the
body holds no promise variable (the body is part of a task) and only names of
the world. -/
def CInv (D : Decls) (xs : List Var) (τs : List Ty) (outs : List Term) (Δ : NCtx)
    (Pi : PCtx) (r : List Term) (B : Proc) : Prop :=
  ∃ Γ : Ctx, Γ.AllU ∧ Typed D (Obl xs outs r) Γ Δ Pi B ∧ TyL D Δ Γ r τs ∧
    (∀ y, Pi (.pvar y) = none) ∧ (∀ c, Pi (.fut c) ≠ none → Δ c ≠ none)

section CInv

variable {D : Decls} {xs : List Var} {τs : List Ty} {outs : List Term} {Δ : NCtx}
  {Pi : PCtx} {r : List Term}

/-- The world grows, by the steps of other tasks or by Theorem 1: the body's
bound names stay unallocated. -/
theorem CInv.weaken {B : Proc} (h : CInv D xs τs outs Δ Pi r B) {Δ' : NCtx} (hle : Δ.Le Δ')
    (hbn : ∀ c, c ∈ B.bn → Δ' c = none) : CInv D xs τs outs Δ' Pi r B := by
  obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := h
  refine ⟨Γ, hU, hty.weaken (Ctx.Le.refl Γ) hle (fun x hx => hty.bv_fresh x hx) hbn,
    hr.mono (fun t τ ht => ht.weaken_names (fun n σ hn => hle n σ hn)), hpv, fun c hc => ?_⟩
  intro hn
  obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.mp (hfut c hc)
  rw [hle c σ hσ] at hn
  cases hn

/-- (R-UNIFY): Lemma 1, (U2), and F1 for the tuple. -/
theorem CInv.unify (hxs : ∀ x, x ∈ Term.varsL outs → x ∈ xs) (hlen : xs.length = r.length)
    {t₁ t₂ : Term} {B : Proc} {θ : Subst}
    (h : CInv D xs τs outs Δ Pi r (.act (.unify t₁ t₂) B)) (hθ : IsMgu θ [t₁] [t₂]) :
    CInv D xs τs outs Δ Pi (Term.substL θ r) (B.subst θ) := by
  obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := h
  cases hty with
  | unify h₁ h₂ hQ =>
    have hadm : Admissible D Δ Γ θ :=
      hθ.admissible (mguTyped D) (TyL.cons h₁ .nil) (TyL.cons h₂ .nil)
    refine ⟨_, U2 hU hθ.unif_single,
      (lemma1 (hadm.markEq t₁ t₂) hQ).congr_obl (Obl.act hxs hlen θ), ?_, hpv, hfut⟩
    exact hr.substL (fun t τ ht => F1 (hadm.markEq t₁ t₂) (ht.weaken (Ctx.le_markEq Γ t₁ t₂)))

/-- A value for a binder (R-RECV, R-IN, R-WAIT-READY): the binder is not a
variable of the tuple, which the value therefore leaves alone. -/
theorem CInv.value (hxs : ∀ x, x ∈ Term.varsL outs → x ∈ xs) (hlen : xs.length = r.length)
    {Γ : Ctx} (hU : Γ.AllU) {x : Var} {τ : Ty} {m : Mode} {B : Proc} {v : Term}
    (hx : Γ x = none) (hQ : Typed D (Obl xs outs r) (Γ.ext x τ m) Δ Pi B)
    (hr : TyL D Δ Γ r τs) (hpv : ∀ y, Pi (.pvar y) = none)
    (hfut : ∀ c, Pi (.fut c) ≠ none → Δ c ≠ none) (hv : HasTy D Δ Ctx.empty v τ) :
    CInv D xs τs outs Δ Pi (Term.substL (Subst.single x v) r) (B.subst (Subst.single x v)) := by
  have hxr : x ∉ Term.varsL r := fun hm => hr.vars_dom x hm hx
  have e : Term.substL (Subst.single x v) r = r := Term.substL_eq_self (fun z hz => by
    have hzx : z ≠ x := fun e => hxr (e ▸ hz)
    simp [Subst.single, hzx])
  rw [e]
  refine ⟨Γ, hU, (lemma1_value hQ hv).congr_obl (fun z => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩),
    hr, hpv, hfut⟩
  exact fun ez => hxr (ez ▸ Obl.sub_vars hxs hlen h)

/-- (R-EXISTS) under the freshness convention: the new variable is fresh for
the body and for the tuple, so the context is restricted to those and
extended by it. -/
theorem CInv.ex (hxs : ∀ x, x ∈ Term.varsL outs → x ∈ xs) (hlen : xs.length = r.length)
    {x : Var} {τ : Ty} {B : Proc} {x' : Var}
    (h : CInv D xs τs outs Δ Pi r (.ex x τ B)) (h₁ : x' ≠ x) (h₂ : x' ∉ B.vars)
    (h₃ : x' ∉ Term.varsL r) :
    CInv D xs τs outs Δ Pi (Term.substL (Subst.single x (.var x')) r)
      (B.subst (Subst.single x (.var x'))) := by
  obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := h
  let ks : List Var := (Proc.ex x τ B).vars ++ Term.varsL r
  have htyr : Typed D (Obl xs outs r) (Γ.restrictL ks) Δ Pi (.ex x τ B) :=
    hty.restrictL (fun y hy => List.mem_append.mpr (Or.inl hy))
      (fun y hy => List.mem_append.mpr (Or.inr (Obl.sub_vars hxs hlen hy)))
  have hrr : TyL D Δ (Γ.restrictL ks) r τs :=
    hr.restrictL (fun y hy => List.mem_append.mpr (Or.inr hy))
  have hx'ks : x' ∉ ks := by
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_cons.mp hm with e | hm
      · exact h₁ e
      · exact h₂ hm
    · exact h₃ hm
  have hx'Γ : Γ.restrictL ks x' = none := Ctx.restrictL_of_not_mem hx'ks
  cases htyr with
  | ex hx hpx hQ =>
    have hxr : x ∉ Term.varsL r := fun hm => hrr.vars_dom x hm hx
    have e : Term.substL (Subst.single x (.var x')) r = r := Term.substL_eq_self (fun z hz => by
      have hzx : z ≠ x := fun e => hxr (e ▸ hz)
      simp [Subst.single, hzx])
    rw [e]
    have hle : (Γ.restrictL ks).Le ((Γ.restrictL ks).ext x' τ .u) := Ctx.le_ext hx'Γ τ .u
    have hθ : SubstTyped D Δ ((Γ.restrictL ks).ext x τ .u) (Subst.single x (.var x'))
        ((Γ.restrictL ks).ext x' τ .u) :=
      SubstTyped.single hle (.var (Ctx.ext_same _ _ _ _)) (fun e => by cases e)
    have hbv : ∀ y, y ∈ B.bv → ((Γ.restrictL ks).ext x' τ .u) y = none := by
      intro y hy
      have hyx' : y ≠ x' := fun e => h₂ (by rw [← e]; exact Proc.mem_vars_of_mem_bv hy)
      rw [Ctx.ext_other _ _ hyx']
      exact (Ctx.ext_eq_none (hQ.bv_fresh y hy)).1
    refine ⟨_, (hU.restrictL).ext x' τ, (hQ.subst_gen hθ hbv).congr_obl (fun z => ?_),
      hrr.mono (fun t τ ht => ht.weaken hle), hpv, hfut⟩
    constructor
    · rintro ⟨y, hy, hz⟩
      have hyx : y ≠ x := fun ey => hxr (ey ▸ Obl.sub_vars hxs hlen hy)
      have e' : (Subst.single x (.var x')).app y = .var y := by simp [Subst.app, Subst.single, hyx]
      rw [e'] at hz
      have hzy : z = y := by simpa [Term.vars] using hz
      rw [hzy]
      exact hy
    · intro hz
      have hzx : z ≠ x := fun ez => hxr (ez ▸ Obl.sub_vars hxs hlen hz)
      refine ⟨z, hz, ?_⟩
      simp [Subst.app, Subst.single, hzx, Term.vars]

end CInv

section Cases

variable {P : Program} {xs : List Var} {τs : List Ty} {outs : List Term} {Δ : NCtx}
  {Pi : PCtx} {r : List Term}

/-- (R-SEND), (R-OUT): the body goes on, nothing else changes. -/
theorem CInv.send {k t : Term} {B : Proc}
    (h : CInv P.D xs τs outs Δ Pi r (.act (.send k t) B)) : CInv P.D xs τs outs Δ Pi r B := by
  obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := h
  cases hty with
  | send _ _ _ _ hQ => exact ⟨Γ, hU, hQ, hr, hpv, hfut⟩

/-- (R-BIND): the capability leaves the body's promise context. -/
theorem CInv.bind {w : Cap} {t : Term} {B : Proc}
    (h : CInv P.D xs τs outs Δ Pi r (.act (.bind w t) B)) :
    CInv P.D xs τs outs Δ (Pi.erase w) r B := by
  obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := h
  cases hty with
  | bind _ _ _ hQ =>
    refine ⟨Γ, hU, hQ, hr, fun y => ?_, fun c hc => hfut c (fun e => hc ?_)⟩
    · unfold PCtx.erase
      split <;> simp [hpv]
    · unfold PCtx.erase
      split
      · rfl
      · exact e

/-- (R-SPAWN): the promise actuals leave the body's promise context. -/
theorem CInv.spawn {q : Ref} {es : List Actual} {B : Proc}
    (h : CInv P.D xs τs outs Δ Pi r (.act (.spawn q es) B)) :
    ∃ ws : List Cap, CInv P.D xs τs outs Δ (Pi.eraseL ws) r B := by
  obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := h
  cases hty with
  | @spawn _ _ _ _ sig _ _ _ _ _ _ _ hQ =>
    refine ⟨_, Γ, hU, hQ, hr, fun y => ?_, fun c hc => hfut c (PCtx.eraseL_ne_none hc)⟩
    unfold PCtx.eraseL
    split <;> simp [hpv]

/-- (R-NEWC): the world gains the channel. -/
theorem CInv.newc {c : Name} {τ : Ty} {κ : Nat} {B : Proc}
    (h : CInv P.D xs τs outs Δ Pi r (.newc c τ κ B)) :
    Δ c = none ∧ CInv P.D xs τs outs (Δ.ext c (.ch τ)) Pi r B := by
  obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := h
  cases hty with
  | newc hc hQ =>
    have hle := NCtx.le_ext hc (.ch τ)
    refine ⟨hc, Γ, hU, hQ, hr.mono (fun t τ ht => ht.weaken_names (fun n σ hn => hle n σ hn)),
      hpv, fun d hd hn => ?_⟩
    obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.mp (hfut d hd)
    rw [hle d σ hσ] at hn
    cases hn

/-- (R-NEWF): the world gains the future, the body its capability. -/
theorem CInv.newf {φ : Name} {τ : Ty} {B : Proc}
    (h : CInv P.D xs τs outs Δ Pi r (.newf φ τ B)) :
    Δ φ = none ∧ CInv P.D xs τs outs (Δ.ext φ (.fut τ)) (Pi.ins (.fut φ) τ) r B := by
  obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := h
  cases hty with
  | newf hφ _ hQ =>
    have hle := NCtx.le_ext hφ (.fut τ)
    refine ⟨hφ, Γ, hU, hQ, hr.mono (fun t τ ht => ht.weaken_names (fun n σ hn => hle n σ hn)),
      fun y => ?_, fun d hd => ?_⟩
    · unfold PCtx.ins
      split
      · rename_i e
        cases e
      · exact hpv y
    · unfold PCtx.ins at hd
      by_cases e : Cap.fut d = Cap.fut φ
      · cases e
        rw [NCtx.ext_same]
        exact Option.some_ne_none _
      · simp only [e, ite_false] at hd
        intro hn
        obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.mp (hfut d hd)
        rw [hle d σ hσ] at hn
        cases hn

end Cases

section Cases2

variable {P : Program} {xs : List Var} {τs : List Ty} {outs : List Term} {Δ : NCtx}
  {Pi : PCtx} {r : List Term}

/-- (R-PROC) on a call at the head of the body, under the freshness
convention: Lemma 4(iv) after restricting the context to the body and the
tuple, for which the variant is fresh. -/
theorem CInv.proc (hP : P.Ok) (hw : World P.D Δ) (hxs : ∀ x, x ∈ Term.varsL outs → x ∈ xs)
    (hlen : xs.length = r.length) {q : Ref} {es : List Actual} {B : Proc} {ys : List Var}
    {Bq : Proc} (h : CInv P.D xs τs outs Δ Pi r (.act (.call q es) B))
    (hv : P.procVariant q ys Bq)
    (hfr : ∀ z, z ∈ ys ++ Bq.vars → z ∉ (Proc.act (.call q es) B).vars)
    (hconv : ∀ z, z ∈ ys ++ Bq.vars → z ∉ Term.varsL r)
    (hbn : ∀ c, c ∈ Bq.bn → Δ c = none ∧ c ∉ B.bn) :
    CInv P.D xs τs outs Δ Pi r (expand ys Bq es B) := by
  obtain ⟨sig, hsig, hclause⟩ := hP.procOk q ys Bq hv
  obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := h
  let ks : List Var := (Proc.act (.call q es) B).vars ++ Term.varsL r
  have htyr : Typed P.D (Obl xs outs r) (Γ.restrictL ks) Δ Pi (.act (.call q es) B) :=
    hty.restrictL (fun y hy => List.mem_append.mpr (Or.inl hy))
      (fun y hy => List.mem_append.mpr (Or.inr (Obl.sub_vars hxs hlen hy)))
  have hrr : TyL P.D Δ (Γ.restrictL ks) r τs :=
    hr.restrictL (fun y hy => List.mem_append.mpr (Or.inr hy))
  have hfrΓ : ∀ z, z ∈ ys ++ Bq.vars → Γ.restrictL ks z = none := fun z hz =>
    Ctx.restrictL_of_not_mem (fun hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact hfr z hz hm
      · exact hconv z hz hm)
  refine ⟨Γ.restrictL ks, hU.restrictL,
    lemma4_iv hw hsig hclause (fun y hy => ?_) (fun x hx => ?_) (fun c hc => ?_) htyr,
    hrr, hpv, hfut⟩
  · exact ⟨hfrΓ y (List.mem_append.mpr (Or.inl hy)), hpv y⟩
  · have hxv : x ∈ ys ++ Bq.vars :=
      List.mem_append.mpr (Or.inr (Proc.mem_vars_of_mem_bv hx))
    refine ⟨hfrΓ x hxv, hpv x, fun hxB => hfr x hxv ?_⟩
    show x ∈ (Action.call q es).vars ++ B.vars
    exact List.mem_append.mpr (Or.inr (Proc.mem_vars_of_mem_bv hxB))
  · refine ⟨(hbn c hc).1, ?_, (hbn c hc).2⟩
    cases hpi : Pi (.fut c) with
    | none => rfl
    | some σ => exact absurd (hbn c hc).1 (hfut c (by rw [hpi]; exact Option.some_ne_none σ))

/-- (R-ONCE-YES), (R-IF-YES): the answer substitution, as in Theorem 1. -/
theorem CInv.answer (hP : P.Ok) (hxs : ∀ x, x ∈ Term.varsL outs → x ∈ xs)
    (hlen : xs.length = r.length) {Γ Γ₁ : Ctx} (hU : Γ.AllU) {p : PredSym} {ū rA : List Term}
    {Ξ : Stack} {Y : List Subst} {θ : Subst} {B : Proc}
    (hq : Query P.D Δ Γ p ū Γ₁) (htrav : Trav P p ū ((rA, .nil) :: Ξ, Y))
    (hθ : IsMgu θ ū rA) (hQ : Typed P.D (Obl xs outs r) Γ₁ Δ Pi B) (hr : TyL P.D Δ Γ r τs)
    (hpv : ∀ y, Pi (.pvar y) = none) (hfut : ∀ c, Pi (.fut c) ≠ none → Δ c ≠ none) :
    CInv P.D xs τs outs Δ Pi (Term.substL θ r) (B.subst θ) := by
  obtain ⟨sig, hs, ha, e⟩ := hq
  have hinv := Trav.inv' hP (lemma5_a_sig hU hs ha) htrav
  have hans := lemma5_d_answer (hinv.1 (rA, .nil) List.mem_cons_self)
  obtain ⟨hadm, hU'⟩ := answer_adm (mguTyped P.D) hU ha hans.1 hans.2 hθ
  rw [e] at hQ
  exact ⟨_, hU', (lemma1 hadm hQ).congr_obl (Obl.act hxs hlen θ),
    hr.substL (fun t τ ht => F1 hadm (ht.weaken (Ctx.le_mark Γ _))), hpv, hfut⟩

/-- (R-IF-NO): the else branch, under the context before the query. -/
theorem CInv.ifNo {p : PredSym} {ū : List Term} {B₁ B₂ : Proc}
    (h : CInv P.D xs τs outs Δ Pi r (.ite p ū B₁ B₂)) : CInv P.D xs τs outs Δ Pi r B₂ := by
  obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := h
  cases hty with
  | ite _ _ hQ₂ => exact ⟨Γ, hU, hQ₂, hr, hpv, hfut⟩

/-- The destination of an `all` form unified with a set value of the template
type: Lemma 1, (U3), and F1 for the tuple. -/
theorem CInv.setDest (hxs : ∀ x, x ∈ Term.varsL outs → x ∈ xs) (hlen : xs.length = r.length)
    {Γ : Ctx} (hU : Γ.AllU) {d : Term} {τ : Ty} {ws : List Term} {θ : Subst} {B : Proc}
    (hd : HasTy P.D Δ Γ d (.set τ)) (hnf : τ.NameFree P.D)
    (hws : ∀ v, v ∈ ws → HasTy P.D Δ Ctx.empty v τ) (hθ : IsMgu θ [d] [.setv ws])
    (hQ : Typed P.D (Obl xs outs r) (Γ.mark d.vars) Δ Pi B) (hr : TyL P.D Δ Γ r τs)
    (hpv : ∀ y, Pi (.pvar y) = none) (hfut : ∀ c, Pi (.fut c) ≠ none → Δ c ≠ none) :
    CInv P.D xs τs outs Δ Pi (Term.substL θ r) (B.subst θ) := by
  have hs : HasTy P.D Δ Γ (.setv ws) (.set τ) := .set hws hnf
  have hadm : Admissible P.D Δ Γ θ :=
    hθ.admissible (mguTyped P.D) (TyL.cons hd .nil) (TyL.cons hs .nil)
  have hsc : ∀ x, x ∉ (Term.setv ws).vars := by
    intro x hx
    have hx' : x ∈ Term.varsL ws := hx
    obtain ⟨v, hv, hxv⟩ := Term.mem_varsL.mp hx'
    rw [(hws v hv).closed] at hxv
    cases hxv
  have e : d.subst θ = Term.setv ws := by
    rw [hθ.unif_single]
    exact Term.subst_eq_self (fun x hx => absurd hx (hsc x))
  refine ⟨_, U3_vars hU (fun x hx => ?_), (lemma1 (hadm.mark _) hQ).congr_obl (Obl.act hxs hlen θ),
    hr.substL (fun t τ ht => F1 (hadm.mark _) (ht.weaken (Ctx.le_mark Γ _))), hpv, hfut⟩
  refine List.eq_nil_iff_forall_not_mem.mpr (fun z hz => ?_)
  have hz' : z ∈ (d.subst θ).vars := (Term.mem_vars_subst d).mpr ⟨x, hx, hz⟩
  rw [e] at hz'
  exact hsc z hz'

/-- (R-ALL-DONE). -/
theorem CInv.allDone (hP : P.Ok) (hxs : ∀ x, x ∈ Term.varsL outs → x ∈ xs)
    (hlen : xs.length = r.length) {d tm : Term} {p : PredSym} {ū : List Term} {B : Proc}
    {Y : List Subst} {A : List Term} {s : Term} {θ : Subst}
    (h : CInv P.D xs τs outs Δ Pi r (.act (.all .dfs d tm p ū) B))
    (htrav : Trav P p ū ([], Y)) (hA : ∀ v, v ∈ A ↔ ∃ η, η ∈ Y ∧ v = tm.subst η)
    (hs : SetOf P (fun v => v ∈ A) s) (hθ : IsMgu θ [d] [s]) :
    CInv P.D xs τs outs Δ Pi (Term.substL θ r) (B.subst θ) := by
  obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := h
  cases hty with
  | all hq ht hg hd hnf _ hQ =>
    obtain ⟨sig, hsig, ha, e⟩ := hq
    have hinv := Trav.inv' hP (lemma5_a_sig hU hsig ha) htrav
    obtain ⟨ws, es, _, hws⟩ := hs
    rw [es] at hθ
    rw [e] at ht hg
    refine CInv.setDest hxs hlen hU hd hnf (fun v hv => ?_) hθ hQ hr hpv hfut
    obtain ⟨η, hη, ev⟩ := (hA v).mp ((hws v).mp hv)
    obtain ⟨r', hmg, hrc, hrt⟩ := hinv.2 η hη
    rw [ev]
    exact template_value (mguTyped P.D) hU ha ht hg hrc hrt hmg

/-- (R-GPU-ALL), (R-TAB-ALL). -/
theorem CInv.bulkAll (hP : P.Ok) (hxs : ∀ x, x ∈ Term.varsL outs → x ∈ xs)
    (hlen : xs.length = r.length) {kd : AllKind} {d tm : Term} {p : Ref} {ū : List Term}
    {B : Proc} {s : Term} {θ : Subst}
    (h : CInv P.D xs τs outs Δ Pi r (.act (.all kd d tm (.user p) ū) B))
    (hs : SetOf P (BulkAns P tm p.sym ū) s) (hθ : IsMgu θ [d] [s]) :
    CInv P.D xs τs outs Δ Pi (Term.substL θ r) (B.subst θ) := by
  obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := h
  cases hty with
  | all hq ht hg hd hnf _ hQ =>
    obtain ⟨sig, hsig, ha, e⟩ := hq
    obtain ⟨ws, es, _, hws⟩ := hs
    rw [es] at hθ
    rw [e] at ht hg
    refine CInv.setDest hxs hlen hU hd hnf (fun v hv => ?_) hθ hQ hr hpv hfut
    obtain ⟨ā, η, hā, hmg, ev⟩ := (hws v).mp hv
    have hāt : TyL P.D NCtx.empty Ctx.empty ā (sig.map Prod.snd) :=
      hP.bulkTyped p sig ā hsig hā
    have hāc : ∀ x, x ∉ Term.varsL ā := fun x hx => hāt.vars_dom x hx rfl
    have hāΔ : TyL P.D Δ Ctx.empty ā (sig.map Prod.snd) :=
      hāt.weaken_names (fun n σ hn => by rw [NCtx.empty_apply] at hn; cases hn)
    rw [ev]
    exact template_value (mguTyped P.D) hU ha ht hg hāc hāΔ hmg

end Cases2

/-! ### Tracked executions -/

/-- The process that a tracked call `⟨r̄ ; B⟩` represents, `B ▹ P[x̄ ↦ r̄]`. -/
abbrev rep (xs : List Var) (Pc : Proc) (r : List Term) (B : Proc) : Proc :=
  B ▹ Pc.subst (Subst.zip xs r)

/-- The `ν`-binders of the other tasks, as `TStep.local` reads them. -/
def othersOf (S : State) (i : Ident) : Name → Prop :=
  fun c => ∃ j tj, j ≠ i ∧ S.T j = some tj ∧ c ∈ tj.proc.bn

/-- A step of the tracked task `i`: an actual step of the task whose process
is represented by `⟨r̄ ; B⟩` before and by `⟨r̄θ ; B'⟩` after, the step of the
body with the substitution `θ` that it applies, and the freshness convention
for the variables it introduces. R-SPAWN keeps the tuple. (`bstep_sound`
gives the actual step from the body's step when the binders are apart.) -/
inductive OwnStep (P : Program) (i : Ident) (xs : List Var) (Pc : Proc) :
    State → List Term → Proc → Label → State → List Term → Proc → Prop where
  | «local» {S : State} {r : List Term} {B : Proc} {s : Status} {ℓ : Label} {θ : Subst}
      {zs : List Var} {ns : List Name} {Φ' : FStore} {M' : MBoxes} {B' : Proc} {s' : Status} :
      S.T i = some ⟨rep xs Pc r B, s⟩ →
      BStep P (othersOf S i) S.Φ S.M ⟨B, s⟩ ℓ θ zs ns Φ' M' ⟨B', s'⟩ →
      LStep P (othersOf S i) S.Φ S.M ⟨rep xs Pc r B, s⟩ ℓ Φ' M'
        ⟨rep xs Pc (Term.substL θ r) B', s'⟩ →
      (∀ z, z ∈ zs → z ∉ Term.varsL r) →
      OwnStep P i xs Pc S r B ℓ
        ⟨Φ', M', setAt S.T i (some ⟨rep xs Pc (Term.substL θ r) B', s'⟩)⟩ (Term.substL θ r) B'
  | spawn {S : State} {r : List Term} {q : Ref} {es : List Actual} {B : Proc} {j : Ident} :
      S.T i = some ⟨rep xs Pc r (.act (.spawn q es) B), .run⟩ → S.T j = none →
      OwnStep P i xs Pc S r (.act (.spawn q es) B) .tau
        ⟨S.Φ, S.M, setAt (setAt S.T i (some ⟨rep xs Pc r B, .run⟩)) j
          (some ⟨.act (.call q es) .nil, .run⟩)⟩ r B

/-- A step of the tracked task is a step of the state. -/
theorem OwnStep.tstep {P : Program} {i : Ident} {xs : List Var} {Pc : Proc} {S S' : State}
    {r r' : List Term} {B B' : Proc} {ℓ : Label} (h : OwnStep P i xs Pc S r B ℓ S' r' B') :
    TStep P S ℓ i S' := by
  cases h with
  | «local» hi _ hl _ => exact .local hi hl
  | spawn hi hj => exact .spawn hi hj

/-- A **tracked execution prefix**: steps of other tasks, and steps of `i`
that carry the tracked call along. -/
inductive TExec (P : Program) (i : Ident) (xs : List Var) (Pc : Proc) :
    State → List Term → Proc → State → List Term → Proc → Prop where
  | refl {S : State} {r : List Term} {B : Proc} : TExec P i xs Pc S r B S r B
  | other {S S₁ S₂ : State} {ℓ : Label} {j : Ident} {r r₂ : List Term} {B B₂ : Proc} :
      TStep P S ℓ j S₁ → j ≠ i → TExec P i xs Pc S₁ r B S₂ r₂ B₂ →
      TExec P i xs Pc S r B S₂ r₂ B₂
  | own {S S₁ S₂ : State} {ℓ : Label} {r r₁ r₂ : List Term} {B B₁ B₂ : Proc} :
      OwnStep P i xs Pc S r B ℓ S₁ r₁ B₁ → TExec P i xs Pc S₁ r₁ B₁ S₂ r₂ B₂ →
      TExec P i xs Pc S r B S₂ r₂ B₂

/-- A tracked execution prefix is an execution prefix. -/
theorem TExec.star {P : Program} {i : Ident} {xs : List Var} {Pc : Proc} {S S' : State}
    {r r' : List Term} {B B' : Proc} (h : TExec P i xs Pc S r B S' r' B') :
    Star (fun S₁ S₂ => ∃ ℓ, Step P S₁ ℓ (some S₂)) S S' := by
  induction h with
  | refl => exact .refl
  | other hs _ _ ih => exact Star.trans (Star.single ⟨_, .task hs⟩) ih
  | own ho _ ih => exact Star.trans (Star.single ⟨_, .task ho.tstep⟩) ih

theorem Proc.bn_sub_thread (Q : Proc) (c : Name) : ∀ (B : Proc), c ∈ B.bn → c ∈ (B ▹ Q).bn
  | .nil, h => absurd h List.not_mem_nil
  | .act _ B, h => Proc.bn_sub_thread Q c B h
  | .ite _ _ B₁ B₂, h => by
    have h' : c ∈ B₁.bn ++ B₂.bn := h
    show c ∈ (B₁ ▹ Q).bn ++ (B₂ ▹ Q).bn
    rcases List.mem_append.mp h' with h | h
    · exact List.mem_append.mpr (Or.inl (Proc.bn_sub_thread Q c B₁ h))
    · exact List.mem_append.mpr (Or.inr (Proc.bn_sub_thread Q c B₂ h))
  | .par _ _, h => h
  | .newc d _ _ B, h => by
    have h' : c ∈ d :: B.bn := h
    show c ∈ d :: (B ▹ Q).bn
    rcases List.mem_cons.mp h' with e | h
    · exact List.mem_cons.mpr (Or.inl e)
    · exact List.mem_cons_of_mem d (Proc.bn_sub_thread Q c B h)
  | .newf d _ B, h => by
    have h' : c ∈ d :: B.bn := h
    show c ∈ d :: (B ▹ Q).bn
    rcases List.mem_cons.mp h' with e | h
    · exact List.mem_cons.mpr (Or.inl e)
    · exact List.mem_cons_of_mem d (Proc.bn_sub_thread Q c B h)
  | .ex _ _ B, h => Proc.bn_sub_thread Q c B h
  | .recvc _ _ _ B, h => Proc.bn_sub_thread Q c B h
  | .on _ _ _ B₁ B₂, h => by
    have h' : c ∈ B₁.bn ++ B₂.bn := h
    show c ∈ (B₁ ▹ Q).bn ++ (B₂ ▹ Q).bn
    rcases List.mem_append.mp h' with h | h
    · exact List.mem_append.mpr (Or.inl (Proc.bn_sub_thread Q c B₁ h))
    · exact List.mem_append.mpr (Or.inr (Proc.bn_sub_thread Q c B₂ h))
  | .newce d dp dm _ _ B, h => by
    have h' : c ∈ d :: dp :: dm :: B.bn := h
    show c ∈ d :: dp :: dm :: (B ▹ Q).bn
    rcases List.mem_cons.mp h' with e | h
    · exact List.mem_cons.mpr (Or.inl e)
    · rcases List.mem_cons.mp h with e | h
      · exact List.mem_cons_of_mem d (List.mem_cons.mpr (Or.inl e))
      · rcases List.mem_cons.mp h with e | h
        · exact List.mem_cons_of_mem d (List.mem_cons_of_mem dp (List.mem_cons.mpr (Or.inl e)))
        · exact List.mem_cons_of_mem d (List.mem_cons_of_mem dp
            (List.mem_cons_of_mem dm (Proc.bn_sub_thread Q c B h)))

/-- The induction invariant: the state is well-typed under `Δ`, task `i`
stands at the represented process, and the invariant of the sketch holds
under the same world, which extends the entry world `Δ₀`. -/
def TGood (P : Program) (i : Ident) (xs : List Var) (τs : List Ty) (outs : List Term) (Pc : Proc)
    (Δ₀ : NCtx) (S : State) (r : List Term) (B : Proc) : Prop :=
  ∃ (Δ : NCtx) (Pis : Ident → PCtx) (Pi : PCtx) (s : Status), Δ₀.Le Δ ∧ WTW P Δ S Pis ∧
    S.T i = some ⟨rep xs Pc r B, s⟩ ∧ CInv P.D xs τs outs Δ Pi r B

section Exec

variable {P : Program} {i : Ident} {xs : List Var} {τs : List Ty} {outs : List Term}
  {Pc : Proc}

/-- The invariant moved to a larger world, for a body whose task is typed there. -/
theorem CInv.weaken_task {Δ Δ' : NCtx} {Pi : PCtx} {r : List Term} {B : Proc}
    (h : CInv P.D xs τs outs Δ Pi r B) (hle : Δ.Le Δ') {M : MBoxes} {Pi' : PCtx} {s : Status}
    (ht : TaskTyped P Δ' M Pi' ⟨rep xs Pc r B, s⟩) : CInv P.D xs τs outs Δ' Pi r B :=
  h.weaken hle (fun c hc => ht.bn_fresh c (Proc.bn_sub_thread _ c B hc))

/-- A step of another task keeps the invariant. -/
theorem TGood.other (hP : P.Ok) {S S' : State} {r : List Term} {B : Proc}
    {Δ₀ : NCtx} (h : TGood P i xs τs outs Pc Δ₀ S r B) {ℓ : Label} {j : Ident}
    (hs : TStep P S ℓ j S') (hj : j ≠ i) : TGood P i xs τs outs Pc Δ₀ S' r B := by
  obtain ⟨Δ, Pis, Pi, s, hle₀, hw, hi, hinv⟩ := h
  obtain ⟨Δ', hle, Pis', hw'⟩ := tstep_preserves' hP hw hs
  have hi' := TStep.other_unchanged hi hs hj
  exact ⟨Δ', Pis', Pi, s, fun n σ hn => hle n σ (hle₀ n σ hn), hw', hi',
    hinv.weaken_task hle (hw'.tasks i _ hi')⟩

end Exec

section Own

variable {P : Program} {i : Ident} {xs : List Var} {τs : List Ty} {outs : List Term}
  {Pc : Proc}

/-- An actual step of the task to a represented process, with the invariant
of its body: Theorem 1 gives the world of the new state. -/
theorem TGood.of_lstep (hP : P.Ok) {Δ₀ Δ : NCtx} (h₀ : Δ₀.Le Δ) {Φ : FStore} {M : MBoxes}
    {T : Tasks} {Pis : Ident → PCtx} (hw : WTW P Δ ⟨Φ, M, T⟩ Pis) {t : Task} {ℓ : Label}
    {Φ' : FStore} {M' : MBoxes} {r : List Term} {B : Proc} {s' : Status} {Pi : PCtx}
    (hi : T i = some t)
    (hl : LStep P (othersOf ⟨Φ, M, T⟩ i) Φ M t ℓ Φ' M' ⟨rep xs Pc r B, s'⟩)
    (hc : CInv P.D xs τs outs Δ Pi r B) :
    TGood P i xs τs outs Pc Δ₀ ⟨Φ', M', setAt T i (some ⟨rep xs Pc r B, s'⟩)⟩ r B := by
  obtain ⟨Δ', hle, Pis', hw'⟩ := lstep_preserves' hP hw hi hl
  have hi' : (setAt T i (some ⟨rep xs Pc r B, s'⟩)) i = some ⟨rep xs Pc r B, s'⟩ := by
    simp [setAt]
  exact ⟨Δ', Pis', Pi, s', fun n σ hn => hle n σ (h₀ n σ hn), hw', hi',
    hc.weaken_task hle (hw'.tasks i _ hi')⟩

/-- **A step of the tracked task keeps the invariant**, rule by rule. -/
theorem TGood.own (hP : P.Ok) (hxs : ∀ x, x ∈ Term.varsL outs → x ∈ xs)
    (hlenτ : xs.length = τs.length) {S S' : State} {r r' : List Term} {B B' : Proc}
    {ℓ : Label} {Δ₀ : NCtx} (h : TGood P i xs τs outs Pc Δ₀ S r B)
    (ho : OwnStep P i xs Pc S r B ℓ S' r' B') : TGood P i xs τs outs Pc Δ₀ S' r' B' := by
  obtain ⟨Φ, M, T⟩ := S
  obtain ⟨Δ, Pis, Pi, s₀, hle₀, hw, _, hinv⟩ := h
  have hlen : xs.length = r.length := by
    obtain ⟨_, _, _, hr, _⟩ := hinv
    rw [hlenτ, hr.length]
  cases ho with
  | @spawn q es _ j hi hj =>
    have hs : TStep P ⟨Φ, M, T⟩ .tau i _ := .spawn hi hj
    obtain ⟨Δ', hle, Pis', hw'⟩ := tstep_preserves' hP hw hs
    obtain ⟨ws, hinv'⟩ := CInv.spawn hinv
    have hij : i ≠ j := fun e => by
      have hi₁ : T i = some ⟨rep xs Pc r (.act (.spawn q es) B'), .run⟩ := hi
      have hj₁ : T j = none := hj
      rw [← e, hi₁] at hj₁
      cases hj₁
    have hi' : (setAt (setAt T i (some ⟨rep xs Pc r B', .run⟩)) j
        (some ⟨.act (.call q es) .nil, .run⟩)) i = some ⟨rep xs Pc r B', .run⟩ := by
      simp [setAt, hij]
    exact ⟨Δ', Pis', _, _, fun n σ hn => hle n σ (hle₀ n σ hn), hw', hi',
      hinv'.weaken_task hle (hw'.tasks i _ hi')⟩
  | «local» hi hb hl hconv =>
    have hne : T i ≠ none := by
      have hi₁ : T i = some _ := hi
      intro e
      rw [hi₁] at e
      cases e
    cases hb with
    | @newc c τ κ _ hun hoth =>
      obtain ⟨hc, hinv'⟩ := CInv.newc hinv
      obtain ⟨Γ, hU, hty⟩ := (hw.tasks i _ hi).proc
      have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.newc c τ κ (rep xs Pc r B')) := hty
      cases hty' with
      | newc _ hQ =>
        rw [Term.substL_empty]
        refine ⟨Δ.ext c (.ch τ), Pis, Pi, .run,
          fun n σ hn => NCtx.le_ext hc _ n σ (hle₀ n σ hn), hw.new_chan hne hun hoth τ κ (TaskTyped.run ⟨Γ, hU, hQ⟩), by simp [setAt], hinv'⟩
    | @newf φ τ _ hun hoth =>
      obtain ⟨hφ, hinv'⟩ := CInv.newf hinv
      obtain ⟨Γ, hU, hty⟩ := (hw.tasks i _ hi).proc
      have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.newf φ τ (rep xs Pc r B')) := hty
      cases hty' with
      | newf _ _ hQ =>
        rw [Term.substL_empty]
        refine ⟨Δ.ext φ (.fut τ), _, _, .run,
          fun n σ hn => NCtx.le_ext hφ _ n σ (hle₀ n σ hn), hw.new_fut hne hun hoth τ (TaskTyped.run ⟨Γ, hU, hQ⟩), by simp [setAt], hinv'⟩
    | @ex x τ B₁ x' h₁ h₂ =>
      exact TGood.of_lstep hP hle₀ hw hi hl
        (CInv.ex hxs hlen hinv h₁ h₂ (hconv x' (List.mem_singleton.mpr rfl)))
    | unify hθ => exact TGood.of_lstep hP hle₀ hw hi hl (CInv.unify hxs hlen hinv hθ)
    | send _ _ _ =>
      exact TGood.of_lstep hP hle₀ hw hi hl (by rw [Term.substL_empty]; exact CInv.send hinv)
    | sendBlk _ _ => exact TGood.of_lstep hP hle₀ hw hi hl (by rw [Term.substL_empty]; exact hinv)
    | out _ _ =>
      exact TGood.of_lstep hP hle₀ hw hi hl (by rw [Term.substL_empty]; exact CInv.send hinv)
    | @recv c x B₁ v q κ hc =>
      obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := hinv
      cases hty with
      | recv hk _ hx _ _ hQ =>
        cases hk with
        | chan hΔc =>
          obtain ⟨τ₀, hΔ₀, _, hold⟩ := hw.mbox c (v :: q) κ hc
          have e₀ := Ty.ch.inj (Option.some.inj (hΔ₀.symm.trans hΔc))
          have hv := hold v List.mem_cons_self
          rw [e₀] at hv
          exact TGood.of_lstep hP hle₀ hw hi hl (CInv.value hxs hlen hU hx hQ hr hpv hfut hv)
    | recvEmpty _ => exact TGood.of_lstep hP hle₀ hw hi hl (by rw [Term.substL_empty]; exact hinv)
    | @inp c x B₁ v τ' he hv =>
      obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := hinv
      cases hty with
      | recv hk _ hx _ _ hQ =>
        cases hk with
        | chan hΔc =>
          have e₀ := Ty.ch.inj (Option.some.inj ((hw.agree c _ he).symm.trans hΔc))
          rw [e₀] at hv
          have hv' : HasTy P.D Δ Ctx.empty v _ :=
            hv.weaken_names (fun n σ hn => by rw [NCtx.empty_apply] at hn; cases hn)
          exact TGood.of_lstep hP hle₀ hw hi hl (CInv.value hxs hlen hU hx hQ hr hpv hfut hv')
    | bind _ _ =>
      exact TGood.of_lstep hP hle₀ hw hi hl (by rw [Term.substL_empty]; exact CInv.bind hinv)
    | @waitReady φ x B₁ v hφ =>
      obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := hinv
      cases hty with
      | wait hk _ hx _ hQ =>
        cases hk with
        | fut hΔφ =>
          obtain ⟨τ₀, hΔ₀, hval⟩ := hw.store φ _ hφ
          have e₀ := Ty.fut.inj (Option.some.inj (hΔ₀.symm.trans hΔφ))
          have hv := hval v rfl
          rw [e₀] at hv
          exact TGood.of_lstep hP hle₀ hw hi hl (CInv.value hxs hlen hU hx hQ hr hpv hfut hv)
    | waitSusp _ => exact TGood.of_lstep hP hle₀ hw hi hl (by rw [Term.substL_empty]; exact hinv)
    | wakeF _ _ => exact TGood.of_lstep hP hle₀ hw hi hl (by rw [Term.substL_empty]; exact hinv)
    | wakeC _ _ => exact TGood.of_lstep hP hle₀ hw hi hl (by rw [Term.substL_empty]; exact hinv)
    | wakeB _ _ => exact TGood.of_lstep hP hle₀ hw hi hl (by rw [Term.substL_empty]; exact hinv)
    | proc hv hfr hbn =>
      exact TGood.of_lstep hP hle₀ hw hi hl (by
        rw [Term.substL_empty]
        exact CInv.proc hP hw.world hxs hlen hinv hv hfr hconv
          (fun c hc => ⟨hw.unalloc_none (hbn c hc).1, (hbn c hc).2⟩))
    | query _ => exact TGood.of_lstep hP hle₀ hw hi hl (by rw [Term.substL_empty]; exact hinv)
    | search _ _ => exact TGood.of_lstep hP hle₀ hw hi hl (by rw [Term.substL_empty]; exact hinv)
    | @onceYes p ū B₁ rA Ξ A θ hθ =>
      obtain ⟨p', ū', ot, Y, hqf, htrav, _⟩ := (hw.tasks i _ hi).inv _ _ rfl
      cases hqf
      obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := hinv
      cases hty with
      | once hq hQ =>
        exact TGood.of_lstep hP hle₀ hw hi hl (CInv.answer hP hxs hlen hU hq htrav hθ hQ hr hpv hfut)
    | @ifYes p ū B₁ B₂ rA Ξ A θ hθ =>
      obtain ⟨p', ū', ot, Y, hqf, htrav, _⟩ := (hw.tasks i _ hi).inv _ _ rfl
      cases hqf
      obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := hinv
      cases hty with
      | ite hq hQ₁ _ =>
        exact TGood.of_lstep hP hle₀ hw hi hl (CInv.answer hP hxs hlen hU hq htrav hθ hQ₁ hr hpv hfut)
    | ifNo => exact TGood.of_lstep hP hle₀ hw hi hl (by rw [Term.substL_empty]; exact CInv.ifNo hinv)
    | allAns _ => exact TGood.of_lstep hP hle₀ hw hi hl (by rw [Term.substL_empty]; exact hinv)
    | @allDone d tm p ū B₁ A s θ hs hθ =>
      obtain ⟨p', ū', ot, Y, hqf, htrav, hm⟩ := (hw.tasks i _ hi).inv _ _ rfl
      cases hqf
      exact TGood.of_lstep hP hle₀ hw hi hl (CInv.allDone hP hxs hlen hinv htrav hm hs hθ)
    | bulkAll _ hs hθ => exact TGood.of_lstep hP hle₀ hw hi hl (CInv.bulkAll hP hxs hlen hinv hs hθ)

/-- Along a tracked execution prefix the invariant holds. -/
theorem TExec.good (hP : P.Ok) (hxs : ∀ x, x ∈ Term.varsL outs → x ∈ xs)
    (hlenτ : xs.length = τs.length) {S S' : State} {r r' : List Term} {B B' : Proc}
    {Δ₀ : NCtx} (h : TExec P i xs Pc S r B S' r' B') (hg : TGood P i xs τs outs Pc Δ₀ S r B) :
    TGood P i xs τs outs Pc Δ₀ S' r' B' := by
  induction h with
  | refl => exact hg
  | other hs hj _ ih => exact ih (hg.other hP hs hj)
  | own ho _ ih => exact ih (hg.own hP hxs hlenτ ho)

end Own

/-! ### The corollary -/

/-- A substitution that maps variables only to themselves. -/
def Subst.IdLike (σ : Subst) : Prop := ∀ x t, σ x = some t → t = .var x

theorem Subst.IdLike.app {σ : Subst} (h : σ.IdLike) (x : Var) : σ.app x = .var x := by
  unfold Subst.app
  cases hx : σ x with
  | none => rfl
  | some t => simp [h x t hx]

theorem Subst.IdLike.erase {σ : Subst} (h : σ.IdLike) (y : Var) : (σ.erase y).IdLike := by
  intro x t hx
  unfold Subst.erase at hx
  split at hx
  · cases hx
  · exact h x t hx

theorem Subst.IdLike.under {σ : Subst} (h : σ.IdLike) (a : Action) : (σ.under a).IdLike := by
  unfold Subst.under
  cases a.bv with
  | none => exact h
  | some y => exact h.erase y

theorem Term.subst_idLike {σ : Subst} (h : σ.IdLike) (t : Term) : t.subst σ = t := by
  rw [Term.subst_congr (θ' := Subst.empty) t (fun x _ => by rw [h.app x]; rfl), Term.subst_empty]

theorem Term.substL_idLike {σ : Subst} (h : σ.IdLike) (ts : List Term) :
    Term.substL σ ts = ts := by
  rw [Term.substL_congr (θ' := Subst.empty) ts (fun x _ => by rw [h.app x]; rfl),
    Term.substL_empty]

theorem Action.subst_idLike {σ : Subst} (h : σ.IdLike) : ∀ a : Action, a.subst σ = a
  | .send k t => by simp [Action.subst, Term.subst_idLike h]
  | .recv k x => by simp [Action.subst, Term.subst_idLike h]
  | .unify t₁ t₂ => by simp [Action.subst, Term.subst_idLike h]
  | .bind w t => by simp [Action.subst, Term.subst_idLike h]
  | .wait k x => by simp [Action.subst, Term.subst_idLike h]
  | .call q args => by
    simp only [Action.subst]
    congr 1
    exact List.map_id'' (fun e => by cases e <;> simp [Actual.subst, Term.subst_idLike h]) args
  | .spawn q args => by
    simp only [Action.subst]
    congr 1
    exact List.map_id'' (fun e => by cases e <;> simp [Actual.subst, Term.subst_idLike h]) args
  | .once p ū => by simp [Action.subst, Term.substL_idLike h]
  | .all kd d t p ū => by simp [Action.subst, Term.subst_idLike h, Term.substL_idLike h]
  | .sendc k t ws => by simp [Action.subst, Term.subst_idLike h]
  | .group w q args => by
    simp only [Action.subst]
    congr 1
    exact List.map_id'' (fun e => by cases e <;> simp [Actual.subst, Term.subst_idLike h]) args

theorem Proc.subst_idLike : ∀ (P : Proc) {σ : Subst}, σ.IdLike → P.subst σ = P
  | .nil, _, _ => rfl
  | .act a P, σ, h => by
    show Proc.act (a.subst σ) (P.subst (σ.under a)) = _
    rw [Action.subst_idLike h, Proc.subst_idLike P (h.under a)]
  | .ite p ū P Q, σ, h => by
    show Proc.ite p (Term.substL σ ū) (P.subst σ) (Q.subst σ) = _
    rw [Term.substL_idLike h, Proc.subst_idLike P h, Proc.subst_idLike Q h]
  | .par P Q, σ, h => by
    show Proc.par (P.subst σ) (Q.subst σ) = _
    rw [Proc.subst_idLike P h, Proc.subst_idLike Q h]
  | .newc c τ κ P, σ, h => by
    show Proc.newc c τ κ (P.subst σ) = _
    rw [Proc.subst_idLike P h]
  | .newf φ τ P, σ, h => by
    show Proc.newf φ τ (P.subst σ) = _
    rw [Proc.subst_idLike P h]
  | .ex x τ P, σ, h => by
    show Proc.ex x τ (P.subst (σ.erase x)) = _
    rw [Proc.subst_idLike P (h.erase x)]
  | .recvc k x ys P, σ, h => by
    show Proc.recvc (k.subst σ) x ys (P.subst (σ.erase x)) = _
    rw [Term.subst_idLike h, Proc.subst_idLike P (h.erase x)]
  | .on k x ys P Q, σ, h => by
    show Proc.on (k.subst σ) x ys (P.subst (σ.erase x)) (Q.subst σ) = _
    rw [Term.subst_idLike h, Proc.subst_idLike P (h.erase x), Proc.subst_idLike Q h]
  | .newce c cp cm τ κ P, σ, h => by
    show Proc.newce c cp cm τ κ (P.subst σ) = _
    rw [Proc.subst_idLike P h]

/-- `[x̄ ↦ x̄]` is the identity: before R-PROC the task is `q(ē) . P[x̄ ↦ x̄]`. -/
theorem Subst.zip_vars_idLike : ∀ xs : List Var, (Subst.zip xs (xs.map Term.var)).IdLike
  | [] => fun _ _ h => by cases h
  | y :: ys => by
    intro x t hx
    have hx' : ((Subst.zip ys (ys.map Term.var)).upd y (.var y)) x = some t := hx
    unfold Subst.upd at hx'
    by_cases e : x = y
    · simp only [e, ite_true] at hx'
      rw [← Option.some.inj hx', e]
    · simp only [e, ite_false] at hx'
      exact Subst.zip_vars_idLike ys x t hx'

theorem Subst.zip_mem_left : ∀ (xs : List Var) (r : List Term) {x : Var} {t : Term},
    Subst.zip xs r x = some t → x ∈ xs
  | [], [], _, _, h => by cases h
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | y :: ys, u :: us, x, t, h => by
    have h' : ((Subst.zip ys us).upd y u) x = some t := h
    unfold Subst.upd at h'
    by_cases e : x = y
    · exact List.mem_cons.mpr (Or.inl e)
    · simp only [e, ite_false] at h'
      exact List.mem_cons_of_mem y (Subst.zip_mem_left ys us h')

/-- The return map takes an entry variable of type `τ` to a term of type `τ`. -/
theorem Subst.zip_typed {D : Decls} {Δ Δ₀ : NCtx} {Γ Γ₀ : Ctx} :
    ∀ {xs : List Var} {r : List Term} {τs : List Ty},
      TyL D Δ Γ r τs → TyL D Δ₀ Γ₀ (xs.map Term.var) τs →
      ∀ {x : Var} {t : Term} {τ : Ty} {m : Mode},
        Subst.zip xs r x = some t → Γ₀ x = some (τ, m) → HasTy D Δ Γ t τ
  | [], r, _, _, _, x, t, _, _, hz, _ => by
    cases r <;> exact absurd hz (by simp [Subst.zip, Subst.empty])
  | y :: ys, r, τs, hr, hx, x, t, τ, m, hz, hΓ => by
    cases hx with
    | cons hy hys =>
      cases hr with
      | @cons u τy us τs' hu hus =>
        have hz' : ((Subst.zip ys us).upd y u) x = some t := hz
        unfold Subst.upd at hz'
        by_cases e : x = y
        · simp only [e, ite_true] at hz'
          rw [← Option.some.inj hz']
          cases hy with
          | var hy' =>
            rw [e] at hΓ
            rw [hy'] at hΓ
            cases hΓ
            exact hu
        · simp only [e, ite_false] at hz'
          exact Subst.zip_typed hus hys hz' hΓ

/-- Substitution into another context. -/
theorem HasTy.subst_ctx {D : Decls} {Δ : NCtx} {Γ₀ Γ : Ctx} {t : Term} {τ : Ty}
    (h : HasTy D Δ Γ₀ t τ) {σ : Subst}
    (hσ : ∀ z, z ∈ t.vars → ∀ τ' m, Γ₀ z = some (τ', m) → HasTy D Δ Γ (σ.app z) τ') :
    HasTy D Δ Γ (t.subst σ) τ := by
  induction h with
  | @var Γ₀ x τ m h =>
    simp only [Term.subst]
    exact hσ x (by simp [Term.vars]) τ m h
  | const h => exact .const h
  | @con Γ₀ g args τs δ targs hs hl _ ih =>
    simp only [Term.subst]
    refine .con hs (by simpa using hl) (fun p hp => ?_)
    rw [Term.substL_eq_map, List.zip_map_left] at hp
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
    exact ih p₀ hp₀ (fun z hz => hσ z (by
      simp only [Term.vars]
      exact Term.mem_varsL.mpr ⟨p₀.1, (List.of_mem_zip hp₀).1, hz⟩))
  | chan h => exact .chan h
  | fut h => exact .fut h
  | sndEnd h => exact .sndEnd h
  | rcvEnd h => exact .rcvEnd h
  | @set Γ₀ vs τ h hnf _ =>
    simp only [Term.subst]
    have e : Term.substL σ vs = vs := Term.substL_eq_self (fun x hx => by
      obtain ⟨v, hv, hxv⟩ := Term.mem_varsL.mp hx
      exact absurd rfl ((h v hv).vars_dom x hxv))
    rw [e]
    exact .set h hnf

theorem pOuts_vars_sub : ∀ (sig : List ParamTy) (es : List Actual) (x : Var),
    x ∈ Term.varsL (pOuts sig es) → x ∈ Actual.varsL es
  | [], es, x, h => by cases es <;> simp [pOuts, Term.varsL] at h
  | _ :: _, [], x, h => by simp [pOuts, Term.varsL] at h
  | p :: sig, e :: es, x, h => by
    have ih := pOuts_vars_sub sig es x
    cases p with
    | val m τ =>
      cases m with
      | out =>
        cases e with
        | tm t =>
          simp only [pOuts, Term.varsL, List.mem_append] at h
          simp only [Actual.varsL, Actual.vars, List.mem_append]
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (ih h)
        | cap w =>
          simp only [pOuts] at h
          simp only [Actual.varsL, Actual.vars, List.nil_append]
          exact ih h
      | inp =>
        simp only [pOuts] at h
        simp only [Actual.varsL, List.mem_append]
        exact Or.inr (ih h)
    | prom τ =>
      simp only [pOuts] at h
      simp only [Actual.varsL, List.mem_append]
      exact Or.inr (ih h)

theorem Ctx.AllU.isG_false {Γ : Ctx} (h : Γ.AllU) (x : Var) : Γ.isG x = false := by
  unfold Ctx.isG
  cases hx : Γ x with
  | none => rfl
  | some p =>
    obtain ⟨τ, m⟩ := p
    rw [h x τ m hx]

/-- **Corollary 1.1 (Ground outputs on normal return).** The entry
configuration `Δ ⊢ S` has task `i` in status `run` with process `q(ē) . P`,
typed under an all-`ᵘ` context `Γ` whose domain the entry variables `x̄ : τ̄`
enumerate. For every tracked execution prefix from `⟨x̄ ; q(ē) . 0⟩` that
returns, at `⟨r̄ₙ ; 0⟩`, with any steps of other tasks interleaved:

* the final state is well-typed under a world `Δ'` that extends `Δ`, and the
  task stands at `P[x̄ ↦ r̄ₙ]`;
* with the return map `θ = [x̄ ↦ r̄ₙ]`, every output actual `u ∈ out(ē)` gives
  a variable-free `uθ`, of the type `u` has, under `Δ'`;
* `θ` realizes the post-call context `Γ ⊕ g(out(ē))` under `Δ'`.

No maximality is assumed. This form takes any execution along which the
invariant `TGood` holds (`hpres`): tracked executions (`corollary1_1`), and
those that also rename the tuple apart (`Lifting.lean`). -/
theorem corollary1_1_of {P : Program} {Δ : NCtx} {S : State} {Pis : Ident → PCtx}
    (hw : WTW P Δ S Pis) {i : Ident} {q : Ref} {es : List Actual} {Pc : Proc}
    {xs : List Var} {τs : List Ty} {Γ : Ctx} (hU : Γ.AllU)
    (hi : S.T i = some ⟨.act (.call q es) Pc, .run⟩)
    (hty : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.call q es) Pc))
    (hdom : ∀ x, Γ x ≠ none ↔ x ∈ xs) (hxτ : TyL P.D Δ Γ (xs.map Term.var) τs)
    {sig : List ParamTy} (hsig : P.D.HasProcSig q sig)
    {Sₙ : State} {rₙ : List Term}
    (hpres : ∀ {outs : List Term} {Δ₀ : NCtx}, (∀ x, x ∈ Term.varsL outs → x ∈ xs) →
      TGood P i xs τs outs Pc Δ₀ S (xs.map Term.var) (.act (.call q es) .nil) →
      TGood P i xs τs outs Pc Δ₀ Sₙ rₙ .nil) :
    ∃ Δ' : NCtx, Δ.Le Δ' ∧ WT P Δ' Sₙ ∧
      (∃ s, Sₙ.T i = some ⟨Pc.subst (Subst.zip xs rₙ), s⟩) ∧
      (∀ u, u ∈ pOuts sig es → (u.subst (Subst.zip xs rₙ)).vars = [] ∧
        ∀ τ, HasTy P.D Δ Γ u τ → HasTy P.D Δ' Ctx.empty (u.subst (Subst.zip xs rₙ)) τ) ∧
      ∃ Γ' : Ctx, Realizes P.D Δ' PCtx.empty (Subst.zip xs rₙ)
        (Γ.mark (Term.varsL (pOuts sig es))) Γ' := by
  -- the entry
  have hlenτ : xs.length = τs.length := by simpa using hxτ.length
  cases hty with
  | @call _ _ _ _ sig' _ _ hs ha hnd hcaps _ =>
    have e := Decls.HasProcSig.unique hs hsig
    subst e
    have hxs : ∀ x, x ∈ Term.varsL (pOuts sig' es) → x ∈ xs := fun x hx =>
      (hdom x).mp (ha.vars_dom x (pOuts_vars_sub sig' es x hx))
    let Pi₀ : PCtx := fun w => if w ∈ ((pCaps sig' es).map Prod.fst) then Pis i w else none
    have hid := Subst.zip_vars_idLike xs
    have hcall : Typed P.D (Obl xs (pOuts sig' es) (xs.map Term.var)) Γ Δ Pi₀ (.act (.call q es) .nil) := by
      refine .call hs ha hnd (fun w τ hw' => ?_) (.nil (fun x hx => ?_) (fun w => ?_))
      · have hm : w ∈ ((pCaps sig' es).map Prod.fst) := List.mem_map.mpr ⟨(w, τ), hw', rfl⟩
        simp only [Pi₀, hm, ite_true]
        exact hcaps w τ hw'
      · obtain ⟨y, hy, hxy⟩ := hx
        rw [hid.app y] at hxy
        have hxy' : x = y := by simpa [Term.vars] using hxy
        rw [hxy']
        have hyΓ : Γ y ≠ none := (hdom y).mpr (hxs y hy)
        unfold Ctx.isG Ctx.mark
        cases hΓy : Γ y with
        | none => exact absurd hΓy hyΓ
        | some p => simp [hy]
      · unfold PCtx.eraseL
        split
        · rfl
        · rename_i hn
          simp [Pi₀, hn]
    have hinv₀ : CInv P.D xs τs (pOuts sig' es) Δ Pi₀ (xs.map Term.var) (.act (.call q es) .nil) := by
      refine ⟨Γ, hU, hcall, hxτ, fun y => ?_, fun c hc => ?_⟩
      · simp only [Pi₀]
        split
        · exact hw.pvar_none i y
        · rfl
      · simp only [Pi₀] at hc
        split at hc
        · cases hp : Pis i (.fut c) with
          | none => exact absurd hp hc
          | some τ =>
            rw [(hw.own_fut hp).2]
            exact Option.some_ne_none _
        · exact absurd rfl hc
    have hi₀ : S.T i = some ⟨rep xs Pc (xs.map Term.var) (.act (.call q es) .nil), .run⟩ := by
      show S.T i = some ⟨.act (.call q es) (Pc.subst (Subst.zip xs (xs.map Term.var))), .run⟩
      rw [Proc.subst_idLike Pc hid]
      exact hi
    have hg₀ : TGood P i xs τs (pOuts sig' es) Pc Δ S (xs.map Term.var) (.act (.call q es) .nil) :=
      ⟨Δ, Pis, Pi₀, .run, NCtx.Le.refl Δ, hw, hi₀, hinv₀⟩
    -- the return
    obtain ⟨Δ', Pis', Pi, s, hle, hw', hiₙ, hinv⟩ := hpres hxs hg₀
    obtain ⟨Γ', hU', htyₙ, hr, _, _⟩ := hinv
    have hlenₙ : xs.length = rₙ.length := by rw [hlenτ, hr.length]
    have hObl : ∀ z, ¬ Obl xs (pOuts sig' es) rₙ z := by
      cases htyₙ with
      | nil hO _ =>
        intro z hz
        have h₁ := hO z hz
        rw [hU'.isG_false z] at h₁
        cases h₁
    have hlook : ∀ x, x ∈ xs → ∃ t, Subst.zip xs rₙ x = some t ∧ (Subst.zip xs rₙ).app x = t :=
      fun x hx => by
        obtain ⟨t, ht⟩ := Subst.zip_isSome xs rₙ hx hlenₙ
        exact ⟨t, ht, by simp [Subst.app, ht]⟩
    have hclosed : ∀ x, x ∈ Term.varsL (pOuts sig' es) → ∀ z, z ∉ ((Subst.zip xs rₙ).app x).vars :=
      fun x hx z hz => hObl z ⟨x, hx, hz⟩
    have htyped : ∀ x τ m, Γ x = some (τ, m) → HasTy P.D Δ' Γ' ((Subst.zip xs rₙ).app x) τ := by
      intro x τ m hx
      obtain ⟨t, ht, e⟩ := hlook x ((hdom x).mp (by rw [hx]; exact Option.some_ne_none _))
      rw [e]
      exact Subst.zip_typed hr hxτ ht hx
    refine ⟨Δ', hle, ⟨Pis', hw'⟩, ⟨s, hiₙ⟩, fun u hu => ⟨?_, fun τ hτ => ?_⟩, Γ', ?_⟩
    · refine List.eq_nil_iff_forall_not_mem.mpr (fun z hz => ?_)
      obtain ⟨y, hy, hz⟩ := (Term.mem_vars_subst u).mp hz
      exact hObl z ⟨y, Term.mem_varsL.mpr ⟨u, hu, hy⟩, hz⟩
    · have h₁ : HasTy P.D Δ' Γ' (u.subst (Subst.zip xs rₙ)) τ :=
        (hτ.weaken_names (fun n σ hn => hle n σ hn)).subst_ctx
          (fun z _ τ' m hz => htyped z τ' m hz)
      refine h₁.of_no_vars (fun z hz => ?_) Ctx.empty
      obtain ⟨y, hy, hz⟩ := (Term.mem_vars_subst u).mp hz
      exact hObl z ⟨y, Term.mem_varsL.mpr ⟨u, hu, hy⟩, hz⟩
    · refine ⟨fun x => ?_, hU', fun _ _ => rfl, fun x τ hx => ?_, fun x τ hx => ?_⟩
      · constructor
        · intro hθ
          have hxs' : x ∈ xs := by
            cases hz : Subst.zip xs rₙ x with
            | none => exact absurd hz hθ
            | some t => exact Subst.zip_mem_left xs rₙ hz
          have hΓx := (hdom x).mpr hxs'
          unfold Ctx.mark
          cases hΓ : Γ x with
          | none => exact absurd hΓ hΓx
          | some p => exact Option.some_ne_none _
        · intro hm
          have hΓx : Γ x ≠ none := by
            intro hΓ
            unfold Ctx.mark at hm
            rw [hΓ] at hm
            exact hm rfl
          obtain ⟨t, ht, _⟩ := hlook x ((hdom x).mp hΓx)
          rw [ht]
          exact Option.some_ne_none _
      · unfold Ctx.mark at hx
        cases hΓ : Γ x with
        | none => rw [hΓ] at hx; cases hx
        | some p =>
          obtain ⟨τ₀, m₀⟩ := p
          rw [hΓ] at hx
          have hm₀ := hU x τ₀ m₀ hΓ
          by_cases hxo : x ∈ Term.varsL (pOuts sig' es)
          · simp only [hxo, ite_true] at hx
            have e : τ₀ = τ := (Prod.mk.inj (Option.some.inj hx)).1
            rw [← e]
            exact (htyped x τ₀ m₀ hΓ).of_no_vars (fun z hz => hclosed x hxo z hz) Ctx.empty
          · simp only [hxo, ite_false] at hx
            have e : m₀ = Mode.g := (Prod.mk.inj (Option.some.inj hx)).2
            rw [hm₀] at e
            cases e
      · unfold Ctx.mark at hx
        cases hΓ : Γ x with
        | none => rw [hΓ] at hx; cases hx
        | some p =>
          obtain ⟨τ₀, m₀⟩ := p
          rw [hΓ] at hx
          by_cases hxo : x ∈ Term.varsL (pOuts sig' es)
          · simp only [hxo, ite_true] at hx
            have e : Mode.g = Mode.u := (Prod.mk.inj (Option.some.inj hx)).2
            cases e
          · simp only [hxo, ite_false] at hx
            have e : τ₀ = τ := (Prod.mk.inj (Option.some.inj hx)).1
            rw [← e]
            exact htyped x τ₀ m₀ hΓ

/-- **Corollary 1.1 (Ground outputs on normal return).** The entry
configuration `Δ ⊢ S` has task `i` in status `run` with process `q(ē) . P`,
typed under an all-`ᵘ` context `Γ` whose domain the entry variables `x̄ : τ̄`
enumerate. For every tracked execution prefix from `⟨x̄ ; q(ē) . 0⟩` that
returns, at `⟨r̄ₙ ; 0⟩`, with any steps of other tasks interleaved:

* the final state is well-typed under a world `Δ'` that extends `Δ`, and the
  task stands at `P[x̄ ↦ r̄ₙ]`;
* with the return map `θ = [x̄ ↦ r̄ₙ]`, every output actual `u ∈ out(ē)` gives
  a variable-free `uθ`, of the type `u` has, under `Δ'`;
* `θ` realizes the post-call context `Γ ⊕ g(out(ē))` under `Δ'`.

No maximality is assumed. The tracking (`OwnStep`) carries the freshness
convention; `bstep_sound` turns a step of the body into a step of the task.
`Lifting.lean` extends it to every execution (`corollary1_1_every`). -/
theorem corollary1_1 {P : Program} (hP : P.Ok) {Δ : NCtx} {S : State} {Pis : Ident → PCtx}
    (hw : WTW P Δ S Pis) {i : Ident} {q : Ref} {es : List Actual} {Pc : Proc}
    {xs : List Var} {τs : List Ty} {Γ : Ctx} (hU : Γ.AllU)
    (hi : S.T i = some ⟨.act (.call q es) Pc, .run⟩)
    (hty : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.call q es) Pc))
    (hdom : ∀ x, Γ x ≠ none ↔ x ∈ xs) (hxτ : TyL P.D Δ Γ (xs.map Term.var) τs)
    {sig : List ParamTy} (hsig : P.D.HasProcSig q sig)
    {Sₙ : State} {rₙ : List Term}
    (hexec : TExec P i xs Pc S (xs.map Term.var) (.act (.call q es) .nil) Sₙ rₙ .nil) :
    ∃ Δ' : NCtx, Δ.Le Δ' ∧ WT P Δ' Sₙ ∧
      (∃ s, Sₙ.T i = some ⟨Pc.subst (Subst.zip xs rₙ), s⟩) ∧
      (∀ u, u ∈ pOuts sig es → (u.subst (Subst.zip xs rₙ)).vars = [] ∧
        ∀ τ, HasTy P.D Δ Γ u τ → HasTy P.D Δ' Ctx.empty (u.subst (Subst.zip xs rₙ)) τ) ∧
      ∃ Γ' : Ctx, Realizes P.D Δ' PCtx.empty (Subst.zip xs rₙ)
        (Γ.mark (Term.varsL (pOuts sig es))) Γ' :=
  have hlenτ : xs.length = τs.length := by simpa using hxτ.length
  corollary1_1_of hw hU hi hty hdom hxτ hsig (fun hxs hg => hexec.good hP hxs hlenτ hg)

end StreamLog
