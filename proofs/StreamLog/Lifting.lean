/-
StreamLog v0.13.2, §4.3, Corollary 1.1: the lifting (L1)–(L3) (register D15).

`Corollary11.lean` proves the corollary for *tracked* executions (`TExec`): the
steps of the calling task carry the tracked call `⟨r̄ ; B⟩`, and every variable
a step introduces is fresh for the whole tracked call, the tuple included (the
freshness convention). An ordinary execution chooses its new variables fresh for
the task's process only, and the tuple may contain variables that the process
no longer has (§4.5, R2). This module shows that the convention restricts the
bookkeeping and not the executions.

* *Every rule rewrites the head.* `lstep_body`, the converse of `bstep_sound`: a
  step of the represented process `B ▹ Q`, with `B` not `0` and returning, is a
  step of the body that applies its substitution to `Q`; with
  `Proc.subst_zip_subst`, `tstep_own`: every step of the task but R-ERROR is a
  step of the call without the convention (`UOwnStep`), under the conditions of
  §1.7 that the sketch names.
* *(L1), (L3).* `UExec.lift`: an execution prefix without the convention
  (`UExec`) has a tracked one through the same states. The specification
  lifts by choosing another new variable `y'`, which changes the state up to a
  renaming; with tasks as raw terms the mechanization instead moves the tuple:
  before a step of the task, the variables of the tuple that occur neither in
  the body nor in the represented continuation `P[x̄ ↦ r̄]` are moved above
  every variable in sight (`Subst.apart`). That re-representation is the
  identity on the represented task, so the state is the same, and it keeps the
  invariant of the corollary (`TGood.reapart`: the obligations lie in the body,
  `Typed.obl_vars`). After it, the step's new variables, fresh for the process,
  are fresh for the tuple too. Tracked executions with re-representation are
  `RExec`; the tuples of the two executions agree on every variable of `P`.
* *The corollary for every execution:* `corollary1_1_every`.

(L2), that two tracked calls of the same execution differ by a renaming, is not
needed for the conclusions and is not mechanized.
-/
import StreamLog.Corollary11
import StreamLog.Theorem5Tree

namespace StreamLog

/-! ### The terms that a substitution puts in -/

/-- A variable of a term mapped by `θ` leaves the variables of its image in `tθ`. -/
theorem Term.mem_vars_subst_of {θ : Subst} {x : Var} {u : Term} (hθ : θ x = some u)
    {t : Term} (hx : x ∈ t.vars) {v : Var} (hv : v ∈ u.vars) : v ∈ (t.subst θ).vars :=
  (Term.mem_vars_subst t).mpr ⟨x, hx, by rw [Subst.app_of_some hθ]; exact hv⟩

theorem Term.mem_varsL_substL_of {θ : Subst} {x : Var} {u : Term} (hθ : θ x = some u)
    {ts : List Term} (hx : x ∈ Term.varsL ts) {v : Var} (hv : v ∈ u.vars) :
    v ∈ Term.varsL (Term.substL θ ts) :=
  (Term.mem_varsL_substL ts).mpr ⟨x, hx, by rw [Subst.app_of_some hθ]; exact hv⟩

theorem Actual.mem_varsL_subst_of {θ : Subst} {x : Var} {u : Term} (hθ : θ x = some u)
    {v : Var} (hv : v ∈ u.vars) :
    ∀ es : List Actual, x ∈ Actual.varsL es → v ∈ Actual.varsL (es.map (Actual.subst θ))
  | [], h => absurd h List.not_mem_nil
  | .tm t :: es, h => by
    have h' : x ∈ t.vars ++ Actual.varsL es := h
    show v ∈ (t.subst θ).vars ++ Actual.varsL (es.map (Actual.subst θ))
    rcases List.mem_append.mp h' with h | h
    · exact List.mem_append_left _ (Term.mem_vars_subst_of hθ h hv)
    · exact List.mem_append_right _ (Actual.mem_varsL_subst_of hθ hv es h)
  | .cap _ :: es, h => by
    have h' : x ∈ [] ++ Actual.varsL es := h
    show v ∈ [] ++ Actual.varsL (es.map (Actual.subst θ))
    exact List.mem_append_right _ (Actual.mem_varsL_subst_of hθ hv es (by simpa using h'))

/-- An action keeps, at a variable it does not bind, the variables of its image. -/
theorem Action.mem_vars_subst_of {θ : Subst} {x : Var} {u : Term} (hθ : θ x = some u)
    {v : Var} (hv : v ∈ u.vars) :
    ∀ a : Action, x ∈ a.vars → a.bv ≠ some x → v ∈ (a.subst θ).vars
  | .send k t, h, _ => by
    have h' : x ∈ k.vars ++ t.vars := h
    show v ∈ (k.subst θ).vars ++ (t.subst θ).vars
    rcases List.mem_append.mp h' with h | h
    · exact List.mem_append_left _ (Term.mem_vars_subst_of hθ h hv)
    · exact List.mem_append_right _ (Term.mem_vars_subst_of hθ h hv)
  | .recv k y, h, hb => by
    have h' : x ∈ y :: k.vars := h
    show v ∈ y :: (k.subst θ).vars
    rcases List.mem_cons.mp h' with e | h
    · exact absurd (show (Action.recv k y).bv = some x by rw [e]; rfl) hb
    · exact List.mem_cons_of_mem y (Term.mem_vars_subst_of hθ h hv)
  | .unify t₁ t₂, h, _ => by
    have h' : x ∈ t₁.vars ++ t₂.vars := h
    show v ∈ (t₁.subst θ).vars ++ (t₂.subst θ).vars
    rcases List.mem_append.mp h' with h | h
    · exact List.mem_append_left _ (Term.mem_vars_subst_of hθ h hv)
    · exact List.mem_append_right _ (Term.mem_vars_subst_of hθ h hv)
  | .bind _ t, h, _ => Term.mem_vars_subst_of hθ h hv
  | .wait k y, h, hb => by
    have h' : x ∈ y :: k.vars := h
    show v ∈ y :: (k.subst θ).vars
    rcases List.mem_cons.mp h' with e | h
    · exact absurd (show (Action.wait k y).bv = some x by rw [e]; rfl) hb
    · exact List.mem_cons_of_mem y (Term.mem_vars_subst_of hθ h hv)
  | .call _ es, h, _ => Actual.mem_varsL_subst_of hθ hv es h
  | .spawn _ es, h, _ => Actual.mem_varsL_subst_of hθ hv es h
  | .once _ ū, h, _ => Term.mem_varsL_substL_of hθ h hv
  | .all _ d t _ ū, h, _ => by
    have h' : x ∈ d.vars ++ t.vars ++ Term.varsL ū := h
    show v ∈ (d.subst θ).vars ++ (t.subst θ).vars ++ Term.varsL (Term.substL θ ū)
    rcases List.mem_append.mp h' with h | h
    · rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ (Term.mem_vars_subst_of hθ h hv))
      · exact List.mem_append_left _ (List.mem_append_right _ (Term.mem_vars_subst_of hθ h hv))
    · exact List.mem_append_right _ (Term.mem_varsL_substL_of hθ h hv)
  | .sendc k t _, h, _ => by
    have h' : x ∈ k.vars ++ t.vars := h
    show v ∈ (k.subst θ).vars ++ (t.subst θ).vars
    rcases List.mem_append.mp h' with h | h
    · exact List.mem_append_left _ (Term.mem_vars_subst_of hθ h hv)
    · exact List.mem_append_right _ (Term.mem_vars_subst_of hθ h hv)
  | .group _ _ es, h, _ => Actual.mem_varsL_subst_of hθ hv es h

theorem Proc.mem_bv_act_iff {a : Action} {P : Proc} {x : Var} :
    x ∈ (Proc.act a P).bv ↔ a.bv = some x ∨ x ∈ P.bv := by
  simp only [Proc.bv]
  cases h : a.bv with
  | none => simp
  | some y =>
    simp only [List.cons_append, List.nil_append, List.mem_cons, Option.some.injEq]
    exact ⟨fun h => h.imp (fun e => e.symm) id, fun h => h.imp (fun e => e.symm) id⟩

/-- **A variable that a process does not bind leaves the variables of its image
in `Pθ`.** -/
theorem Proc.mem_vars_subst_of {v : Var} :
    ∀ (P : Proc) {θ : Subst} {x : Var} {u : Term}, θ x = some u → x ∈ P.vars → x ∉ P.bv →
      v ∈ u.vars → v ∈ (P.subst θ).vars
  | .nil, _, _, _, _, h, _, _ => absurd h List.not_mem_nil
  | .act a P, θ, x, u, hθ, h, hb, hv => by
    have hab : a.bv ≠ some x := fun e => hb (Proc.mem_bv_act_iff.mpr (Or.inl e))
    have hPb : x ∉ P.bv := fun hm => hb (Proc.mem_bv_act_iff.mpr (Or.inr hm))
    have h' : x ∈ a.vars ++ P.vars := h
    show v ∈ (a.subst θ).vars ++ (P.subst (θ.under a)).vars
    rcases List.mem_append.mp h' with h | h
    · exact List.mem_append_left _ (Action.mem_vars_subst_of hθ hv a h hab)
    · have hθ' : (θ.under a) x = some u := by
        cases hy : a.bv with
        | none => simp [Subst.under, hy, hθ]
        | some y =>
          have hxy : x ≠ y := fun e => hab (by rw [hy, e])
          simp [Subst.under, hy, Subst.erase, hxy, hθ]
      exact List.mem_append_right _ (Proc.mem_vars_subst_of P hθ' h hPb hv)
  | .ite _ ū P Q, θ, x, u, hθ, h, hb, hv => by
    have h' : x ∈ Term.varsL ū ++ P.vars ++ Q.vars := h
    have hb' : x ∉ P.bv ++ Q.bv := hb
    show v ∈ Term.varsL (Term.substL θ ū) ++ (P.subst θ).vars ++ (Q.subst θ).vars
    rcases List.mem_append.mp h' with h | h
    · rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ (Term.mem_varsL_substL_of hθ h hv))
      · exact List.mem_append_left _ (List.mem_append_right _
          (Proc.mem_vars_subst_of P hθ h (fun hm => hb' (List.mem_append_left _ hm)) hv))
    · exact List.mem_append_right _
        (Proc.mem_vars_subst_of Q hθ h (fun hm => hb' (List.mem_append_right _ hm)) hv)
  | .par P Q, θ, x, u, hθ, h, hb, hv => by
    have h' : x ∈ P.vars ++ Q.vars := h
    have hb' : x ∉ P.bv ++ Q.bv := hb
    show v ∈ (P.subst θ).vars ++ (Q.subst θ).vars
    rcases List.mem_append.mp h' with h | h
    · exact List.mem_append_left _
        (Proc.mem_vars_subst_of P hθ h (fun hm => hb' (List.mem_append_left _ hm)) hv)
    · exact List.mem_append_right _
        (Proc.mem_vars_subst_of Q hθ h (fun hm => hb' (List.mem_append_right _ hm)) hv)
  | .newc _ _ _ P, θ, x, u, hθ, h, hb, hv => Proc.mem_vars_subst_of P hθ h hb hv
  | .newf _ _ P, θ, x, u, hθ, h, hb, hv => Proc.mem_vars_subst_of P hθ h hb hv
  | .ex y _ P, θ, x, u, hθ, h, hb, hv => by
    have hb' : x ∉ y :: P.bv := hb
    have hxy : x ≠ y := fun e => hb' (List.mem_cons.mpr (Or.inl e))
    have h' : x ∈ y :: P.vars := h
    have hx : x ∈ P.vars := by
      rcases List.mem_cons.mp h' with e | h
      · exact absurd e hxy
      · exact h
    have hθ' : (θ.erase y) x = some u := by simp [Subst.erase, hxy, hθ]
    show v ∈ y :: (P.subst (θ.erase y)).vars
    exact List.mem_cons_of_mem y
      (Proc.mem_vars_subst_of P hθ' hx (fun hm => hb' (List.mem_cons_of_mem y hm)) hv)
  | .recvc k y ys P, θ, x, u, hθ, h, hb, hv => by
    have hb' : x ∉ y :: (ys ++ P.bv) := hb
    have hxy : x ≠ y := fun e => hb' (List.mem_cons.mpr (Or.inl e))
    have hxys : x ∉ ys := fun hm => hb' (List.mem_cons_of_mem y (List.mem_append_left _ hm))
    have h' : x ∈ (y :: (ys ++ k.vars)) ++ P.vars := h
    have hθ' : (θ.erase y) x = some u := by simp [Subst.erase, hxy, hθ]
    show v ∈ (y :: (ys ++ (k.subst θ).vars)) ++ (P.subst (θ.erase y)).vars
    rcases List.mem_append.mp h' with h | h
    · rcases List.mem_cons.mp h with e | h
      · exact absurd e hxy
      · rcases List.mem_append.mp h with h | h
        · exact absurd h hxys
        · exact List.mem_append_left _ (List.mem_cons_of_mem y
            (List.mem_append_right _ (Term.mem_vars_subst_of hθ h hv)))
    · exact List.mem_append_right _
        (Proc.mem_vars_subst_of P hθ' h
          (fun hm => hb' (List.mem_cons_of_mem y (List.mem_append_right _ hm))) hv)
  | .on k y ys P Q, θ, x, u, hθ, h, hb, hv => by
    have hb' : x ∉ y :: (ys ++ (P.bv ++ Q.bv)) := hb
    have hxy : x ≠ y := fun e => hb' (List.mem_cons.mpr (Or.inl e))
    have hxys : x ∉ ys := fun hm => hb' (List.mem_cons_of_mem y (List.mem_append_left _ hm))
    have h' : x ∈ (y :: (ys ++ k.vars)) ++ P.vars ++ Q.vars := h
    have hθ' : (θ.erase y) x = some u := by simp [Subst.erase, hxy, hθ]
    show v ∈ (y :: (ys ++ (k.subst θ).vars)) ++ (P.subst (θ.erase y)).vars ++ (Q.subst θ).vars
    rcases List.mem_append.mp h' with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_cons.mp h with e | h
        · exact absurd e hxy
        · rcases List.mem_append.mp h with h | h
          · exact absurd h hxys
          · exact List.mem_append_left _ (List.mem_append_left _
              (List.mem_cons_of_mem y (List.mem_append_right _ (Term.mem_vars_subst_of hθ h hv))))
      · exact List.mem_append_left _ (List.mem_append_right _
          (Proc.mem_vars_subst_of P hθ' h (fun hm => hb' (List.mem_cons_of_mem y
            (List.mem_append_right _ (List.mem_append_left _ hm)))) hv))
    · exact List.mem_append_right _
        (Proc.mem_vars_subst_of Q hθ h (fun hm => hb' (List.mem_cons_of_mem y
          (List.mem_append_right _ (List.mem_append_right _ hm)))) hv)
  | .newce _ _ _ _ _ P, θ, x, u, hθ, h, hb, hv => Proc.mem_vars_subst_of P hθ h hb hv

/-! ### Moving the unused variables of a tuple apart -/

/-- Every element of a list of numbers is below its sum plus one. -/
theorem List.lt_sum_succ : ∀ (l : List Nat) {x : Nat}, x ∈ l → x < l.sum + 1
  | [], _, h => absurd h List.not_mem_nil
  | a :: l, x, h => by
    rcases List.mem_cons.mp h with e | h
    · rw [e, List.sum_cons]; omega
    · have := List.lt_sum_succ l h
      rw [List.sum_cons]; omega

/-- The substitution that keeps the variables of `K` and moves every other one by `N`. -/
def Subst.apart (K : List Var) (N : Nat) : Subst :=
  fun v => if v ∈ K then none else some (.var (v + N))

/-- **The tuple renamed apart.** Its components whose variables all lie in `K`
are unchanged, and a variable of the new tuple is in `K` or at least `N`. -/
theorem Subst.apart_keep {K : List Var} {N : Nat} {t : Term} (h : ∀ v, v ∈ t.vars → v ∈ K) :
    t.subst (Subst.apart K N) = t :=
  Term.subst_eq_self (fun v hv => by simp [Subst.apart, h v hv])

theorem Subst.apart_vars {K : List Var} {N : Nat} {ts : List Term} {z : Var}
    (hz : z ∈ Term.varsL (Term.substL (Subst.apart K N) ts)) : z ∈ K ∨ N ≤ z := by
  obtain ⟨y, _, hy⟩ := (Term.mem_varsL_substL ts).mp hz
  by_cases hk : y ∈ K
  · have e : (Subst.apart K N).app y = .var y := by simp [Subst.app, Subst.apart, hk]
    rw [e] at hy
    have : z = y := by simpa [Term.vars] using hy
    exact Or.inl (this ▸ hk)
  · have e : (Subst.apart K N).app y = .var (y + N) := by simp [Subst.app, Subst.apart, hk]
    rw [e] at hy
    have hzy : z = y + N := by simpa [Term.vars] using hy
    exact Or.inr (by rw [hzy]; exact Nat.le_add_left N y)

/-! ### Obligations lie in the body -/

theorem Ctx.isG_mark_or {Γ : Ctx} {xs : List Var} {x : Var} (h : (Γ.mark xs).isG x = true) :
    Γ.isG x = true ∨ x ∈ xs :=
  (Ctx.isG_mark.mp h).imp id (fun h => h.1)

theorem Ctx.isG_markEq_or {Γ : Ctx} {t₁ t₂ : Term} {x : Var}
    (h : (Γ.markEq t₁ t₂).isG x = true) : Γ.isG x = true ∨ x ∈ t₁.vars ++ t₂.vars := by
  unfold Ctx.markEq at h
  split at h
  · exact Ctx.isG_mark_or h
  · exact Or.inl h

theorem Ctx.isG_ext_or {Γ : Ctx} {y x : Var} {τ : Ty} {m : Mode}
    (h : (Γ.ext y τ m).isG x = true) : Γ.isG x = true ∨ x = y := by
  rcases Ctx.isG_ext.mp h with ⟨e, _⟩ | ⟨_, h⟩
  · exact Or.inr e
  · exact Or.inl h

theorem Proc.mem_vars_act_left {a : Action} {P : Proc} {x : Var} (h : x ∈ a.vars) :
    x ∈ (Proc.act a P).vars := by
  show x ∈ a.vars ++ P.vars
  exact List.mem_append_left _ h

theorem Proc.mem_vars_act_right {a : Action} {P : Proc} {x : Var} (h : x ∈ P.vars) :
    x ∈ (Proc.act a P).vars := by
  show x ∈ a.vars ++ P.vars
  exact List.mem_append_right _ h

/-- A variable of the outputs of a query is a variable of its arguments. -/
theorem qOuts_vars_sub {sig : List (IO × Ty)} {ū : List Term} {x : Var}
    (h : x ∈ Term.varsL (qOuts sig ū)) : x ∈ Term.varsL ū := by
  obtain ⟨t, ht, hx⟩ := Term.mem_varsL.mp h
  exact Term.mem_varsL.mpr ⟨t, qOuts_sub sig ū t ht, hx⟩

/-- **The obligations lie in the process**: a variable that a typed process
must ground is ground already or occurs in it. -/
theorem Typed.obl_vars {D : Decls} {O : VSet} {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {P : Proc}
    (h : Typed D O Γ Δ Pi P) : ∀ x, O x → Γ.isG x = true ∨ x ∈ P.vars := by
  induction h with
  | nil ho _ => exact fun x hx => Or.inl (ho x hx)
  | send _ _ _ _ _ ih => exact fun x hx => (ih x hx).imp id Proc.mem_vars_act_right
  | recv _ _ _ _ _ _ ih =>
    intro x hx
    rcases ih x hx with h | h
    · rcases Ctx.isG_ext_or h with h | e
      · exact Or.inl h
      · exact Or.inr (Proc.mem_vars_act_left (by rw [e]; exact List.mem_cons_self))
    · exact Or.inr (Proc.mem_vars_act_right h)
  | unify _ _ _ ih =>
    intro x hx
    rcases ih x hx with h | h
    · exact (Ctx.isG_markEq_or h).imp id Proc.mem_vars_act_left
    · exact Or.inr (Proc.mem_vars_act_right h)
  | bind _ _ _ _ ih => exact fun x hx => (ih x hx).imp id Proc.mem_vars_act_right
  | wait _ _ _ _ _ ih =>
    intro x hx
    rcases ih x hx with h | h
    · rcases Ctx.isG_ext_or h with h | e
      · exact Or.inl h
      · exact Or.inr (Proc.mem_vars_act_left (by rw [e]; exact List.mem_cons_self))
    · exact Or.inr (Proc.mem_vars_act_right h)
  | @call _ _ _ _ sig es _ _ _ _ _ _ ih =>
    intro x hx
    rcases ih x hx with h | h
    · exact (Ctx.isG_mark_or h).imp id
        (fun h => Proc.mem_vars_act_left (pOuts_vars_sub sig es x h))
    · exact Or.inr (Proc.mem_vars_act_right h)
  | spawn _ _ _ _ _ _ ih => exact fun x hx => (ih x hx).imp id Proc.mem_vars_act_right
  | once hq _ ih =>
    intro x hx
    obtain ⟨sig, _, _, e⟩ := hq
    rcases ih x hx with h | h
    · rw [e] at h
      exact (Ctx.isG_mark_or h).imp id (fun h => Proc.mem_vars_act_left (qOuts_vars_sub h))
    · exact Or.inr (Proc.mem_vars_act_right h)
  | ite hq _ _ ih₁ ih₂ =>
    intro x hx
    obtain ⟨sig, _, _, e⟩ := hq
    rcases ih₁ x hx with h | h
    · rw [e] at h
      rcases Ctx.isG_mark_or h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_append_left _ (List.mem_append_left _ (qOuts_vars_sub h)))
    · exact Or.inr (List.mem_append_left _ (List.mem_append_right _ h))
  | all _ _ _ _ _ _ _ ih =>
    intro x hx
    rcases ih x hx with h | h
    · exact (Ctx.isG_mark_or h).imp id
        (fun h => Proc.mem_vars_act_left (List.mem_append_left _ (List.mem_append_left _ h)))
    · exact Or.inr (Proc.mem_vars_act_right h)
  | par _ _ _ ih₁ _ => exact fun x hx => (ih₁ x hx).imp id (fun h => List.mem_append_left _ h)
  | newc _ _ ih => exact ih
  | newf _ _ _ ih => exact ih
  | ex _ _ _ ih =>
    intro x hx
    rcases ih x hx with h | h
    · rcases Ctx.isG_ext_or h with h | e
      · exact Or.inl h
      · exact Or.inr (by rw [e]; exact List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem _ h)
  | sendc _ _ _ _ _ _ _ _ ih => exact fun x hx => (ih x hx).imp id Proc.mem_vars_act_right
  | recvc _ _ _ _ _ _ _ _ _ ih =>
    intro x hx
    rcases ih x hx with h | h
    · rcases Ctx.isG_ext_or h with h | e
      · exact Or.inl h
      · exact Or.inr (by rw [e]; exact List.mem_append_left _ List.mem_cons_self)
    · exact Or.inr (List.mem_append_right _ h)
  | on _ _ _ _ _ _ _ _ _ _ ih₁ _ =>
    intro x hx
    rcases ih₁ x hx with h | h
    · rcases Ctx.isG_ext_or h with h | e
      · exact Or.inl h
      · refine Or.inr ?_
        rw [e]
        exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
    · exact Or.inr (List.mem_append_left _ (List.mem_append_right _ h))
  | group _ _ _ _ _ _ _ _ ih => exact fun x hx => (ih x hx).imp id Proc.mem_vars_act_right
  | newce _ _ _ _ _ _ _ ih => exact ih

/-- Under an all-`ᵘ` context, the obligations are variables of the process. -/
theorem Typed.obl_vars_allU {D : Decls} {O : VSet} {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {P : Proc}
    (h : Typed D O Γ Δ Pi P) (hU : Γ.AllU) : ∀ x, O x → x ∈ P.vars := fun x hx =>
  (h.obl_vars x hx).resolve_left (by rw [hU.isG_false x]; exact Bool.false_ne_true)

/-- The variables a body step introduces are fresh for the body (R-EXISTS, R-PROC). -/
theorem BStep.zs_fresh {P : Program} {others : Name → Prop} {Φ : FStore} {M : MBoxes}
    {B : Proc} {s : Status} {ℓ : Label} {θ : Subst} {zs : List Var} {ns : List Name}
    {Φ' : FStore} {M' : MBoxes} {T' : Task}
    (h : BStep P others Φ M ⟨B, s⟩ ℓ θ zs ns Φ' M' T') : ∀ z, z ∈ zs → z ∉ B.vars := by
  cases h
  all_goals first
    | exact fun z hz => absurd hz List.not_mem_nil
    | skip
  · rename_i h₁ h₂
    intro z hz hm
    rw [List.mem_singleton.mp hz] at hm
    rcases List.mem_cons.mp hm with e | hm
    · exact h₁ e
    · exact h₂ hm
  · rename_i _ hfr _
    exact hfr

/-! ### A step of the represented process is a step of the body -/

/-- The body ends in `0` somewhere, so that `B ▹ Q` contains `Q`. A body each of
whose branches ends in a parallel composition never returns to `Q`. -/
def Proc.Returns : Proc → Prop
  | .nil => True
  | .act _ B => B.Returns
  | .ite _ _ B₁ B₂ => B₁.Returns ∨ B₂.Returns
  | .par _ _ => False
  | .newc _ _ _ B => B.Returns
  | .newf _ _ B => B.Returns
  | .ex _ _ B => B.Returns
  | .recvc _ _ _ B => B.Returns
  | .on _ _ _ B₁ B₂ => B₁.Returns ∨ B₂.Returns
  | .newce _ _ _ _ _ B => B.Returns

/-- `▹` keeps the variables of the body. -/
theorem Proc.vars_sub_thread (Q : Proc) {x : Var} : ∀ (B : Proc), x ∈ B.vars → x ∈ (B ▹ Q).vars
  | .nil, h => absurd h List.not_mem_nil
  | .act a B, h => by
    have h' : x ∈ a.vars ++ B.vars := h
    show x ∈ a.vars ++ (B ▹ Q).vars
    rcases List.mem_append.mp h' with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (Proc.vars_sub_thread Q B h)
  | .ite p ū B₁ B₂, h => by
    have h' : x ∈ Term.varsL ū ++ B₁.vars ++ B₂.vars := h
    show x ∈ Term.varsL ū ++ (B₁ ▹ Q).vars ++ (B₂ ▹ Q).vars
    rcases List.mem_append.mp h' with h | h
    · rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_left _ (List.mem_append_right _ (Proc.vars_sub_thread Q B₁ h))
    · exact List.mem_append_right _ (Proc.vars_sub_thread Q B₂ h)
  | .par _ _, h => h
  | .newc _ _ _ B, h => Proc.vars_sub_thread Q B h
  | .newf _ _ B, h => Proc.vars_sub_thread Q B h
  | .ex y _ B, h => by
    have h' : x ∈ y :: B.vars := h
    show x ∈ y :: (B ▹ Q).vars
    rcases List.mem_cons.mp h' with e | h
    · rw [e]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (Proc.vars_sub_thread Q B h)
  | .recvc k y ys B, h => by
    have h' : x ∈ (y :: (ys ++ k.vars)) ++ B.vars := h
    show x ∈ (y :: (ys ++ k.vars)) ++ (B ▹ Q).vars
    rcases List.mem_append.mp h' with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (Proc.vars_sub_thread Q B h)
  | .on k y ys B₁ B₂, h => by
    have h' : x ∈ (y :: (ys ++ k.vars)) ++ B₁.vars ++ B₂.vars := h
    show x ∈ (y :: (ys ++ k.vars)) ++ (B₁ ▹ Q).vars ++ (B₂ ▹ Q).vars
    rcases List.mem_append.mp h' with h | h
    · rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_left _ (List.mem_append_right _ (Proc.vars_sub_thread Q B₁ h))
    · exact List.mem_append_right _ (Proc.vars_sub_thread Q B₂ h)
  | .newce _ _ _ _ _ B, h => Proc.vars_sub_thread Q B h

/-- A body that returns keeps the variables of the continuation. -/
theorem Proc.Returns.vars_thread {Q : Proc} {x : Var} (hx : x ∈ Q.vars) :
    ∀ (B : Proc), B.Returns → x ∈ (B ▹ Q).vars
  | .nil, _ => hx
  | .act a B, h => by
    show x ∈ a.vars ++ (B ▹ Q).vars
    exact List.mem_append_right _ (Proc.Returns.vars_thread hx B h)
  | .ite p ū B₁ B₂, h => by
    have h' : B₁.Returns ∨ B₂.Returns := h
    show x ∈ Term.varsL ū ++ (B₁ ▹ Q).vars ++ (B₂ ▹ Q).vars
    rcases h' with h | h
    · exact List.mem_append_left _ (List.mem_append_right _ (Proc.Returns.vars_thread hx B₁ h))
    · exact List.mem_append_right _ (Proc.Returns.vars_thread hx B₂ h)
  | .par _ _, h => False.elim h
  | .newc _ _ _ B, h => Proc.Returns.vars_thread hx B h
  | .newf _ _ B, h => Proc.Returns.vars_thread hx B h
  | .ex y _ B, h => by
    show x ∈ y :: (B ▹ Q).vars
    exact List.mem_cons_of_mem y (Proc.Returns.vars_thread hx B h)
  | .recvc k y ys B, h => by
    show x ∈ (y :: (ys ++ k.vars)) ++ (B ▹ Q).vars
    exact List.mem_append_right _ (Proc.Returns.vars_thread hx B h)
  | .on k y ys B₁ B₂, h => by
    have h' : B₁.Returns ∨ B₂.Returns := h
    show x ∈ (y :: (ys ++ k.vars)) ++ (B₁ ▹ Q).vars ++ (B₂ ▹ Q).vars
    rcases h' with h | h
    · exact List.mem_append_left _ (List.mem_append_right _ (Proc.Returns.vars_thread hx B₁ h))
    · exact List.mem_append_right _ (Proc.Returns.vars_thread hx B₂ h)
  | .newce _ _ _ _ _ B, h => Proc.Returns.vars_thread hx B h

theorem thread_subst_empty (B Q : Proc) : B ▹ Q = B ▹ Q.subst Subst.empty := by
  rw [Proc.subst_empty]

/-! The head of `B ▹ Q` is the head of `B`, when `B` is not `0`. -/

theorem Proc.thread_eq_act {B Q Y : Proc} {a : Action} (hB : B ≠ .nil)
    (h : B ▹ Q = .act a Y) : ∃ B₁, B = .act a B₁ ∧ Y = B₁ ▹ Q := by
  cases B with
  | nil => exact absurd rfl hB
  | act a' B₁ =>
    have h' : Proc.act a' (B₁ ▹ Q) = .act a Y := h
    injection h' with e₁ e₂
    rw [e₁]
    exact ⟨B₁, rfl, e₂.symm⟩
  | ite _ _ _ _ => exact absurd h (by simp [Proc.thread])
  | par _ _ => exact absurd h (by simp [Proc.thread])
  | newc _ _ _ _ => exact absurd h (by simp [Proc.thread])
  | newf _ _ _ => exact absurd h (by simp [Proc.thread])
  | ex _ _ _ => exact absurd h (by simp [Proc.thread])
  | recvc _ _ _ _ => exact absurd h (by simp [Proc.thread])
  | on _ _ _ _ _ => exact absurd h (by simp [Proc.thread])
  | newce _ _ _ _ _ _ => exact absurd h (by simp [Proc.thread])

theorem Proc.thread_eq_ite {B Q Y₁ Y₂ : Proc} {p : PredSym} {ū : List Term} (hB : B ≠ .nil)
    (h : B ▹ Q = .ite p ū Y₁ Y₂) :
    ∃ B₁ B₂, B = .ite p ū B₁ B₂ ∧ Y₁ = B₁ ▹ Q ∧ Y₂ = B₂ ▹ Q := by
  cases B with
  | nil => exact absurd rfl hB
  | ite p' ū' B₁ B₂ =>
    have h' : Proc.ite p' ū' (B₁ ▹ Q) (B₂ ▹ Q) = .ite p ū Y₁ Y₂ := h
    injection h' with e₁ e₂ e₃ e₄
    rw [e₁, e₂]
    exact ⟨B₁, B₂, rfl, e₃.symm, e₄.symm⟩
  | act _ _ => exact absurd h (by simp [Proc.thread])
  | par _ _ => exact absurd h (by simp [Proc.thread])
  | newc _ _ _ _ => exact absurd h (by simp [Proc.thread])
  | newf _ _ _ => exact absurd h (by simp [Proc.thread])
  | ex _ _ _ => exact absurd h (by simp [Proc.thread])
  | recvc _ _ _ _ => exact absurd h (by simp [Proc.thread])
  | on _ _ _ _ _ => exact absurd h (by simp [Proc.thread])
  | newce _ _ _ _ _ _ => exact absurd h (by simp [Proc.thread])

theorem Proc.thread_eq_newc {B Q Y : Proc} {c : Name} {τ : Ty} {κ : Nat} (hB : B ≠ .nil)
    (h : B ▹ Q = .newc c τ κ Y) : ∃ B₁, B = .newc c τ κ B₁ ∧ Y = B₁ ▹ Q := by
  cases B with
  | nil => exact absurd rfl hB
  | newc c' τ' κ' B₁ =>
    have h' : Proc.newc c' τ' κ' (B₁ ▹ Q) = .newc c τ κ Y := h
    injection h' with e₁ e₂ e₃ e₄
    rw [e₁, e₂, e₃]
    exact ⟨B₁, rfl, e₄.symm⟩
  | act _ _ => exact absurd h (by simp [Proc.thread])
  | ite _ _ _ _ => exact absurd h (by simp [Proc.thread])
  | par _ _ => exact absurd h (by simp [Proc.thread])
  | newf _ _ _ => exact absurd h (by simp [Proc.thread])
  | ex _ _ _ => exact absurd h (by simp [Proc.thread])
  | recvc _ _ _ _ => exact absurd h (by simp [Proc.thread])
  | on _ _ _ _ _ => exact absurd h (by simp [Proc.thread])
  | newce _ _ _ _ _ _ => exact absurd h (by simp [Proc.thread])

theorem Proc.thread_eq_newf {B Q Y : Proc} {φ : Name} {τ : Ty} (hB : B ≠ .nil)
    (h : B ▹ Q = .newf φ τ Y) : ∃ B₁, B = .newf φ τ B₁ ∧ Y = B₁ ▹ Q := by
  cases B with
  | nil => exact absurd rfl hB
  | newf φ' τ' B₁ =>
    have h' : Proc.newf φ' τ' (B₁ ▹ Q) = .newf φ τ Y := h
    injection h' with e₁ e₂ e₃
    rw [e₁, e₂]
    exact ⟨B₁, rfl, e₃.symm⟩
  | act _ _ => exact absurd h (by simp [Proc.thread])
  | ite _ _ _ _ => exact absurd h (by simp [Proc.thread])
  | par _ _ => exact absurd h (by simp [Proc.thread])
  | newc _ _ _ _ => exact absurd h (by simp [Proc.thread])
  | ex _ _ _ => exact absurd h (by simp [Proc.thread])
  | recvc _ _ _ _ => exact absurd h (by simp [Proc.thread])
  | on _ _ _ _ _ => exact absurd h (by simp [Proc.thread])
  | newce _ _ _ _ _ _ => exact absurd h (by simp [Proc.thread])

theorem Proc.thread_eq_ex {B Q Y : Proc} {x : Var} {τ : Ty} (hB : B ≠ .nil)
    (h : B ▹ Q = .ex x τ Y) : ∃ B₁, B = .ex x τ B₁ ∧ Y = B₁ ▹ Q := by
  cases B with
  | nil => exact absurd rfl hB
  | ex x' τ' B₁ =>
    have h' : Proc.ex x' τ' (B₁ ▹ Q) = .ex x τ Y := h
    injection h' with e₁ e₂ e₃
    rw [e₁, e₂]
    exact ⟨B₁, rfl, e₃.symm⟩
  | act _ _ => exact absurd h (by simp [Proc.thread])
  | ite _ _ _ _ => exact absurd h (by simp [Proc.thread])
  | par _ _ => exact absurd h (by simp [Proc.thread])
  | newc _ _ _ _ => exact absurd h (by simp [Proc.thread])
  | newf _ _ _ => exact absurd h (by simp [Proc.thread])
  | recvc _ _ _ _ => exact absurd h (by simp [Proc.thread])
  | on _ _ _ _ _ => exact absurd h (by simp [Proc.thread])
  | newce _ _ _ _ _ _ => exact absurd h (by simp [Proc.thread])

theorem Proc.thread_eq_par {B Q Y₁ Y₂ : Proc} (hB : B ≠ .nil) (h : B ▹ Q = .par Y₁ Y₂) :
    B = .par Y₁ Y₂ := by
  cases B with
  | nil => exact absurd rfl hB
  | par _ _ => exact h
  | act _ _ => exact absurd h (by simp [Proc.thread])
  | ite _ _ _ _ => exact absurd h (by simp [Proc.thread])
  | newc _ _ _ _ => exact absurd h (by simp [Proc.thread])
  | newf _ _ _ => exact absurd h (by simp [Proc.thread])
  | ex _ _ _ => exact absurd h (by simp [Proc.thread])
  | recvc _ _ _ _ => exact absurd h (by simp [Proc.thread])
  | on _ _ _ _ _ => exact absurd h (by simp [Proc.thread])
  | newce _ _ _ _ _ _ => exact absurd h (by simp [Proc.thread])

theorem Proc.thread_ne_nil {B Q : Proc} (hB : B ≠ .nil) : B ▹ Q ≠ .nil := by
  cases B with
  | nil => exact absurd rfl hB
  | _ => simp [Proc.thread]

/-- A query form at the head of `B ▹ Q` is one at the head of `B`. -/
theorem QForm.unthread {B Q : Proc} {p : PredSym} {ū : List Term} {ot : Option Term}
    (hB : B ≠ .nil) (h : QForm (B ▹ Q) p ū ot) : QForm B p ū ot := by
  cases B with
  | nil => exact absurd rfl hB
  | act a B₁ =>
    have h' : QForm (.act a (B₁ ▹ Q)) p ū ot := h
    cases h' with
    | once => exact .once
    | all => exact .all
  | ite p' ū' B₁ B₂ =>
    have h' : QForm (.ite p' ū' (B₁ ▹ Q) (B₂ ▹ Q)) p ū ot := h
    cases h' with
    | ite => exact .ite
  | par B₁ B₂ =>
    have h' : QForm (.par B₁ B₂) p ū ot := h
    cases h'
  | newc c τ κ B₁ =>
    have h' : QForm (.newc c τ κ (B₁ ▹ Q)) p ū ot := h
    cases h'
  | newf φ τ B₁ =>
    have h' : QForm (.newf φ τ (B₁ ▹ Q)) p ū ot := h
    cases h'
  | ex x τ B₁ =>
    have h' : QForm (.ex x τ (B₁ ▹ Q)) p ū ot := h
    cases h'
  | recvc k x ys B₁ =>
    have h' : QForm (.recvc k x ys (B₁ ▹ Q)) p ū ot := h
    cases h'
  | on k x ys B₁ B₂ =>
    have h' : QForm (.on k x ys (B₁ ▹ Q) (B₂ ▹ Q)) p ū ot := h
    cases h'
  | newce c cp cm τ κ B₁ =>
    have h' : QForm (.newce c cp cm τ κ (B₁ ▹ Q)) p ū ot := h
    cases h'

/-- **A step of the represented process is a step of the body** (the converse
of `bstep_sound`): when the body `B` is not `0` and returns, a step of `B ▹ Q`
is a step of `B` that applies its substitution to `Q`, and the variables it
introduces are fresh for `Q`. -/
theorem lstep_body {P : Program} {others : Name → Prop} {Φ : FStore} {M : MBoxes}
    {B Q R : Proc} {s s' : Status} {ℓ : Label} {Φ' : FStore} {M' : MBoxes}
    (h : LStep P others Φ M ⟨B ▹ Q, s⟩ ℓ Φ' M' ⟨R, s'⟩) (hB : B ≠ .nil) (hret : B.Returns)
    (hbv : ∀ y, y ∈ B.bv → y ∉ Q.vars) (hpv : ∀ y, Cap.pvar y ∉ Q.fcaps) :
    ∃ θ zs ns B', BStep P others Φ M ⟨B, s⟩ ℓ θ zs ns Φ' M' ⟨B', s'⟩ ∧
      R = B' ▹ Q.subst θ ∧ ∀ z, z ∈ zs → z ∉ Q.vars := by
  have none₀ : ∀ z : Var, z ∈ ([] : List Var) → z ∉ Q.vars := fun _ h => absurd h List.not_mem_nil
  generalize hX : B ▹ Q = X at h
  cases h with
  | newc hu ho =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_newc hB hX
    exact ⟨_, _, _, _, .newc hu ho, thread_subst_empty B₁ Q, none₀⟩
  | newf hu ho =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_newf hB hX
    exact ⟨_, _, _, _, .newf hu ho, thread_subst_empty B₁ Q, none₀⟩
  | @ex x τ Y x' h₁ h₂ =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_ex hB hX
    have hret₁ : B₁.Returns := hret
    refine ⟨_, _, _, _, .ex h₁ (fun hm => h₂ (Proc.vars_sub_thread Q B₁ hm)),
      Proc.thread_subst_gen Q B₁ _ (fun y hy => hbv y (List.mem_cons_of_mem x hy)), ?_⟩
    intro z hz hm
    rw [List.mem_singleton.mp hz] at hm
    exact h₂ (Proc.Returns.vars_thread hm B₁ hret₁)
  | unify hθ =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB hX
    exact ⟨_, _, _, _, .unify hθ,
      Proc.thread_subst_gen Q B₁ _ (fun y hy => hbv y (by simp [Proc.bv, hy])), none₀⟩
  | send hc hl hv =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB hX
    exact ⟨_, _, _, _, .send hc hl hv, thread_subst_empty B₁ Q, none₀⟩
  | sendBlk hc hl =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB hX
    exact ⟨_, _, _, _, .sendBlk hc hl, (by rw [Proc.subst_empty]; rfl), none₀⟩
  | out he hv =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB hX
    exact ⟨_, _, _, _, .out he hv, thread_subst_empty B₁ Q, none₀⟩
  | recv hc =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB hX
    exact ⟨_, _, _, _, .recv hc,
      Proc.thread_subst_gen Q B₁ _ (fun y hy => hbv y (by simp [Proc.bv, hy])), none₀⟩
  | recvEmpty hc =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB hX
    exact ⟨_, _, _, _, .recvEmpty hc, (by rw [Proc.subst_empty]; rfl), none₀⟩
  | inp he hv =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB hX
    exact ⟨_, _, _, _, .inp he hv,
      Proc.thread_subst_gen Q B₁ _ (fun y hy => hbv y (by simp [Proc.bv, hy])), none₀⟩
  | bind hφ hv =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB hX
    exact ⟨_, _, _, _, .bind hφ hv, thread_subst_empty B₁ Q, none₀⟩
  | waitReady hφ =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB hX
    exact ⟨_, _, _, _, .waitReady hφ,
      Proc.thread_subst_gen Q B₁ _ (fun y hy => hbv y (by simp [Proc.bv, hy])), none₀⟩
  | waitSusp hφ =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB hX
    exact ⟨_, _, _, _, .waitSusp hφ, (by rw [Proc.subst_empty]; rfl), none₀⟩
  | wakeF hφ hf =>
    subst hX
    exact ⟨_, _, _, _, .wakeF hφ hf, thread_subst_empty B Q, none₀⟩
  | wakeC hc hq =>
    subst hX
    exact ⟨_, _, _, _, .wakeC hc hq, thread_subst_empty B Q, none₀⟩
  | wakeB hc hq =>
    subst hX
    exact ⟨_, _, _, _, .wakeB hc hq, thread_subst_empty B Q, none₀⟩
  | @proc q es Y ys Bq hv hfr hbn =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB hX
    have hret₁ : B₁.Returns := hret
    have hzQ : ∀ z, z ∈ ys ++ Bq.vars → z ∉ Q.vars := fun z hz hm =>
      hfr z hz (Proc.mem_vars_act_right (Proc.Returns.vars_thread hm B₁ hret₁))
    have hfr₁ : ∀ z, z ∈ ys ++ Bq.vars → z ∉ (Proc.act (.call q es) B₁).vars := by
      intro z hz hm
      have hm' : z ∈ Actual.varsL es ++ B₁.vars := hm
      apply hfr z hz
      show z ∈ Actual.varsL es ++ (B₁ ▹ Q).vars
      rcases List.mem_append.mp hm' with hm | hm
      · exact List.mem_append_left _ hm
      · exact List.mem_append_right _ (Proc.vars_sub_thread Q B₁ hm)
    have hbv₁ : ∀ y, y ∈ (Bq ▹ B₁).bv → y ∉ Q.vars := by
      intro y hy
      rcases Proc.mem_bv_thread B₁ y Bq hy with hy | hy
      · exact hzQ y (List.mem_append.mpr (Or.inr (Proc.mem_vars_of_mem_bv hy)))
      · exact hbv y (by simp [Proc.bv, hy])
    have e := expand_thread (es := es) hbv₁ (fun x hx hy => hzQ x (List.mem_append.mpr (Or.inl hy)) hx)
      (fun y hy _ => hpv y hy)
    refine ⟨Subst.empty, _, _, _,
      .proc hv hfr₁ (fun c hc => ⟨(hbn c hc).1, fun hm => (hbn c hc).2 (Proc.bn_sub_thread Q c B₁ hm)⟩),
      ?_, hzQ⟩
    rw [Proc.subst_empty]
    exact e
  | query hq =>
    subst hX
    exact ⟨_, _, _, _, .query (QForm.unthread hB hq), thread_subst_empty B Q, none₀⟩
  | search hq hs =>
    subst hX
    exact ⟨_, _, _, _, .search (QForm.unthread hB hq) hs, thread_subst_empty B Q, none₀⟩
  | onceYes hθ =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB hX
    exact ⟨_, _, _, _, .onceYes hθ,
      Proc.thread_subst_gen Q B₁ _ (fun y hy => hbv y (by simp [Proc.bv, hy])), none₀⟩
  | ifYes hθ =>
    obtain ⟨B₁, B₂, rfl, rfl, rfl⟩ := Proc.thread_eq_ite hB hX
    exact ⟨_, _, _, _, .ifYes hθ,
      Proc.thread_subst_gen Q B₁ _ (fun y hy => hbv y (List.mem_append.mpr (Or.inl hy))), none₀⟩
  | ifNo =>
    obtain ⟨B₁, B₂, rfl, rfl, rfl⟩ := Proc.thread_eq_ite hB hX
    exact ⟨_, _, _, _, .ifNo, thread_subst_empty B₂ Q, none₀⟩
  | allAns hη =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB hX
    exact ⟨_, _, _, _, .allAns hη, (by rw [Proc.subst_empty]; rfl), none₀⟩
  | allDone hs hθ =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB hX
    exact ⟨_, _, _, _, .allDone hs hθ,
      Proc.thread_subst_gen Q B₁ _ (fun y hy => hbv y (by simp [Proc.bv, hy])), none₀⟩
  | bulkAll hk hs hθ =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB hX
    exact ⟨_, _, _, _, .bulkAll hk hs hθ,
      Proc.thread_subst_gen Q B₁ _ (fun y hy => hbv y (by simp [Proc.bv, hy])), none₀⟩

/-! ### The tuple moved apart keeps the invariant -/

/-- The context of the tuple moved apart: `Γ` on `K`, and above `N` the entries
of `Γ` moved up by `N`. -/
def Ctx.apart (Γ : Ctx) (K : List Var) (N : Nat) : Ctx :=
  fun w => if w < N then (if w ∈ K then Γ w else none) else Γ (w - N)

theorem Ctx.restrictL_le_apart {Γ : Ctx} {K : List Var} {N : Nat} (hN : ∀ v, v ∈ K → v < N) :
    (Γ.restrictL K).Le (Γ.apart K N) := by
  intro x τ m h
  have hx : x ∈ K := by
    by_cases hx : x ∈ K
    · exact hx
    · have h' : (if x ∈ K then Γ x else none) = some (τ, m) := h
      exact absurd h' (by simp [hx])
  have h' : (if x ∈ K then Γ x else none) = some (τ, m) := h
  simp only [hx, ite_true] at h'
  refine ⟨m, ?_, id⟩
  unfold Ctx.apart
  simp only [hN x hx, hx, ite_true]
  exact h'

theorem Ctx.AllU.apart {Γ : Ctx} (h : Γ.AllU) (K : List Var) (N : Nat) :
    (Γ.apart K N).AllU := by
  intro x τ m hx
  unfold Ctx.apart at hx
  split at hx
  · split at hx
    · exact h x τ m hx
    · cases hx
  · exact h _ τ m hx

/-- A term typed under `Γ`, moved apart, is typed under `Γ` moved apart. -/
theorem HasTy.apart {D : Decls} {Δ : NCtx} {Γ : Ctx} {t : Term} {τ : Ty}
    (h : HasTy D Δ Γ t τ) {K : List Var} {N : Nat} (hN : ∀ v, v ∈ K → v < N) :
    HasTy D Δ (Γ.apart K N) (t.subst (Subst.apart K N)) τ :=
  h.subst_ctx (fun z _ τ' m hz => by
    by_cases hk : z ∈ K
    · have e : (Subst.apart K N).app z = .var z := by simp [Subst.app, Subst.apart, hk]
      rw [e]
      refine .var (m := m) ?_
      unfold Ctx.apart
      simp only [hN z hk, hk, ite_true]
      exact hz
    · have e : (Subst.apart K N).app z = .var (z + N) := by simp [Subst.app, Subst.apart, hk]
      rw [e]
      refine .var (m := m) ?_
      unfold Ctx.apart
      have hlt : ¬ (z + N < N) := Nat.not_lt.mpr (Nat.le_add_left N z)
      simp only [hlt, ite_false, Nat.add_sub_cancel]
      exact hz)

/-- **The invariant of the corollary for the tuple moved apart**, outside a set
`K` of variables that holds those of the body: the obligations lie in the body,
and the moved components are typed under the moved context. -/
theorem CInv.reapart {D : Decls} {xs : List Var} {τs : List Ty} {outs : List Term} {Δ : NCtx}
    {Pi : PCtx} {r : List Term} {B : Proc} (hxs : ∀ x, x ∈ Term.varsL outs → x ∈ xs)
    (hlen : xs.length = r.length) (h : CInv D xs τs outs Δ Pi r B) {K : List Var} {N : Nat}
    (hK : ∀ v, v ∈ B.vars → v ∈ K) (hN : ∀ v, v ∈ K → v < N) :
    CInv D xs τs outs Δ Pi (Term.substL (Subst.apart K N) r) B := by
  obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := h
  have hOK : ∀ v, Obl xs outs r v → v ∈ K := fun v hv => hK v (hty.obl_vars_allU hU v hv)
  have hty' : Typed D (Obl xs outs r) (Γ.apart K N) Δ Pi B :=
    (hty.restrictL hK hOK).weaken (Ctx.restrictL_le_apart hN) (NCtx.Le.refl Δ)
      (fun y hy => by
        have hyK := hK y (Proc.mem_vars_of_mem_bv hy)
        unfold Ctx.apart
        simp only [hN y hyK, hyK, ite_true]
        exact hty.bv_fresh y hy)
      (fun c hc => hty.bn_fresh c hc)
  refine ⟨Γ.apart K N, hU.apart K N, hty'.congr_obl (fun z => ?_),
    hr.substL (fun t τ ht => ht.apart hN), hpv, hfut⟩
  refine Iff.trans ?_ (Obl.act hxs hlen (Subst.apart K N) z)
  show Obl xs outs r z ↔ ∃ x, Obl xs outs r x ∧ z ∈ ((Subst.apart K N).app x).vars
  constructor
  · intro hz
    exact ⟨z, hz, by simp [Subst.app, Subst.apart, hOK z hz, Term.vars]⟩
  · rintro ⟨y, hy, hzy⟩
    have e : (Subst.apart K N).app y = .var y := by simp [Subst.app, Subst.apart, hOK y hy]
    rw [e] at hzy
    have hzy' : z = y := by simpa [Term.vars] using hzy
    rw [hzy']
    exact hy

section Lift

variable {P : Program} {i : Ident} {xs : List Var} {Pc : Proc}

/-- Two tuples that agree on the variables of `P` represent the same process. -/
theorem rep_congr {t u : List Term}
    (h : ∀ x, x ∈ Pc.vars → Subst.zip xs t x = Subst.zip xs u x) (B : Proc) :
    rep xs Pc t B = rep xs Pc u B := by
  show B ▹ Pc.subst (Subst.zip xs t) = B ▹ Pc.subst (Subst.zip xs u)
  rw [Proc.subst_congr Pc _ _ h]

/-- Agreement on the variables of `P` survives a substitution applied to both. -/
theorem agree_substL {t u : List Term}
    (h : ∀ x, x ∈ Pc.vars → Subst.zip xs t x = Subst.zip xs u x) (θ : Subst) :
    ∀ x, x ∈ Pc.vars → Subst.zip xs (Term.substL θ t) x = Subst.zip xs (Term.substL θ u) x := by
  intro x hx
  rw [Subst.zip_substL, Subst.zip_substL, h x hx]

/-- The tuple moved apart outside a set that holds the variables of the
continuation agrees with the tuple on the variables of `P`. -/
theorem agree_apart (hbx : ∀ x, x ∈ xs → x ∉ Pc.bv) {r : List Term} {K : List Var} {N : Nat}
    (hK : ∀ v, v ∈ (Pc.subst (Subst.zip xs r)).vars → v ∈ K) :
    ∀ x, x ∈ Pc.vars → Subst.zip xs (Term.substL (Subst.apart K N) r) x = Subst.zip xs r x := by
  intro x hx
  rw [Subst.zip_substL]
  cases hzx : Subst.zip xs r x with
  | none => rfl
  | some w =>
    show some (w.subst _) = some w
    rw [Subst.apart_keep (fun v hv =>
      hK v (Proc.mem_vars_subst_of Pc hzx hx (hbx x (Subst.zip_mem_left xs r hzx)) hv))]

/-- A step of the tracked call's task keeps the invariant when the tuple is
moved apart: the represented task is the same. -/
theorem TGood.reapart {τs : List Ty} {outs : List Term} (hbx : ∀ x, x ∈ xs → x ∉ Pc.bv)
    (hxs : ∀ x, x ∈ Term.varsL outs → x ∈ xs) (hlenτ : xs.length = τs.length) {Δ₀ : NCtx}
    {S : State} {r : List Term} {B : Proc} (h : TGood P i xs τs outs Pc Δ₀ S r B)
    {K : List Var} {N : Nat} (hKB : ∀ v, v ∈ B.vars → v ∈ K)
    (hKc : ∀ v, v ∈ (Pc.subst (Subst.zip xs r)).vars → v ∈ K) (hN : ∀ v, v ∈ K → v < N) :
    TGood P i xs τs outs Pc Δ₀ S (Term.substL (Subst.apart K N) r) B := by
  obtain ⟨Δ, Pis, Pi, s, hle, hw, hi, hinv⟩ := h
  have hlen : xs.length = r.length := by
    obtain ⟨_, _, _, hr, _⟩ := hinv
    rw [hlenτ, hr.length]
  refine ⟨Δ, Pis, Pi, s, hle, hw, ?_, hinv.reapart hxs hlen hKB hN⟩
  rw [rep_congr (agree_apart hbx hKc) B]
  exact hi

/-! ### Executions without the freshness convention -/

/-- **A step of task `i` without the freshness convention**: as `OwnStep`, but the
variables the step introduces need only be fresh for the represented
continuation `P[x̄ ↦ r̄]` (and, as every body step has them, for the body), as
in an ordinary execution, which chooses them fresh for the task's process
`B ▹ P[x̄ ↦ r̄]`; they may occur in the tuple. -/
inductive UOwnStep (P : Program) (i : Ident) (xs : List Var) (Pc : Proc) :
    State → List Term → Proc → Label → State → List Term → Proc → Prop where
  | «local» {S : State} {r : List Term} {B : Proc} {s : Status} {ℓ : Label} {θ : Subst}
      {zs : List Var} {ns : List Name} {Φ' : FStore} {M' : MBoxes} {B' : Proc} {s' : Status} :
      S.T i = some ⟨rep xs Pc r B, s⟩ →
      BStep P (othersOf S i) S.Φ S.M ⟨B, s⟩ ℓ θ zs ns Φ' M' ⟨B', s'⟩ →
      LStep P (othersOf S i) S.Φ S.M ⟨rep xs Pc r B, s⟩ ℓ Φ' M'
        ⟨rep xs Pc (Term.substL θ r) B', s'⟩ →
      (∀ z, z ∈ zs → z ∉ (Pc.subst (Subst.zip xs r)).vars) →
      UOwnStep P i xs Pc S r B ℓ
        ⟨Φ', M', setAt S.T i (some ⟨rep xs Pc (Term.substL θ r) B', s'⟩)⟩ (Term.substL θ r) B'
  | spawn {S : State} {r : List Term} {q : Ref} {es : List Actual} {B : Proc} {j : Ident} :
      S.T i = some ⟨rep xs Pc r (.act (.spawn q es) B), .run⟩ → S.T j = none →
      UOwnStep P i xs Pc S r (.act (.spawn q es) B) .tau
        ⟨S.Φ, S.M, setAt (setAt S.T i (some ⟨rep xs Pc r B, .run⟩)) j
          (some ⟨.act (.call q es) .nil, .run⟩)⟩ r B

/-- **An execution prefix of the kind of Corollary 1.1**, without the freshness
convention: steps of other tasks, and steps of `i` that carry the call along. -/
inductive UExec (P : Program) (i : Ident) (xs : List Var) (Pc : Proc) :
    State → List Term → Proc → State → List Term → Proc → Prop where
  | refl {S : State} {r : List Term} {B : Proc} : UExec P i xs Pc S r B S r B
  | other {S S₁ S₂ : State} {ℓ : Label} {j : Ident} {r r₂ : List Term} {B B₂ : Proc} :
      TStep P S ℓ j S₁ → j ≠ i → UExec P i xs Pc S₁ r B S₂ r₂ B₂ →
      UExec P i xs Pc S r B S₂ r₂ B₂
  | own {S S₁ S₂ : State} {ℓ : Label} {r r₁ r₂ : List Term} {B B₁ B₂ : Proc} :
      UOwnStep P i xs Pc S r B ℓ S₁ r₁ B₁ → UExec P i xs Pc S₁ r₁ B₁ S₂ r₂ B₂ →
      UExec P i xs Pc S r B S₂ r₂ B₂

/-- **A step of task `i` is a step of the call** (with `lstep_body`): from a
state where the process of `i` is represented by `⟨r̄ ; B⟩`, with `B` not `0`
and returning, every step of `i` but R-ERROR is a step of the call without the
freshness convention. Its hypotheses are the conditions of §1.7 under which
the sketch's `(B ▹ P')θ' = Bθ' ▹ P'θ'` holds: the binders of the body are
apart from the continuation, which has no promise variable, the variables of
`P` that are not entry variables are its binders, and the substitutions of the
body's steps leave those alone. After R-ERROR the task is gone. -/
theorem tstep_own {P : Program} {i : Ident} {xs : List Var} {Pc : Proc} {S S' : State}
    {ℓ : Label} {r : List Term} {B : Proc} {s : Status} (h : TStep P S ℓ i S')
    (hi : S.T i = some ⟨rep xs Pc r B, s⟩) (hB : B ≠ .nil) (hret : B.Returns)
    (hbv : ∀ y, y ∈ B.bv → y ∉ (Pc.subst (Subst.zip xs r)).vars)
    (hpv : ∀ y, Cap.pvar y ∉ (Pc.subst (Subst.zip xs r)).fcaps)
    (hdom : ∀ x, x ∈ Pc.vars → x ∉ Pc.bv → x ∈ xs) (hlen : xs.length = r.length)
    (hθ : ∀ ℓ θ zs ns Φ' M' T', BStep P (othersOf S i) S.Φ S.M ⟨B, s⟩ ℓ θ zs ns Φ' M' T' →
      ∀ y, y ∈ Pc.bv → θ y = none) :
    (∃ r' B', UOwnStep P i xs Pc S r B ℓ S' r' B') ∨ (∃ e, ℓ = .err e ∧ S'.T i = none) := by
  cases h with
  | «local» hi' hl =>
    rw [hi] at hi'
    cases hi'
    rename_i Φ' M' t'
    obtain ⟨R, s'⟩ := t'
    obtain ⟨θ, zs, ns, B', hb, hR, hz⟩ := lstep_body hl hB hret hbv hpv
    have hfree : ∀ x, x ∈ Pc.vars → Subst.zip xs r x = none → θ x = none := by
      intro x hx hzx
      by_cases hb' : x ∈ Pc.bv
      · exact hθ _ _ _ _ _ _ _ hb x hb'
      · exact absurd hzx (Subst.zip_ne_none hlen (hdom x hx hb'))
    have e : R = rep xs Pc (Term.substL θ r) B' := by
      rw [hR, Proc.subst_zip_subst (fun y hy => hθ _ _ _ _ _ _ _ hb y hy) hfree]
    subst e
    exact Or.inl ⟨_, _, .local hi hb hl hz⟩
  | done hi' =>
    rw [hi] at hi'
    injection hi' with e
    injection e with e _
    exact absurd e (Proc.thread_ne_nil hB)
  | par hi' _ _ _ =>
    rw [hi] at hi'
    injection hi' with e
    injection e with e _
    exact absurd (Proc.thread_eq_par hB e) (fun e' => by rw [e'] at hret; exact hret)
  | spawn hi' hj =>
    rename_i q es Y j
    rw [hi] at hi'
    injection hi' with e
    injection e with e es'
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB e
    subst es'
    exact Or.inl ⟨_, _, .spawn hi hj⟩
  | error _ _ => exact Or.inr ⟨_, rfl, by simp [setAt]⟩

/-- **A tracked execution prefix with re-representation**: as `TExec`, and the
tuple may be moved apart outside a set `K` that holds the variables of the body
and of the continuation, which leaves the represented task as it is. -/
inductive RExec (P : Program) (i : Ident) (xs : List Var) (Pc : Proc) :
    State → List Term → Proc → State → List Term → Proc → Prop where
  | refl {S : State} {r : List Term} {B : Proc} : RExec P i xs Pc S r B S r B
  | other {S S₁ S₂ : State} {ℓ : Label} {j : Ident} {r r₂ : List Term} {B B₂ : Proc} :
      TStep P S ℓ j S₁ → j ≠ i → RExec P i xs Pc S₁ r B S₂ r₂ B₂ →
      RExec P i xs Pc S r B S₂ r₂ B₂
  | own {S S₁ S₂ : State} {ℓ : Label} {r r₁ r₂ : List Term} {B B₁ B₂ : Proc} :
      OwnStep P i xs Pc S r B ℓ S₁ r₁ B₁ → RExec P i xs Pc S₁ r₁ B₁ S₂ r₂ B₂ →
      RExec P i xs Pc S r B S₂ r₂ B₂
  | apart {S S₂ : State} {r r₂ : List Term} {B B₂ : Proc} {K : List Var} {N : Nat} :
      (∀ v, v ∈ B.vars → v ∈ K) → (∀ v, v ∈ (Pc.subst (Subst.zip xs r)).vars → v ∈ K) →
      (∀ v, v ∈ K → v < N) →
      RExec P i xs Pc S (Term.substL (Subst.apart K N) r) B S₂ r₂ B₂ →
      RExec P i xs Pc S r B S₂ r₂ B₂

/-- Along a tracked execution prefix with re-representation the invariant holds. -/
theorem RExec.good {τs : List Ty} {outs : List Term} (hP : P.Ok)
    (hbx : ∀ x, x ∈ xs → x ∉ Pc.bv) (hxs : ∀ x, x ∈ Term.varsL outs → x ∈ xs)
    (hlenτ : xs.length = τs.length) {S S' : State} {r r' : List Term} {B B' : Proc}
    {Δ₀ : NCtx} (h : RExec P i xs Pc S r B S' r' B')
    (hg : TGood P i xs τs outs Pc Δ₀ S r B) : TGood P i xs τs outs Pc Δ₀ S' r' B' := by
  induction h with
  | refl => exact hg
  | other hs hj _ ih => exact ih (hg.other hP hs hj)
  | own ho _ ih => exact ih (hg.own hP hxs hlenτ ho)
  | apart hKB hKc hN _ ih => exact ih (hg.reapart hbx hxs hlenτ hKB hKc hN)

/-- (L1) for a step that applies a substitution: the tuple moved apart outside
the body and the continuation makes the step a tracked one, to the same state. -/
theorem lift_local (hbx : ∀ x, x ∈ xs → x ∉ Pc.bv) {S : State} {r : List Term} {B : Proc}
    {s : Status} {ℓ : Label} {θ : Subst} {zs : List Var} {ns : List Name} {Φ' : FStore}
    {M' : MBoxes} {B' : Proc} {s' : Status}
    (hi : S.T i = some ⟨rep xs Pc r B, s⟩)
    (hb : BStep P (othersOf S i) S.Φ S.M ⟨B, s⟩ ℓ θ zs ns Φ' M' ⟨B', s'⟩)
    (hl : LStep P (othersOf S i) S.Φ S.M ⟨rep xs Pc r B, s⟩ ℓ Φ' M'
      ⟨rep xs Pc (Term.substL θ r) B', s'⟩)
    (hz : ∀ z, z ∈ zs → z ∉ (Pc.subst (Subst.zip xs r)).vars)
    (t : List Term) (ht : ∀ x, x ∈ Pc.vars → Subst.zip xs t x = Subst.zip xs r x) :
    ∃ t₁, (∀ {S₂ : State} {t₂ : List Term} {B₂ : Proc},
        RExec P i xs Pc ⟨Φ', M', setAt S.T i (some ⟨rep xs Pc (Term.substL θ r) B', s'⟩)⟩
          t₁ B' S₂ t₂ B₂ → RExec P i xs Pc S t B S₂ t₂ B₂) ∧
      ∀ x, x ∈ Pc.vars → Subst.zip xs t₁ x = Subst.zip xs (Term.substL θ r) x := by
  -- the continuation, the same for `t̄` and `r̄`
  have hK : Pc.subst (Subst.zip xs t) = Pc.subst (Subst.zip xs r) := Proc.subst_congr Pc _ _ ht
  -- what is kept: the body and the continuation; the rest moves above `N`
  let K : List Var := B.vars ++ (Pc.subst (Subst.zip xs t)).vars
  let N : Nat := (zs ++ K).sum + 1
  have hKB : ∀ v, v ∈ B.vars → v ∈ K := fun v hv => List.mem_append_left _ hv
  have hKc : ∀ v, v ∈ (Pc.subst (Subst.zip xs t)).vars → v ∈ K :=
    fun v hv => List.mem_append_right _ hv
  have hN : ∀ v, v ∈ K → v < N := fun v hv => List.lt_sum_succ _ (List.mem_append_right _ hv)
  have ht₁ := fun x hx => (agree_apart (N := N) hbx hKc x hx).trans (ht x hx)
  have hfresh : ∀ z, z ∈ zs → z ∉ Term.varsL (Term.substL (Subst.apart K N) t) := by
    intro z hz' hm
    rcases Subst.apart_vars hm with hk | hn
    · rcases List.mem_append.mp hk with hk | hk
      · exact hb.zs_fresh z hz' hk
      · rw [hK] at hk
        exact hz z hz' hk
    · exact absurd hn (Nat.not_le.mpr (List.lt_sum_succ _ (List.mem_append_left _ hz')))
  have e₀ := rep_congr ht₁ B
  have e₁ := rep_congr (agree_substL ht₁ θ) B'
  have ho : OwnStep P i xs Pc S _ B ℓ _ _ B' :=
    .local (by rw [e₀]; exact hi) hb (by rw [e₀, e₁]; exact hl) hfresh
  rw [e₁] at ho
  exact ⟨_, fun hT => .apart hKB hKc hN (.own ho hT), agree_substL ht₁ θ⟩

/-- (L1) for R-SPAWN, which introduces nothing. -/
theorem lift_spawn {S : State} {r : List Term} {q : Ref} {es : List Actual} {B : Proc}
    {j : Ident} (hi : S.T i = some ⟨rep xs Pc r (.act (.spawn q es) B), .run⟩)
    (hj : S.T j = none) (t : List Term)
    (ht : ∀ x, x ∈ Pc.vars → Subst.zip xs t x = Subst.zip xs r x) :
    OwnStep P i xs Pc S t (.act (.spawn q es) B) .tau
      ⟨S.Φ, S.M, setAt (setAt S.T i (some ⟨rep xs Pc r B, .run⟩)) j
        (some ⟨.act (.call q es) .nil, .run⟩)⟩ t B := by
  have e₀ := rep_congr ht (.act (.spawn q es) B)
  have e₁ := rep_congr ht B
  have ho : OwnStep P i xs Pc S t (.act (.spawn q es) B) .tau _ t B :=
    .spawn (by rw [e₀]; exact hi) hj
  rw [e₁] at ho
  exact ho

/-- (L1) for one step of the task. -/
theorem UOwnStep.lift (hbx : ∀ x, x ∈ xs → x ∉ Pc.bv) {S S₁ : State} {r r₁ : List Term}
    {B B₁ : Proc} {ℓ : Label} (ho : UOwnStep P i xs Pc S r B ℓ S₁ r₁ B₁) (t : List Term)
    (ht : ∀ x, x ∈ Pc.vars → Subst.zip xs t x = Subst.zip xs r x) :
    ∃ t₁, (∀ {S₂ : State} {t₂ : List Term} {B₂ : Proc},
        RExec P i xs Pc S₁ t₁ B₁ S₂ t₂ B₂ → RExec P i xs Pc S t B S₂ t₂ B₂) ∧
      ∀ x, x ∈ Pc.vars → Subst.zip xs t₁ x = Subst.zip xs r₁ x := by
  cases ho with
  | «local» hi hb hl hz => exact lift_local hbx hi hb hl hz t ht
  | spawn hi hj => exact ⟨t, fun hT => .own (lift_spawn hi hj t ht) hT, ht⟩

/-- **Lifting (L1)–(L3).** An execution prefix without the freshness convention,
from the call `⟨ū ; B⟩`, has a tracked one with re-representation from any
tuple `t̄` that agrees with `ū` on the variables of `P`, through the same
states; its tuples keep agreeing with the untracked ones, so both represent the
same task at every point. (`hbx`: no entry variable is a binder of `P`, which
typing gives, `corollary1_1_every`.) -/
theorem UExec.lift (hbx : ∀ x, x ∈ xs → x ∉ Pc.bv) {S S' : State} {u u' : List Term}
    {B B' : Proc} (h : UExec P i xs Pc S u B S' u' B') :
    ∀ t : List Term, (∀ x, x ∈ Pc.vars → Subst.zip xs t x = Subst.zip xs u x) →
      ∃ t', RExec P i xs Pc S t B S' t' B' ∧
        ∀ x, x ∈ Pc.vars → Subst.zip xs t' x = Subst.zip xs u' x := by
  induction h with
  | refl => exact fun t ht => ⟨t, .refl, ht⟩
  | other hs hj _ ih =>
    intro t ht
    obtain ⟨t', hT, h'⟩ := ih t ht
    exact ⟨t', .other hs hj hT, h'⟩
  | own ho _ ih =>
    intro t ht
    obtain ⟨t₁, hstep, h₁⟩ := ho.lift hbx t ht
    obtain ⟨t', hT, h'⟩ := ih t₁ h₁
    exact ⟨t', hstep hT, h'⟩

/-- A tracked execution prefix is one with re-representation. -/
theorem TExec.rexec {S S' : State} {r r' : List Term} {B B' : Proc}
    (h : TExec P i xs Pc S r B S' r' B') : RExec P i xs Pc S r B S' r' B' := by
  induction h with
  | refl => exact .refl
  | other hs hj _ ih => exact .other hs hj ih
  | own ho _ ih => exact .own ho ih

end Lift

/-- **Corollary 1.1 for every execution** (register D15): as `corollary1_1`,
for an execution prefix without the freshness convention. It has a tracked one
with re-representation through the same states, whose final tuple `r̄ₙ`
represents the same final task, and the conclusions hold for the return map
`[x̄ ↦ r̄ₙ]`. (The untracked tuple `ūₙ` can be wrong in a component whose entry
variable `P` does not use, §4.5, R2; the tracked one is the return map.) -/
theorem corollary1_1_every {P : Program} (hP : P.Ok) {Δ : NCtx} {S : State}
    {Pis : Ident → PCtx} (hw : WTW P Δ S Pis) {i : Ident} {q : Ref} {es : List Actual}
    {Pc : Proc} {xs : List Var} {τs : List Ty} {Γ : Ctx} (hU : Γ.AllU)
    (hi : S.T i = some ⟨.act (.call q es) Pc, .run⟩)
    (hty : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.call q es) Pc))
    (hdom : ∀ x, Γ x ≠ none ↔ x ∈ xs) (hxτ : TyL P.D Δ Γ (xs.map Term.var) τs)
    {sig : List ParamTy} (hsig : P.D.HasProcSig q sig)
    {Sₙ : State} {uₙ : List Term}
    (hexec : UExec P i xs Pc S (xs.map Term.var) (.act (.call q es) .nil) Sₙ uₙ .nil) :
    ∃ rₙ : List Term, RExec P i xs Pc S (xs.map Term.var) (.act (.call q es) .nil) Sₙ rₙ .nil ∧
      Pc.subst (Subst.zip xs rₙ) = Pc.subst (Subst.zip xs uₙ) ∧
      ∃ Δ' : NCtx, Δ.Le Δ' ∧ WT P Δ' Sₙ ∧
      (∃ s, Sₙ.T i = some ⟨Pc.subst (Subst.zip xs rₙ), s⟩) ∧
      (∀ u, u ∈ pOuts sig es → (u.subst (Subst.zip xs rₙ)).vars = [] ∧
        ∀ τ, HasTy P.D Δ Γ u τ → HasTy P.D Δ' Ctx.empty (u.subst (Subst.zip xs rₙ)) τ) ∧
      ∃ Γ' : Ctx, Realizes P.D Δ' PCtx.empty (Subst.zip xs rₙ)
        (Γ.mark (Term.varsL (pOuts sig es))) Γ' := by
  have hbx : ∀ x, x ∈ xs → x ∉ Pc.bv := fun x hx hb =>
    (hdom x).mpr hx (hty.bv_fresh x (Proc.mem_bv_act_iff.mpr (Or.inr hb)))
  have hlenτ : xs.length = τs.length := by simpa using hxτ.length
  obtain ⟨rₙ, hT, hag⟩ := hexec.lift hbx (xs.map Term.var) (fun _ _ => rfl)
  exact ⟨rₙ, hT, Proc.subst_congr Pc _ _ hag,
    corollary1_1_of hw hU hi hty hdom hxτ hsig (fun hxs hg => hT.good hP hbx hxs hlenτ hg)⟩

end StreamLog
