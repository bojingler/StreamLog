/-
StreamLog v0.13.2: where the names of a process come from, for Lemma 11.

* A substitution brings only the names of its range (`Term.names_subst`, `Proc.fn_subst`,
  `Proc.fn_csubst`), and loses none (`Term.mem_names_subst`).
* `B ▹ Q` has the names of `B` and of `Q` (`Proc.fn_thread`); a procedure expansion those
  and the names of the actuals (`fn_expand`).
* **An mgu brings no name that its problem lacks** (`IsMgu.names`). The argument: if `θ x`
  held a name `n` of neither side, then `θ` with `n` replaced by a constant would be a
  unifier as well, so `θ` would be more general than it; but substituting into `θ x` keeps
  `n`, and the replaced binding has none.
-/
import StreamLog.Dynamic13
import StreamLog.Basic

namespace StreamLog

/-- `n` is a name of the range of `θ`. -/
def Subst.Rng (θ : Subst) (n : Name) : Prop := ∃ x u, θ x = some u ∧ n ∈ u.names

/-- `n` is a name of the range of `ρ`. -/
def CapSubst.Rng (ρ : CapSubst) (n : Name) : Prop := ∃ y w, ρ y = some w ∧ n ∈ w.names

theorem Subst.Rng.of_erase {θ : Subst} {x : Var} {n : Name} (h : (θ.erase x).Rng n) :
    θ.Rng n := by
  obtain ⟨y, u, hy, hn⟩ := h
  refine ⟨y, u, ?_, hn⟩
  unfold Subst.erase at hy
  split at hy
  · cases hy
  · exact hy

theorem Subst.Rng.of_under {θ : Subst} {a : Action} {n : Name} (h : (θ.under a).Rng n) :
    θ.Rng n := by
  unfold Subst.under at h
  split at h
  · exact h.of_erase
  · exact h

theorem CapSubst.Rng.of_eraseL {ρ : CapSubst} {ys : List Var} {n : Name}
    (h : (ρ.eraseL ys).Rng n) : ρ.Rng n := by
  obtain ⟨y, w, hy, hn⟩ := h
  refine ⟨y, w, ?_, hn⟩
  unfold CapSubst.eraseL at hy
  split at hy
  · cases hy
  · exact hy

/-! ### Terms -/

namespace Term

mutual
theorem names_subst {θ : Subst} {n : Name} :
    ∀ t : Term, n ∈ (t.subst θ).names → n ∈ t.names ∨ θ.Rng n
  | .var x, h => by
    right
    simp only [subst, Subst.app] at h
    cases hx : θ x with
    | none => rw [hx] at h; simp [names] at h
    | some u => rw [hx] at h; exact ⟨x, u, hx, h⟩
  | .const _, h => by simp [subst, names] at h
  | .con _ args, h => by
    simp only [subst, names] at h ⊢
    exact namesL_subst args h
  | .name _, h => Or.inl (by simpa [subst, names] using h)
  | .setv vs, h => by
    simp only [subst, names] at h ⊢
    exact namesL_subst vs h
theorem namesL_subst {θ : Subst} {n : Name} :
    ∀ ts : List Term, n ∈ namesL (substL θ ts) → n ∈ namesL ts ∨ θ.Rng n
  | [], h => by simp [substL, namesL] at h
  | t :: ts, h => by
    simp only [substL, namesL, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases names_subst t h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rcases namesL_subst ts h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
end

mutual
theorem mem_names_subst {θ : Subst} {n : Name} : ∀ t : Term, n ∈ t.names → n ∈ (t.subst θ).names
  | .var _, h => by simp [names] at h
  | .const _, h => by simp [names] at h
  | .con _ args, h => by
    simp only [subst, names] at h ⊢
    exact mem_namesL_substL args h
  | .name _, h => by simpa [subst, names] using h
  | .setv vs, h => by
    simp only [subst, names] at h ⊢
    exact mem_namesL_substL vs h
theorem mem_namesL_substL {θ : Subst} {n : Name} :
    ∀ ts : List Term, n ∈ namesL ts → n ∈ namesL (substL θ ts)
  | [], h => by simp [namesL] at h
  | t :: ts, h => by
    simp only [substL, namesL, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (mem_names_subst t h)
    · exact Or.inr (mem_namesL_substL ts h)
end

mutual
/-- `t` with the name `n` replaced by the constant `0`. -/
def unname (n : Name) : Term → Term
  | .var x => .var x
  | .const a => .const a
  | .con g args => .con g (unnameL n args)
  | .name m => if m = n then .const (.int 0) else .name m
  | .setv vs => .setv (unnameL n vs)
def unnameL (n : Name) : List Term → List Term
  | [] => []
  | t :: ts => unname n t :: unnameL n ts
end

mutual
theorem unname_of_not_mem {n : Name} : ∀ t : Term, n ∉ t.names → t.unname n = t
  | .var _, _ => rfl
  | .const _, _ => rfl
  | .con g args, h => by
    simp only [unname]
    rw [unnameL_of_not_mem args (by simpa [names] using h)]
  | .name m, h => by
    have hm : m ≠ n := fun e => h (by simp [names, e])
    simp [unname, hm]
  | .setv vs, h => by
    simp only [unname]
    rw [unnameL_of_not_mem vs (by simpa [names] using h)]
theorem unnameL_of_not_mem {n : Name} : ∀ ts : List Term, n ∉ namesL ts → unnameL n ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [unnameL]
    rw [unname_of_not_mem t (fun h' => h (by simp [namesL, h'])),
      unnameL_of_not_mem ts (fun h' => h (by simp [namesL, h']))]
end

mutual
theorem not_mem_names_unname {n : Name} : ∀ t : Term, n ∉ (t.unname n).names
  | .var _ => by simp [unname, names]
  | .const _ => by simp [unname, names]
  | .con _ args => by
    simp only [unname, names]
    exact not_mem_namesL_unnameL args
  | .name m => by
    by_cases hm : m = n
    · simp [unname, hm, names]
    · simp [unname, hm, names, Ne.symm hm]
  | .setv vs => by
    simp only [unname, names]
    exact not_mem_namesL_unnameL vs
theorem not_mem_namesL_unnameL {n : Name} : ∀ ts : List Term, n ∉ namesL (unnameL n ts)
  | [] => by simp [unnameL, namesL]
  | t :: ts => by
    simp only [unnameL, namesL, List.mem_append, not_or]
    exact ⟨not_mem_names_unname t, not_mem_namesL_unnameL ts⟩
end

/-- `θ` with `n` replaced in its range. -/
def _root_.StreamLog.Subst.unname (θ : Subst) (n : Name) : Subst :=
  fun x => (θ x).map (Term.unname n)

mutual
theorem unname_subst {θ : Subst} {n : Name} :
    ∀ t : Term, (t.subst θ).unname n = (t.unname n).subst (θ.unname n)
  | .var x => by
    simp only [subst, unname, Subst.app, Subst.unname]
    cases θ x <;> rfl
  | .const _ => rfl
  | .con g args => by
    simp only [subst, unname]
    rw [unnameL_substL args]
  | .name m => by
    by_cases hm : m = n
    · simp [subst, unname, hm]
    · simp [subst, unname, hm]
  | .setv vs => by
    simp only [subst, unname]
    rw [unnameL_substL vs]
theorem unnameL_substL {θ : Subst} {n : Name} :
    ∀ ts : List Term, unnameL n (substL θ ts) = substL (θ.unname n) (unnameL n ts)
  | [] => rfl
  | t :: ts => by
    simp only [substL, unnameL]
    rw [unname_subst t, unnameL_substL ts]
end

end Term

/-- **An mgu brings no new name**: every name of a binding of `θ = mgu(t̄, ū)` is a name of
`t̄` or of `ū`. -/
theorem IsMgu.names {θ : Subst} {ts us : List Term} (h : IsMgu θ ts us) {x : Var} {u : Term}
    (hx : θ x = some u) {n : Name} (hn : n ∈ u.names) :
    n ∈ Term.namesL ts ∨ n ∈ Term.namesL us := by
  by_cases h₁ : n ∈ Term.namesL ts
  · exact Or.inl h₁
  by_cases h₂ : n ∈ Term.namesL us
  · exact Or.inr h₂
  exfalso
  have hσ : Term.substL (θ.unname n) ts = Term.substL (θ.unname n) us := by
    rw [← Term.unnameL_of_not_mem ts h₁, ← Term.unnameL_of_not_mem us h₂,
      ← Term.unnameL_substL, ← Term.unnameL_substL, h.unif]
  have e := h.mg (θ.unname n) hσ x
  rw [Subst.app_of_some hx] at e
  have e' : (θ.unname n).app x = u.unname n := by
    simp [Subst.app, Subst.unname, hx]
  have hn' : n ∈ (u.subst (θ.unname n)).names := Term.mem_names_subst u hn
  rw [e, e'] at hn'
  exact Term.not_mem_names_unname u hn'

/-- The range of an mgu has the names of its problem. -/
theorem IsMgu.rng_names {θ : Subst} {ts us : List Term} (h : IsMgu θ ts us) {n : Name}
    (hn : θ.Rng n) : n ∈ Term.namesL ts ∨ n ∈ Term.namesL us := by
  obtain ⟨x, u, hx, hu⟩ := hn
  exact h.names hx hu

/-! ### Processes -/

theorem Actual.namesL_map_subst {θ : Subst} {n : Name} :
    ∀ es : List Actual, n ∈ Actual.namesL (es.map (Actual.subst θ)) →
      n ∈ Actual.namesL es ∨ θ.Rng n
  | [], h => by simp [Actual.namesL] at h
  | .tm t :: es, h => by
    simp only [List.map, Actual.subst, Actual.namesL, Actual.names, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases Term.names_subst t h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rcases Actual.namesL_map_subst es h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  | .cap w :: es, h => by
    simp only [List.map, Actual.subst, Actual.namesL, Actual.names, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · rcases Actual.namesL_map_subst es h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

/-- A tactic-free helper: `n ∈ a ++ b` from either side, as `Or`. -/
theorem mem_app_or {n : Name} {a b : List Name} : n ∈ a ++ b ↔ n ∈ a ∨ n ∈ b := List.mem_append

theorem Action.names_subst {θ : Subst} {n : Name} :
    ∀ a : Action, n ∈ (a.subst θ).names → n ∈ a.names ∨ θ.Rng n := by
  intro a h
  cases a with
  | send k t =>
    simp only [Action.subst, Action.names, mem_app_or] at h ⊢
    rcases h with h | h
    · exact (Term.names_subst k h).imp Or.inl id
    · exact (Term.names_subst t h).imp Or.inr id
  | recv k x =>
    simp only [Action.subst, Action.names] at h ⊢
    exact Term.names_subst k h
  | unify t₁ t₂ =>
    simp only [Action.subst, Action.names, mem_app_or] at h ⊢
    rcases h with h | h
    · exact (Term.names_subst t₁ h).imp Or.inl id
    · exact (Term.names_subst t₂ h).imp Or.inr id
  | bind w t =>
    simp only [Action.subst, Action.names, mem_app_or] at h ⊢
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · exact (Term.names_subst t h).imp Or.inr id
  | wait k x =>
    simp only [Action.subst, Action.names] at h ⊢
    exact Term.names_subst k h
  | call q es =>
    simp only [Action.subst, Action.names] at h ⊢
    exact Actual.namesL_map_subst es h
  | spawn q es =>
    simp only [Action.subst, Action.names] at h ⊢
    exact Actual.namesL_map_subst es h
  | once p ū =>
    simp only [Action.subst, Action.names] at h ⊢
    exact Term.namesL_subst ū h
  | all kd d t p ū =>
    simp only [Action.subst, Action.names, mem_app_or] at h ⊢
    rcases h with (h | h) | h
    · exact (Term.names_subst d h).imp (fun h => Or.inl (Or.inl h)) id
    · exact (Term.names_subst t h).imp (fun h => Or.inl (Or.inr h)) id
    · exact (Term.namesL_subst ū h).imp Or.inr id
  | sendc k t ws =>
    simp only [Action.subst, Action.names, mem_app_or] at h ⊢
    rcases h with (h | h) | h
    · exact (Term.names_subst k h).imp (fun h => Or.inl (Or.inl h)) id
    · exact (Term.names_subst t h).imp (fun h => Or.inl (Or.inr h)) id
    · exact Or.inl (Or.inr h)
  | group w q es =>
    simp only [Action.subst, Action.names, mem_app_or] at h ⊢
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · exact (Actual.namesL_map_subst es h).imp Or.inr id

theorem mem_filter_ne {n c : Name} {l : List Name} :
    n ∈ l.filter (fun m => m ≠ c) ↔ n ∈ l ∧ n ≠ c := by
  simp [List.mem_filter]

theorem mem_filter_ne3 {n c cp cm : Name} {l : List Name} :
    n ∈ l.filter (fun m => m ≠ c ∧ m ≠ cp ∧ m ≠ cm) ↔ n ∈ l ∧ n ≠ c ∧ n ≠ cp ∧ n ≠ cm := by
  simp [List.mem_filter]

/-- A value substitution brings only the names of its range. -/
theorem Proc.fn_subst {n : Name} :
    ∀ (P : Proc) (θ : Subst), n ∈ (P.subst θ).fn → n ∈ P.fn ∨ θ.Rng n
  | .nil, _, h => by simp [Proc.subst, Proc.fn] at h
  | .act a P, θ, h => by
    simp only [Proc.subst, Proc.fn, mem_app_or] at h ⊢
    rcases h with h | h
    · exact (Action.names_subst a h).imp Or.inl id
    · exact (Proc.fn_subst P _ h).imp Or.inr Subst.Rng.of_under
  | .ite p ū P Q, θ, h => by
    simp only [Proc.subst, Proc.fn, mem_app_or] at h ⊢
    rcases h with (h | h) | h
    · exact (Term.namesL_subst ū h).imp (fun h => Or.inl (Or.inl h)) id
    · exact (Proc.fn_subst P θ h).imp (fun h => Or.inl (Or.inr h)) id
    · exact (Proc.fn_subst Q θ h).imp Or.inr id
  | .par P Q, θ, h => by
    simp only [Proc.subst, Proc.fn, mem_app_or] at h ⊢
    rcases h with h | h
    · exact (Proc.fn_subst P θ h).imp Or.inl id
    · exact (Proc.fn_subst Q θ h).imp Or.inr id
  | .newc c τ κ P, θ, h => by
    simp only [Proc.subst, Proc.fn, mem_filter_ne] at h ⊢
    exact (Proc.fn_subst P θ h.1).imp (fun h' => ⟨h', h.2⟩) id
  | .newf φ τ P, θ, h => by
    simp only [Proc.subst, Proc.fn, mem_filter_ne] at h ⊢
    exact (Proc.fn_subst P θ h.1).imp (fun h' => ⟨h', h.2⟩) id
  | .ex x τ P, θ, h => by
    simp only [Proc.subst, Proc.fn] at h ⊢
    exact (Proc.fn_subst P _ h).imp id Subst.Rng.of_erase
  | .recvc k x ys P, θ, h => by
    simp only [Proc.subst, Proc.fn, mem_app_or] at h ⊢
    rcases h with h | h
    · exact (Term.names_subst k h).imp Or.inl id
    · exact (Proc.fn_subst P _ h).imp Or.inr Subst.Rng.of_erase
  | .on k x ys P Q, θ, h => by
    simp only [Proc.subst, Proc.fn, mem_app_or] at h ⊢
    rcases h with (h | h) | h
    · exact (Term.names_subst k h).imp (fun h => Or.inl (Or.inl h)) id
    · exact (Proc.fn_subst P _ h).imp (fun h => Or.inl (Or.inr h)) Subst.Rng.of_erase
    · exact (Proc.fn_subst Q θ h).imp Or.inr id
  | .newce c cp cm τ κ P, θ, h => by
    simp only [Proc.subst, Proc.fn, mem_filter_ne3] at h ⊢
    exact (Proc.fn_subst P θ h.1).imp (fun h' => ⟨h', h.2⟩) id

theorem Cap.names_csubst {ρ : CapSubst} {n : Name} :
    ∀ w : Cap, n ∈ (w.csubst ρ).names → n ∈ w.names ∨ ρ.Rng n
  | .fut _, h => Or.inl h
  | .pvar y, h => by
    simp only [Cap.csubst] at h
    cases hy : ρ y with
    | none => rw [hy] at h; simp [Cap.names] at h
    | some w => rw [hy] at h; exact Or.inr ⟨y, w, hy, h⟩

theorem Cap.namesL_map_csubst {ρ : CapSubst} {n : Name} :
    ∀ ws : List Cap, n ∈ Cap.namesL (ws.map (Cap.csubst ρ)) → n ∈ Cap.namesL ws ∨ ρ.Rng n
  | [], h => by simp [Cap.namesL] at h
  | w :: ws, h => by
    simp only [List.map, Cap.namesL, mem_app_or] at h ⊢
    rcases h with h | h
    · exact (Cap.names_csubst w h).imp Or.inl id
    · exact (Cap.namesL_map_csubst ws h).imp Or.inr id

theorem Actual.namesL_map_csubst {ρ : CapSubst} {n : Name} :
    ∀ es : List Actual, n ∈ Actual.namesL (es.map (Actual.csubst ρ)) →
      n ∈ Actual.namesL es ∨ ρ.Rng n
  | [], h => by simp [Actual.namesL] at h
  | .tm t :: es, h => by
    simp only [List.map, Actual.csubst, Actual.namesL, Actual.names, mem_app_or] at h ⊢
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · exact (Actual.namesL_map_csubst es h).imp Or.inr id
  | .cap w :: es, h => by
    simp only [List.map, Actual.csubst, Actual.namesL, Actual.names, mem_app_or] at h ⊢
    rcases h with h | h
    · exact (Cap.names_csubst w h).imp Or.inl id
    · exact (Actual.namesL_map_csubst es h).imp Or.inr id

theorem Action.names_csubst {ρ : CapSubst} {n : Name} :
    ∀ a : Action, n ∈ (a.csubst ρ).names → n ∈ a.names ∨ ρ.Rng n := by
  intro a h
  cases a with
  | bind w t =>
    simp only [Action.csubst, Action.names, mem_app_or] at h ⊢
    rcases h with h | h
    · exact (Cap.names_csubst w h).imp Or.inl id
    · exact Or.inl (Or.inr h)
  | call q es =>
    simp only [Action.csubst, Action.names] at h ⊢
    exact Actual.namesL_map_csubst es h
  | spawn q es =>
    simp only [Action.csubst, Action.names] at h ⊢
    exact Actual.namesL_map_csubst es h
  | sendc k t ws =>
    simp only [Action.csubst, Action.names, mem_app_or] at h ⊢
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · exact (Cap.namesL_map_csubst ws h).imp Or.inr id
  | group w q es =>
    simp only [Action.csubst, Action.names, mem_app_or] at h ⊢
    rcases h with h | h
    · exact (Cap.names_csubst w h).imp Or.inl id
    · exact (Actual.namesL_map_csubst es h).imp Or.inr id
  | send k t => exact Or.inl h
  | recv k x => exact Or.inl h
  | unify t₁ t₂ => exact Or.inl h
  | wait k x => exact Or.inl h
  | once p ū => exact Or.inl h
  | all kd d t p ū => exact Or.inl h

/-- A capability substitution brings only the names of its range. -/
theorem Proc.fn_csubst {n : Name} :
    ∀ (P : Proc) (ρ : CapSubst), n ∈ (P.csubst ρ).fn → n ∈ P.fn ∨ ρ.Rng n
  | .nil, _, h => by simp [Proc.csubst, Proc.fn] at h
  | .act a P, ρ, h => by
    simp only [Proc.csubst, Proc.fn, mem_app_or] at h ⊢
    rcases h with h | h
    · exact (Action.names_csubst a h).imp Or.inl id
    · exact (Proc.fn_csubst P ρ h).imp Or.inr id
  | .ite p ū P Q, ρ, h => by
    simp only [Proc.csubst, Proc.fn, mem_app_or] at h ⊢
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact (Proc.fn_csubst P ρ h).imp (fun h => Or.inl (Or.inr h)) id
    · exact (Proc.fn_csubst Q ρ h).imp Or.inr id
  | .par P Q, ρ, h => by
    simp only [Proc.csubst, Proc.fn, mem_app_or] at h ⊢
    rcases h with h | h
    · exact (Proc.fn_csubst P ρ h).imp Or.inl id
    · exact (Proc.fn_csubst Q ρ h).imp Or.inr id
  | .newc c τ κ P, ρ, h => by
    simp only [Proc.csubst, Proc.fn, mem_filter_ne] at h ⊢
    exact (Proc.fn_csubst P ρ h.1).imp (fun h' => ⟨h', h.2⟩) id
  | .newf φ τ P, ρ, h => by
    simp only [Proc.csubst, Proc.fn, mem_filter_ne] at h ⊢
    exact (Proc.fn_csubst P ρ h.1).imp (fun h' => ⟨h', h.2⟩) id
  | .ex x τ P, ρ, h => by
    simp only [Proc.csubst, Proc.fn] at h ⊢
    exact Proc.fn_csubst P ρ h
  | .recvc k x ys P, ρ, h => by
    simp only [Proc.csubst, Proc.fn, mem_app_or] at h ⊢
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · exact (Proc.fn_csubst P _ h).imp Or.inr CapSubst.Rng.of_eraseL
  | .on k x ys P Q, ρ, h => by
    simp only [Proc.csubst, Proc.fn, mem_app_or] at h ⊢
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact (Proc.fn_csubst P _ h).imp (fun h => Or.inl (Or.inr h)) CapSubst.Rng.of_eraseL
    · exact (Proc.fn_csubst Q ρ h).imp Or.inr id
  | .newce c cp cm τ κ P, ρ, h => by
    simp only [Proc.csubst, Proc.fn, mem_filter_ne3] at h ⊢
    exact (Proc.fn_csubst P ρ h.1).imp (fun h' => ⟨h', h.2⟩) id

/-- `B ▹ Q` has the names of `B` and of `Q` (a binder of `B` can only hide names of `Q`). -/
theorem Proc.fn_thread {n : Name} (Q : Proc) :
    ∀ B : Proc, n ∈ (B ▹ Q).fn → n ∈ B.fn ∨ n ∈ Q.fn
  | .nil, h => Or.inr h
  | .act a B, h => by
    simp only [Proc.thread, Proc.fn, mem_app_or] at h ⊢
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · exact (Proc.fn_thread Q B h).imp Or.inr id
  | .ite p ū B₁ B₂, h => by
    simp only [Proc.thread, Proc.fn, mem_app_or] at h ⊢
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact (Proc.fn_thread Q B₁ h).imp (fun h => Or.inl (Or.inr h)) id
    · exact (Proc.fn_thread Q B₂ h).imp Or.inr id
  | .par B₁ B₂, h => Or.inl h
  | .newc c τ κ B, h => by
    simp only [Proc.thread, Proc.fn, mem_filter_ne] at h ⊢
    exact (Proc.fn_thread Q B h.1).imp (fun h' => ⟨h', h.2⟩) id
  | .newf φ τ B, h => by
    simp only [Proc.thread, Proc.fn, mem_filter_ne] at h ⊢
    exact (Proc.fn_thread Q B h.1).imp (fun h' => ⟨h', h.2⟩) id
  | .ex x τ B, h => by
    simp only [Proc.thread, Proc.fn] at h ⊢
    exact Proc.fn_thread Q B h
  | .recvc k x ys B, h => by
    simp only [Proc.thread, Proc.fn, mem_app_or] at h ⊢
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · exact (Proc.fn_thread Q B h).imp Or.inr id
  | .on k x ys B₁ B₂, h => by
    simp only [Proc.thread, Proc.fn, mem_app_or] at h ⊢
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact (Proc.fn_thread Q B₁ h).imp (fun h => Or.inl (Or.inr h)) id
    · exact (Proc.fn_thread Q B₂ h).imp Or.inr id
  | .newce c cp cm τ κ B, h => by
    simp only [Proc.thread, Proc.fn, mem_filter_ne3] at h ⊢
    exact (Proc.fn_thread Q B h.1).imp (fun h' => ⟨h', h.2⟩) id

theorem paramSubst_rng {n : Name} :
    ∀ (ys : List Var) (es : List Actual), (paramSubst ys es).Rng n → n ∈ Actual.namesL es
  | [], _, ⟨_, _, h, _⟩ => by cases h
  | _ :: _, [], ⟨_, _, h, _⟩ => by cases h
  | y :: ys, .tm t :: es, ⟨x, u, hx, hu⟩ => by
    simp only [paramSubst, Subst.upd] at hx
    simp only [Actual.namesL, Actual.names, mem_app_or]
    split at hx
    · cases hx; exact Or.inl hu
    · exact Or.inr (paramSubst_rng ys es ⟨x, u, hx, hu⟩)
  | y :: ys, .cap w :: es, ⟨x, u, hx, hu⟩ => by
    simp only [Actual.namesL, mem_app_or]
    exact Or.inr (paramSubst_rng ys es ⟨x, u, hx, hu⟩)

theorem paramCSubst_rng {n : Name} :
    ∀ (ys : List Var) (es : List Actual), (paramCSubst ys es).Rng n → n ∈ Actual.namesL es
  | [], _, ⟨_, _, h, _⟩ => by cases h
  | _ :: _, [], ⟨_, _, h, _⟩ => by cases h
  | y :: ys, .cap w :: es, ⟨x, u, hx, hu⟩ => by
    simp only [paramCSubst] at hx
    simp only [Actual.namesL, Actual.names, mem_app_or]
    split at hx
    · cases hx; exact Or.inl hu
    · exact Or.inr (paramCSubst_rng ys es ⟨x, u, hx, hu⟩)
  | y :: ys, .tm t :: es, ⟨x, u, hx, hu⟩ => by
    simp only [Actual.namesL, mem_app_or]
    exact Or.inr (paramCSubst_rng ys es ⟨x, u, hx, hu⟩)

/-- R-PROC: the expansion has the names of the body, the continuation and the actuals. -/
theorem fn_expand {n : Name} {ys : List Var} {B : Proc} {es : List Actual} {Q : Proc}
    (h : n ∈ (expand ys B es Q).fn) : n ∈ B.fn ∨ n ∈ Q.fn ∨ n ∈ Actual.namesL es := by
  unfold expand at h
  rcases Proc.fn_csubst _ _ h with h | h
  · rcases Proc.fn_subst _ _ h with h | h
    · rcases Proc.fn_thread Q B h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (paramSubst_rng ys es h))
  · exact Or.inr (Or.inr (paramCSubst_rng ys es h))

theorem single_rng {x : Var} {v : Term} {n : Name} (h : (Subst.single x v).Rng n) :
    n ∈ v.names := by
  obtain ⟨y, u, hy, hu⟩ := h
  unfold Subst.single at hy
  split at hy
  · cases hy; exact hu
  · cases hy

theorem zipL_rng {n : Name} :
    ∀ (ys : List Var) (ws : List Cap), (CapSubst.zipL ys ws).Rng n → n ∈ Cap.namesL ws
  | [], _, ⟨_, _, h, _⟩ => by cases h
  | _ :: _, [], ⟨_, _, h, _⟩ => by cases h
  | y :: ys, w :: ws, ⟨z, u, hz, hu⟩ => by
    simp only [CapSubst.zipL] at hz
    simp only [Cap.namesL, mem_app_or]
    split at hz
    · cases hz; exact Or.inl hu
    · exact Or.inr (zipL_rng ys ws ⟨z, u, hz, hu⟩)

theorem namesL_map_fut : ∀ φs : List Name, Cap.namesL (φs.map Cap.fut) = φs
  | [] => rfl
  | φ :: φs => by
    simp only [List.map, Cap.namesL, Cap.names]
    rw [namesL_map_fut φs]
    rfl

/-- The continuation of a receive has the names of the process and of the message. -/
theorem fn_recvCont {n : Name} {x : Var} {ys : List Var} {m : Msg} {Q : Proc}
    (h : n ∈ (recvCont x ys m Q).fn) : n ∈ Q.fn ∨ n ∈ m.v.names ++ m.caps := by
  unfold recvCont at h
  rcases Proc.fn_csubst _ _ h with h | h
  · rcases Proc.fn_subst _ _ h with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_append_left _ (single_rng h))
  · have h' := zipL_rng ys _ h
    rw [namesL_map_fut] at h'
    exact Or.inr (List.mem_append_right _ h')

/-- The parts of a send are names of the process. -/
theorem sendView_fn {Q₀ Q : Proc} {k t : Term} {ws : List Cap}
    (h : Q₀.sendView = some (k, t, ws, Q)) {n : Name}
    (hn : n ∈ k.names ∨ n ∈ t.names ∨ n ∈ Cap.namesL ws ∨ n ∈ Q.fn) : n ∈ Q₀.fn := by
  unfold Proc.sendView at h
  split at h
  · cases h
    simp only [Proc.fn, Action.names, mem_app_or]
    rcases hn with hn | hn | hn | hn
    · exact Or.inl (Or.inl hn)
    · exact Or.inl (Or.inr hn)
    · simp [Cap.namesL] at hn
    · exact Or.inr hn
  · cases h
    simp only [Proc.fn, Action.names, mem_app_or]
    rcases hn with hn | hn | hn | hn
    · exact Or.inl (Or.inl (Or.inl hn))
    · exact Or.inl (Or.inl (Or.inr hn))
    · exact Or.inl (Or.inr hn)
    · exact Or.inr hn
  · cases h

/-- The parts of a receive are names of the process. -/
theorem recvView_fn {Q₀ Q : Proc} {k : Term} {x : Var} {ys : List Var}
    (h : Q₀.recvView = some (k, x, ys, Q)) {n : Name} (hn : n ∈ k.names ∨ n ∈ Q.fn) :
    n ∈ Q₀.fn := by
  unfold Proc.recvView at h
  split at h
  · cases h
    simp only [Proc.fn, Action.names, mem_app_or]
    exact hn
  · cases h
    simp only [Proc.fn, mem_app_or]
    exact hn
  · cases h

end StreamLog
