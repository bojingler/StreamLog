/-
StreamLog v0.10.1: strengthening.

A typing judgment depends only on the variables that occur in its subject and
in its obligation: the context may be restricted to any list that contains
them. The rules of §3 ask a new variable to be fresh *for the task* (for the
branch), i.e. for its process, while the context that types the task may hold
further variables (§4.5, R1). The mechanization does not rename tasks, so it
meets that situation by first restricting the context to the variables of
the task; the variable the step chose is then fresh for the context as well.
-/
import StreamLog.Dynamic
import StreamLog.Expand

namespace StreamLog

/-! ### Membership in `vars` -/

theorem Term.mem_varsL_cons {t : Term} {ts : List Term} {x : Var} :
    x ∈ Term.varsL (t :: ts) ↔ x ∈ t.vars ∨ x ∈ Term.varsL ts := by
  show x ∈ t.vars ++ Term.varsL ts ↔ _
  exact List.mem_append

theorem Goal.mem_vars_unify {t₁ t₂ : Term} {G : Goal} {x : Var} :
    x ∈ (Goal.unify t₁ t₂ G).vars ↔ x ∈ t₁.vars ∨ x ∈ t₂.vars ∨ x ∈ G.vars := by
  show x ∈ t₁.vars ++ t₂.vars ++ G.vars ↔ _
  simp only [List.mem_append, or_assoc]

theorem Goal.mem_vars_call {p : PredSym} {ū : List Term} {G : Goal} {x : Var} :
    x ∈ (Goal.call p ū G).vars ↔ x ∈ Term.varsL ū ∨ x ∈ G.vars := by
  show x ∈ Term.varsL ū ++ G.vars ↔ _
  exact List.mem_append

theorem Goal.mem_vars_neg {p : PredSym} {ū : List Term} {G : Goal} {x : Var} :
    x ∈ (Goal.neg p ū G).vars ↔ x ∈ Term.varsL ū ∨ x ∈ G.vars := by
  show x ∈ Term.varsL ū ++ G.vars ↔ _
  exact List.mem_append

theorem Goal.mem_vars_agg {k : AggKind} {d : Term} {zs : List (Var × Ty)} {p : PredSym}
    {ū : List Term} {G : Goal} {x : Var} :
    x ∈ (Goal.agg k d zs p ū G).vars ↔
      x ∈ d.vars ∨ x ∈ zs.map Prod.fst ∨ x ∈ Term.varsL ū ∨ x ∈ G.vars := by
  show x ∈ d.vars ++ zs.map Prod.fst ++ Term.varsL ū ++ G.vars ↔ _
  simp only [List.mem_append, or_assoc]

theorem Goal.mem_vars_ex {y : Var} {τ : Ty} {G : Goal} {x : Var} :
    x ∈ (Goal.ex y τ G).vars ↔ x = y ∨ x ∈ G.vars := by
  show x ∈ y :: G.vars ↔ _
  exact List.mem_cons

/-- A binder of a goal is one of its variables. -/
theorem Goal.mem_vars_of_mem_bv {x : Var} : ∀ {G : Goal}, x ∈ G.bv → x ∈ G.vars
  | .nil, h => by
    have h' : x ∈ ([] : List Var) := h
    cases h'
  | .unify _ _ G, h =>
    Goal.mem_vars_unify.mpr (Or.inr (Or.inr (Goal.mem_vars_of_mem_bv (G := G) h)))
  | .call _ _ G, h => Goal.mem_vars_call.mpr (Or.inr (Goal.mem_vars_of_mem_bv (G := G) h))
  | .ex y _ G, h => by
    have h' : x ∈ y :: G.bv := h
    rcases List.mem_cons.mp h' with e | h''
    · exact Goal.mem_vars_ex.mpr (Or.inl e)
    · exact Goal.mem_vars_ex.mpr (Or.inr (Goal.mem_vars_of_mem_bv h''))
  | .neg _ _ G, h => Goal.mem_vars_neg.mpr (Or.inr (Goal.mem_vars_of_mem_bv (G := G) h))
  | .agg _ _ zs _ _ G, h => by
    have h' : x ∈ zs.map Prod.fst ++ G.bv := h
    rcases List.mem_append.mp h' with hz | hg
    · exact Goal.mem_vars_agg.mpr (Or.inr (Or.inl hz))
    · exact Goal.mem_vars_agg.mpr (Or.inr (Or.inr (Or.inr (Goal.mem_vars_of_mem_bv hg))))

theorem Action.mem_vars_of_mem_bvL {a : Action} {x : Var} (h : x ∈ a.bvL) : x ∈ a.vars := by
  cases a with
  | recv k y =>
    have h' : x ∈ [y] := h
    rw [List.mem_singleton.mp h']
    show y ∈ y :: k.vars
    exact List.mem_cons.mpr (Or.inl rfl)
  | wait k y =>
    have h' : x ∈ [y] := h
    rw [List.mem_singleton.mp h']
    show y ∈ y :: k.vars
    exact List.mem_cons.mpr (Or.inl rfl)
  | send k t =>
    have h' : x ∈ ([] : List Var) := h
    cases h'
  | unify t₁ t₂ =>
    have h' : x ∈ ([] : List Var) := h
    cases h'
  | bind w t =>
    have h' : x ∈ ([] : List Var) := h
    cases h'
  | call q es =>
    have h' : x ∈ ([] : List Var) := h
    cases h'
  | spawn q es =>
    have h' : x ∈ ([] : List Var) := h
    cases h'
  | once p ū =>
    have h' : x ∈ ([] : List Var) := h
    cases h'
  | all kd d t p ū =>
    have h' : x ∈ ([] : List Var) := h
    cases h'
  | sendc k t ws =>
    have h' : x ∈ ([] : List Var) := h
    cases h'
  | group w q es =>
    have h' : x ∈ ([] : List Var) := h
    cases h'

/-- A binder of a process is one of its variables. -/
theorem Proc.mem_vars_of_mem_bv {x : Var} : ∀ {P : Proc}, x ∈ P.bv → x ∈ P.vars
  | .nil, h => by
    have h' : x ∈ ([] : List Var) := h
    cases h'
  | .act a P, h => by
    rw [Proc.bv_act] at h
    show x ∈ a.vars ++ P.vars
    rcases List.mem_append.mp h with h₁ | h₂
    · exact List.mem_append.mpr (Or.inl (Action.mem_vars_of_mem_bvL h₁))
    · exact List.mem_append.mpr (Or.inr (Proc.mem_vars_of_mem_bv h₂))
  | .ite _ ū P Q, h => by
    have h' : x ∈ P.bv ++ Q.bv := h
    show x ∈ Term.varsL ū ++ P.vars ++ Q.vars
    rcases List.mem_append.mp h' with h₁ | h₂
    · exact List.mem_append.mpr
        (Or.inl (List.mem_append.mpr (Or.inr (Proc.mem_vars_of_mem_bv h₁))))
    · exact List.mem_append.mpr (Or.inr (Proc.mem_vars_of_mem_bv h₂))
  | .par P Q, h => by
    have h' : x ∈ P.bv ++ Q.bv := h
    show x ∈ P.vars ++ Q.vars
    rcases List.mem_append.mp h' with h₁ | h₂
    · exact List.mem_append.mpr (Or.inl (Proc.mem_vars_of_mem_bv h₁))
    · exact List.mem_append.mpr (Or.inr (Proc.mem_vars_of_mem_bv h₂))
  | .newc _ _ _ P, h => Proc.mem_vars_of_mem_bv (P := P) h
  | .newf _ _ P, h => Proc.mem_vars_of_mem_bv (P := P) h
  | .ex y _ P, h => by
    have h' : x ∈ y :: P.bv := h
    show x ∈ y :: P.vars
    rcases List.mem_cons.mp h' with e | h''
    · exact List.mem_cons.mpr (Or.inl e)
    · exact List.mem_cons.mpr (Or.inr (Proc.mem_vars_of_mem_bv h''))
  | .recvc k y ys P, h => by
    have h' : x ∈ y :: (ys ++ P.bv) := h
    show x ∈ (y :: (ys ++ k.vars)) ++ P.vars
    rcases List.mem_cons.mp h' with e | h''
    · exact List.mem_append_left _ (List.mem_cons.mpr (Or.inl e))
    · rcases List.mem_append.mp h'' with h₁ | h₂
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ h₁))
      · exact List.mem_append_right _ (Proc.mem_vars_of_mem_bv h₂)
  | .on k y ys P Q, h => by
    have h' : x ∈ y :: (ys ++ (P.bv ++ Q.bv)) := h
    show x ∈ (y :: (ys ++ k.vars)) ++ P.vars ++ Q.vars
    rcases List.mem_cons.mp h' with e | h''
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons.mpr (Or.inl e)))
    · rcases List.mem_append.mp h'' with h₀ | h''
      · exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_cons_of_mem _ (List.mem_append_left _ h₀)))
      · rcases List.mem_append.mp h'' with h₁ | h₂
        · exact List.mem_append_left _ (List.mem_append_right _ (Proc.mem_vars_of_mem_bv h₁))
        · exact List.mem_append_right _ (Proc.mem_vars_of_mem_bv h₂)
  | .newce _ _ _ _ _ P, h => Proc.mem_vars_of_mem_bv (P := P) h

/-! ### Restriction of a context -/

/-- `Γ` restricted to the variables of the list `ks`. -/
def Ctx.restrictL (Γ : Ctx) (ks : List Var) : Ctx := fun x => if x ∈ ks then Γ x else none

namespace Ctx

variable {Γ : Ctx} {ks : List Var}

theorem restrictL_of_mem {x : Var} (h : x ∈ ks) : Γ.restrictL ks x = Γ x := by
  simp [restrictL, h]

theorem restrictL_of_not_mem {x : Var} (h : x ∉ ks) : Γ.restrictL ks x = none := by
  simp [restrictL, h]

theorem restrictL_eq_none {x : Var} (h : Γ x = none) : Γ.restrictL ks x = none := by
  by_cases hk : x ∈ ks
  · rw [restrictL_of_mem hk]
    exact h
  · exact restrictL_of_not_mem hk

theorem restrictL_ne_none {x : Var} (h : Γ.restrictL ks x ≠ none) : x ∈ ks ∧ Γ x ≠ none := by
  by_cases hk : x ∈ ks
  · rw [restrictL_of_mem hk] at h
    exact ⟨hk, h⟩
  · exact absurd (restrictL_of_not_mem hk) h

theorem AllU.restrictL (h : Γ.AllU) : (Γ.restrictL ks).AllU := by
  intro x τ m hx
  by_cases hk : x ∈ ks
  · rw [restrictL_of_mem hk] at hx
    exact h x τ m hx
  · rw [restrictL_of_not_mem hk] at hx
    cases hx

theorem isG_restrictL {x : Var} (hk : x ∈ ks) : (Γ.restrictL ks).isG x = Γ.isG x := by
  unfold Ctx.isG
  rw [restrictL_of_mem hk]

theorem gr_restrictL {t : Term} (hk : ∀ x, x ∈ t.vars → x ∈ ks) :
    (Γ.restrictL ks).gr t ↔ Γ.gr t := by
  constructor
  · intro h x hx
    rw [← isG_restrictL (hk x hx)]
    exact h x hx
  · intro h x hx
    rw [isG_restrictL (hk x hx)]
    exact h x hx

theorem restrictL_mark (Γ : Ctx) (xs ks : List Var) :
    (Γ.mark xs).restrictL ks = (Γ.restrictL ks).mark xs := by
  funext x
  by_cases hk : x ∈ ks
  · simp only [Ctx.mark, restrictL_of_mem hk]
  · simp only [Ctx.mark, restrictL_of_not_mem hk]

theorem restrictL_ext {x : Var} (hx : x ∈ ks) (τ : Ty) (m : Mode) :
    (Γ.ext x τ m).restrictL ks = (Γ.restrictL ks).ext x τ m := by
  funext y
  by_cases hy : y = x
  · rw [hy, restrictL_of_mem hx, Ctx.ext_same, Ctx.ext_same]
  · by_cases hk : y ∈ ks
    · rw [restrictL_of_mem hk, Ctx.ext_other τ m hy, Ctx.ext_other τ m hy,
        restrictL_of_mem hk]
    · rw [restrictL_of_not_mem hk, Ctx.ext_other τ m hy, restrictL_of_not_mem hk]

theorem restrictL_extL : ∀ {Γ₀ : Ctx} (zs : List (Var × Ty)), (∀ z, z ∈ zs → z.1 ∈ ks) →
    (Γ₀.extL zs).restrictL ks = (Γ₀.restrictL ks).extL zs
  | _, [], _ => rfl
  | Γ₀, z :: zs, h => by
    show ((Γ₀.ext z.1 z.2 .u).extL zs).restrictL ks = ((Γ₀.restrictL ks).ext z.1 z.2 .u).extL zs
    rw [restrictL_extL zs (fun z' hz' => h z' (List.mem_cons_of_mem _ hz')),
      restrictL_ext (h z List.mem_cons_self)]

theorem restrictL_markEq {t₁ t₂ : Term} (h₁ : ∀ x, x ∈ t₁.vars → x ∈ ks)
    (h₂ : ∀ x, x ∈ t₂.vars → x ∈ ks) :
    (Γ.markEq t₁ t₂).restrictL ks = (Γ.restrictL ks).markEq t₁ t₂ := by
  by_cases h : Γ.gr t₁ ∨ Γ.gr t₂
  · have h' : (Γ.restrictL ks).gr t₁ ∨ (Γ.restrictL ks).gr t₂ :=
      h.elim (fun g => Or.inl ((gr_restrictL h₁).mpr g))
        (fun g => Or.inr ((gr_restrictL h₂).mpr g))
    rw [Ctx.markEq_of_ground h, Ctx.markEq_of_ground h', restrictL_mark]
  · have n₁ : ¬ Γ.gr t₁ := fun g => h (Or.inl g)
    have n₂ : ¬ Γ.gr t₂ := fun g => h (Or.inr g)
    have n₁' : ¬ (Γ.restrictL ks).gr t₁ := fun g => n₁ ((gr_restrictL h₁).mp g)
    have n₂' : ¬ (Γ.restrictL ks).gr t₂ := fun g => n₂ ((gr_restrictL h₂).mp g)
    rw [Ctx.markEq_of_not_ground n₁ n₂, Ctx.markEq_of_not_ground n₁' n₂']

end Ctx

section Restrict

variable {D : Decls} {Δ : NCtx} {Γ : Ctx} {ks : List Var}

theorem HasTy.restrictL {t : Term} {τ : Ty} (h : HasTy D Δ Γ t τ)
    (hk : ∀ x, x ∈ t.vars → x ∈ ks) : HasTy D Δ (Γ.restrictL ks) t τ :=
  h.congr_ctx (fun x hx σ hσ => by
    obtain ⟨m, hm⟩ := hσ
    exact ⟨m, by rw [Ctx.restrictL_of_mem (hk x hx)]; exact hm⟩)

theorem QArgs.restrictL {sig : List (IO × Ty)} {ū : List Term} (h : QArgs D Δ Γ sig ū)
    (hk : ∀ x, x ∈ Term.varsL ū → x ∈ ks) : QArgs D Δ (Γ.restrictL ks) sig ū := by
  induction h with
  | nil => exact .nil
  | @cons m τ sig u ū hu hg _ ih =>
    have k1 : ∀ x, x ∈ u.vars → x ∈ ks :=
      fun x hx => hk x (Term.mem_varsL_cons.mpr (Or.inl hx))
    exact .cons (hu.restrictL k1) (fun hm => (Ctx.gr_restrictL k1).mpr (hg hm))
      (ih (fun x hx => hk x (Term.mem_varsL_cons.mpr (Or.inr hx))))

theorem Query.restrictL {p : PredSym} {ū : List Term} {Γ₁ : Ctx} (h : Query D Δ Γ p ū Γ₁)
    (hk : ∀ x, x ∈ Term.varsL ū → x ∈ ks) :
    Query D Δ (Γ.restrictL ks) p ū (Γ₁.restrictL ks) := by
  obtain ⟨sig, hs, ha, e⟩ := h
  rw [e]
  exact ⟨sig, hs, ha.restrictL hk, Ctx.restrictL_mark Γ _ ks⟩

theorem PArgs.restrictL {sig : List ParamTy} {es : List Actual} (h : PArgs D Δ Γ sig es)
    (hk : ∀ x, x ∈ Actual.varsL es → x ∈ ks) : PArgs D Δ (Γ.restrictL ks) sig es := by
  induction h with
  | nil => exact .nil
  | @val m τ sig t es ht hg _ ih =>
    have k1 : ∀ x, x ∈ t.vars → x ∈ ks :=
      fun x hx => hk x (List.mem_append.mpr (Or.inl hx))
    exact .val (ht.restrictL k1) (fun hm => (Ctx.gr_restrictL k1).mpr (hg hm))
      (ih (fun x hx => hk x (List.mem_append.mpr (Or.inr hx))))
  | @prom τ sig w es _ ih =>
    exact .prom (ih (fun x hx => hk x (List.mem_append.mpr (Or.inr hx))))

/-- Strengthening for the pure judgment. -/
theorem PTyped.restrictL {O : VSet} {G : Goal} (h : PTyped D Δ O Γ G) :
    ∀ {ks : List Var}, (∀ x, x ∈ G.vars → x ∈ ks) → (∀ x, O x → x ∈ ks) →
      PTyped D Δ O (Γ.restrictL ks) G := by
  induction h with
  | @nil O Γ ho =>
    intro ks _ hO
    exact .nil (fun x hx => by rw [Ctx.isG_restrictL (hO x hx)]; exact ho x hx)
  | @unify O Γ t₁ t₂ τ G h₁ h₂ _ ih =>
    intro ks hk hO
    have k1 : ∀ x, x ∈ t₁.vars → x ∈ ks :=
      fun x hx => hk x (Goal.mem_vars_unify.mpr (Or.inl hx))
    have k2 : ∀ x, x ∈ t₂.vars → x ∈ ks :=
      fun x hx => hk x (Goal.mem_vars_unify.mpr (Or.inr (Or.inl hx)))
    have k3 : ∀ x, x ∈ G.vars → x ∈ ks :=
      fun x hx => hk x (Goal.mem_vars_unify.mpr (Or.inr (Or.inr hx)))
    refine .unify (h₁.restrictL k1) (h₂.restrictL k2) ?_
    rw [← Ctx.restrictL_markEq k1 k2]
    exact ih k3 hO
  | @call O Γ Γ₁ p ū G hq _ ih =>
    intro ks hk hO
    exact .call (hq.restrictL (fun x hx => hk x (Goal.mem_vars_call.mpr (Or.inl hx))))
      (ih (fun x hx => hk x (Goal.mem_vars_call.mpr (Or.inr hx))) hO)
  | @ex O Γ x τ G hx _ ih =>
    intro ks hk hO
    have hxk : x ∈ ks := hk x (Goal.mem_vars_ex.mpr (Or.inl rfl))
    refine .ex (Ctx.restrictL_eq_none hx) ?_
    rw [← Ctx.restrictL_ext hxk]
    exact ih (fun y hy => hk y (Goal.mem_vars_ex.mpr (Or.inr hy)))
      (fun y hy => hy.elim (hO y) (fun e => by rw [e]; exact hxk))
  | @neg O Γ Γ₁ p ū G hq hgr _ ih =>
    intro ks hk hO
    have k1 : ∀ x, x ∈ Term.varsL ū → x ∈ ks :=
      fun x hx => hk x (Goal.mem_vars_neg.mpr (Or.inl hx))
    exact .neg (hq.restrictL k1)
      (fun u hu => (Ctx.gr_restrictL (fun x hx => k1 x (Term.mem_varsL.mpr ⟨u, hu, hx⟩))).mpr
        (hgr u hu))
      (ih (fun x hx => hk x (Goal.mem_vars_neg.mpr (Or.inr hx))) hO)
  | @agg O Γ Γ₁ k d zs p ū G τ hz hnd hq hgr hgz hres hd _ ih =>
    intro ks hk hO
    have kd : ∀ x, x ∈ d.vars → x ∈ ks := fun x hx => hk x (Goal.mem_vars_agg.mpr (Or.inl hx))
    have kz : ∀ z, z ∈ zs → z.1 ∈ ks := fun z hz' =>
      hk z.1 (Goal.mem_vars_agg.mpr (Or.inr (Or.inl (List.mem_map.mpr ⟨z, hz', rfl⟩))))
    have ku : ∀ x, x ∈ Term.varsL ū → x ∈ ks :=
      fun x hx => hk x (Goal.mem_vars_agg.mpr (Or.inr (Or.inr (Or.inl hx))))
    have hq' := hq.restrictL ku
    rw [Ctx.restrictL_extL zs kz] at hq'
    refine .agg (fun z hz' => Ctx.restrictL_eq_none (hz z hz')) hnd hq' (fun x hx hn => ?_)
      (fun z hz' => ?_) hres (hd.restrictL kd) ?_
    · rw [Ctx.isG_restrictL (ku x hx)]; exact hgr x hx hn
    · rw [Ctx.isG_restrictL (kz z hz')]; exact hgz z hz'
    · rw [← Ctx.restrictL_mark]
      exact ih (fun x hx => hk x (Goal.mem_vars_agg.mpr (Or.inr (Or.inr (Or.inr hx))))) hO

end Restrict

section RestrictProc

variable {D : Decls} {O : VSet} {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {P : Proc}

/-- Strengthening for the process judgment. -/
theorem Typed.restrictL (h : Typed D O Γ Δ Pi P) :
    ∀ {ks : List Var}, (∀ x, x ∈ P.vars → x ∈ ks) → (∀ x, O x → x ∈ ks) →
      Typed D O (Γ.restrictL ks) Δ Pi P := by
  induction h with
  | @nil Γ Δ Pi ho hpi =>
    intro ks _ hO
    exact .nil (fun x hx => by rw [Ctx.isG_restrictL (hO x hx)]; exact ho x hx) hpi
  | @send Γ Δ Pi k t τ P hk hgk ht hgt _ ih =>
    intro ks hks hO
    have k1 : ∀ x, x ∈ k.vars → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, Action.vars, hx])
    have k2 : ∀ x, x ∈ t.vars → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, Action.vars, hx])
    have k3 : ∀ x, x ∈ P.vars → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, Action.vars, hx])
    exact .send (hk.restrictL k1) ((Ctx.gr_restrictL k1).mpr hgk) (ht.restrictL k2)
      ((Ctx.gr_restrictL k2).mpr hgt) (ih k3 hO)
  | @recv Γ Δ Pi k x τ P hk hgk hx hpx hτm _ ih =>
    intro ks hks hO
    have k1 : ∀ y, y ∈ k.vars → y ∈ ks :=
      fun y hy => hks y (by simp [Proc.vars, Action.vars, hy])
    have k2 : x ∈ ks := hks x (by simp [Proc.vars, Action.vars])
    have k3 : ∀ y, y ∈ P.vars → y ∈ ks :=
      fun y hy => hks y (by simp [Proc.vars, Action.vars, hy])
    refine .recv (hk.restrictL k1) ((Ctx.gr_restrictL k1).mpr hgk)
      (Ctx.restrictL_eq_none hx) hpx hτm ?_
    rw [← Ctx.restrictL_ext k2]
    exact ih k3 hO
  | @unify Γ Δ Pi t₁ t₂ τ P h₁ h₂ _ ih =>
    intro ks hks hO
    have k1 : ∀ x, x ∈ t₁.vars → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, Action.vars, hx])
    have k2 : ∀ x, x ∈ t₂.vars → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, Action.vars, hx])
    have k3 : ∀ x, x ∈ P.vars → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, Action.vars, hx])
    refine .unify (h₁.restrictL k1) (h₂.restrictL k2) ?_
    rw [← Ctx.restrictL_markEq k1 k2]
    exact ih k3 hO
  | @bind Γ Δ Pi w t τ P hw ht hg _ ih =>
    intro ks hks hO
    have k1 : ∀ x, x ∈ t.vars → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, Action.vars, hx])
    have k2 : ∀ x, x ∈ P.vars → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, Action.vars, hx])
    exact .bind hw (ht.restrictL k1) ((Ctx.gr_restrictL k1).mpr hg) (ih k2 hO)
  | @wait Γ Δ Pi k x τ P hk hgk hx hpx _ ih =>
    intro ks hks hO
    have k1 : ∀ y, y ∈ k.vars → y ∈ ks :=
      fun y hy => hks y (by simp [Proc.vars, Action.vars, hy])
    have k2 : x ∈ ks := hks x (by simp [Proc.vars, Action.vars])
    have k3 : ∀ y, y ∈ P.vars → y ∈ ks :=
      fun y hy => hks y (by simp [Proc.vars, Action.vars, hy])
    refine .wait (hk.restrictL k1) ((Ctx.gr_restrictL k1).mpr hgk)
      (Ctx.restrictL_eq_none hx) hpx ?_
    rw [← Ctx.restrictL_ext k2]
    exact ih k3 hO
  | @call Γ Δ Pi q sig es P hs ha hnd hcaps _ ih =>
    intro ks hks hO
    have k1 : ∀ x, x ∈ Actual.varsL es → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, Action.vars, hx])
    have k2 : ∀ x, x ∈ P.vars → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, Action.vars, hx])
    refine .call hs (ha.restrictL k1) hnd hcaps ?_
    rw [← Ctx.restrictL_mark]
    exact ih k2 hO
  | @spawn Γ Δ Pi q sig es P hs hall ha hnd hcaps _ ih =>
    intro ks hks hO
    have k1 : ∀ x, x ∈ Actual.varsL es → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, Action.vars, hx])
    have k2 : ∀ x, x ∈ P.vars → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, Action.vars, hx])
    exact .spawn hs hall (ha.restrictL k1) hnd hcaps (ih k2 hO)
  | @once Γ Γ₁ Δ Pi p ū P hq _ ih =>
    intro ks hks hO
    have k1 : ∀ x, x ∈ Term.varsL ū → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, Action.vars, hx])
    have k2 : ∀ x, x ∈ P.vars → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, Action.vars, hx])
    exact .once (hq.restrictL k1) (ih k2 hO)
  | @ite Γ Γ₁ Δ Pi p ū P₁ P₂ hq _ _ ih₁ ih₂ =>
    intro ks hks hO
    have k1 : ∀ x, x ∈ Term.varsL ū → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, hx])
    have k2 : ∀ x, x ∈ P₁.vars → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, hx])
    have k3 : ∀ x, x ∈ P₂.vars → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, hx])
    exact .ite (hq.restrictL k1) (ih₁ k2 hO) (ih₂ k3 hO)
  | @all Γ Γ₁ Δ Pi kd d t τ p ū P hq ht hg hd hnf hgpu _ ih =>
    intro ks hks hO
    have k1 : ∀ x, x ∈ d.vars → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, Action.vars, hx])
    have k2 : ∀ x, x ∈ t.vars → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, Action.vars, hx])
    have k3 : ∀ x, x ∈ Term.varsL ū → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, Action.vars, hx])
    have k4 : ∀ x, x ∈ P.vars → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, Action.vars, hx])
    refine .all (hq.restrictL k3) (ht.restrictL k2) ((Ctx.gr_restrictL k2).mpr hg)
      (hd.restrictL k1) hnf hgpu ?_
    rw [← Ctx.restrictL_mark]
    exact ih k4 hO
  | @par Γ Δ Pi Pi₁ Pi₂ P Q hs _ _ ih₁ ih₂ =>
    intro ks hks hO
    have k1 : ∀ x, x ∈ P.vars → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, hx])
    have k2 : ∀ x, x ∈ Q.vars → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, hx])
    exact .par hs (ih₁ k1 hO) (ih₂ k2 hO)
  | @newc Γ Δ Pi c τ κ P hc _ ih =>
    intro ks hks hO
    exact .newc hc (ih hks hO)
  | @newf Γ Δ Pi φ τ P hφ hpi _ ih =>
    intro ks hks hO
    exact .newf hφ hpi (ih hks hO)
  | @ex Γ Δ Pi x τ P hx hpx _ ih =>
    intro ks hks hO
    have k2 : x ∈ ks := hks x (by simp [Proc.vars])
    have k3 : ∀ y, y ∈ P.vars → y ∈ ks := fun y hy => hks y (by simp [Proc.vars, hy])
    refine .ex (Ctx.restrictL_eq_none hx) hpx ?_
    rw [← Ctx.restrictL_ext k2]
    exact ih k3 hO
  | @sendc Γ Δ Pi k t τ σs ws P hk hgk ht hgt hnd hlen hcaps _ ih =>
    intro ks hks hO
    have k1 : ∀ x, x ∈ k.vars → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, Action.vars, hx])
    have k2 : ∀ x, x ∈ t.vars → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, Action.vars, hx])
    have k3 : ∀ x, x ∈ P.vars → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, Action.vars, hx])
    exact .sendc (hk.imp (·.restrictL k1) (·.restrictL k1)) ((Ctx.gr_restrictL k1).mpr hgk)
      (ht.restrictL k2) ((Ctx.gr_restrictL k2).mpr hgt) hnd hlen hcaps (ih k3 hO)
  | @recvc Γ Δ Pi k x ys τ σs P hk hgk hx hpx hys hnd hlen hτm _ ih =>
    intro ks hks hO
    have k1 : ∀ y, y ∈ k.vars → y ∈ ks :=
      fun y hy => hks y (by simp [Proc.vars, hy])
    have k2 : x ∈ ks := hks x (by simp [Proc.vars])
    have k3 : ∀ y, y ∈ P.vars → y ∈ ks :=
      fun y hy => hks y (by simp [Proc.vars, hy])
    refine .recvc (hk.imp (·.restrictL k1) (·.restrictL k1)) ((Ctx.gr_restrictL k1).mpr hgk)
      (Ctx.restrictL_eq_none hx) hpx
      (fun y hy => ⟨Ctx.restrictL_eq_none (hys y hy).1, (hys y hy).2⟩) hnd hlen hτm ?_
    rw [← Ctx.restrictL_ext k2]
    exact ih k3 hO
  | @on Γ Δ Pi k x ys τ σs P Q hk hgk hx hpx hys hnd hlen hτm _ _ ih₁ ih₂ =>
    intro ks hks hO
    have k1 : ∀ y, y ∈ k.vars → y ∈ ks :=
      fun y hy => hks y (by simp [Proc.vars, hy])
    have k2 : x ∈ ks := hks x (by simp [Proc.vars])
    have k3 : ∀ y, y ∈ P.vars → y ∈ ks :=
      fun y hy => hks y (by simp [Proc.vars, hy])
    have k4 : ∀ y, y ∈ Q.vars → y ∈ ks :=
      fun y hy => hks y (by simp [Proc.vars, hy])
    refine .on (hk.imp (·.restrictL k1) (·.restrictL k1)) ((Ctx.gr_restrictL k1).mpr hgk)
      (Ctx.restrictL_eq_none hx) hpx
      (fun y hy => ⟨Ctx.restrictL_eq_none (hys y hy).1, (hys y hy).2⟩) hnd hlen hτm ?_ (ih₂ k4 hO)
    rw [← Ctx.restrictL_ext k2]
    exact ih₁ k3 hO
  | @group Γ Δ Pi w q sig es P hs hall ha hnd hcaps hw hpw _ ih =>
    intro ks hks hO
    have k1 : ∀ x, x ∈ Actual.varsL es → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, Action.vars, hx])
    have k2 : ∀ x, x ∈ P.vars → x ∈ ks :=
      fun x hx => hks x (by simp [Proc.vars, Action.vars, hx])
    exact .group hs hall (ha.restrictL k1) hnd hcaps hw hpw (ih k2 hO)
  | @newce Γ Δ Pi c cp cm μ κ P hc hcp hcm h₁ h₂ h₃ _ ih =>
    intro ks hks hO
    exact .newce hc hcp hcm h₁ h₂ h₃ (ih hks hO)

end RestrictProc

end StreamLog
