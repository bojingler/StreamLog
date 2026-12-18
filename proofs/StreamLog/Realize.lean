/-
StreamLog v0.10.1, §4.2: Lemma 4(iii), steps that realize their continuation
context.

The lemma has two parts.

* (iii-a) *Lifting*: a step that introduces a variable (only R-EXISTS does)
  has a representative, by the same rule, whose variable is outside any
  given finite set (`dom Γ'`), and the two successors differ by a renaming
  of that variable (`lemma4_iiia`, `Proc.ex_rename`).
* (iii-b) *Realization*, for the three kinds of step:
  a value for a binder (`lemma4_iiib_value`), a unifier
  (`Realizes.seq`, `lemma4_iiib_unifier`, with the instances
  `lemma4_iiib_unify`, `lemma4_iiib_dest`, `lemma4_iiib_answer`,
  `lemma4_iiib_once`), and a new variable (`lemma4_iiib_newvar`,
  `lemma4_iii_exists`). The unifier instances take `MguTyped` as a premise;
  it is proved (`mguTyped`, in `Unify`), and `lemma4_iiib_unify'`,
  `lemma4_iiib_dest'`, `lemma4_iiib_answer'`, `lemma4_iiib_once'` are the
  instances with it discharged.

Each (iii-b) statement has two halves: the new substitution realizes the
continuation context over the new residual context, and the successor of the
realized process is the continuation under the new substitution. The second
half is an equation between raw processes; it needs the capture-avoiding
convention (`Proc.BindersApart`, R11) and is proved from the two general
facts `Proc.subst_comp` and `Proc.subst_congr`.

Theorem 1 (`Preservation.lean`) does not use this file: a runtime task is
typed directly under an all-`ᵘ` context, so its proof needs Lemma 1 with
(U2)/(U3) and no realization.
-/
import StreamLog.PresAux

namespace StreamLog

/-! ### Substitutions under binders -/

theorem Subst.app_congr {σ₁ σ₂ : Subst} {x : Var} (h : σ₁ x = σ₂ x) :
    σ₁.app x = σ₂.app x := by
  unfold Subst.app
  rw [h]

theorem Subst.erase_congr {σ₁ σ₂ : Subst} {x : Var} (y : Var) (h : σ₁ x = σ₂ x) :
    (σ₁.erase y) x = (σ₂.erase y) x := by
  unfold Subst.erase
  rw [h]

theorem Subst.under_congr {σ₁ σ₂ : Subst} {x : Var} (a : Action) (h : σ₁ x = σ₂ x) :
    (σ₁.under a) x = (σ₂.under a) x := by
  unfold Subst.under
  cases a.bv with
  | none => exact h
  | some y => exact Subst.erase_congr y h

theorem Subst.erase_eq_some {θ : Subst} {y x : Var} {t : Term} (h : (θ.erase y) x = some t) :
    θ x = some t := by
  by_cases hxy : x = y
  · rw [hxy] at h
    simp [Subst.erase] at h
  · simpa [Subst.erase, hxy] using h

theorem Subst.under_eq_some {θ : Subst} (a : Action) {x : Var} {t : Term}
    (h : (θ.under a) x = some t) : θ x = some t := by
  unfold Subst.under at h
  cases hb : a.bv with
  | none =>
    rw [hb] at h
    exact h
  | some y =>
    rw [hb] at h
    exact Subst.erase_eq_some h

/-- Composition commutes with a binder `y`, unless `θ` acts on `y` and `y`
occurs in the range of `ρ`. -/
theorem Subst.comp_erase {ρ θ : Subst} {y : Var}
    (h : θ y ≠ none → ∀ z t, ρ z = some t → y ∉ t.vars) :
    (ρ.erase y).comp (θ.erase y) = (ρ.comp θ).erase y := by
  funext z
  by_cases hz : z = y
  · rw [hz]
    simp [Subst.comp, Subst.erase]
  · cases hρ : ρ z with
    | none => simp [Subst.comp, Subst.erase, hz, hρ]
    | some t =>
      have e : t.subst (θ.erase y) = t.subst θ := by
        refine Term.subst_congr t (fun v hv => ?_)
        by_cases hvy : v = y
        · rw [hvy] at hv ⊢
          have hθ : θ y = none := Classical.byContradiction (fun hne => h hne z t hρ hv)
          simp [Subst.app, Subst.erase, hθ]
        · simp [Subst.app, Subst.erase, hvy]
      simp [Subst.comp, Subst.erase, hz, hρ, e]

theorem Subst.comp_under {ρ θ : Subst} (a : Action)
    (h : ∀ y, a.bv = some y → θ y ≠ none → ∀ z t, ρ z = some t → y ∉ t.vars) :
    (ρ.under a).comp (θ.under a) = (ρ.comp θ).under a := by
  unfold Subst.under
  cases hb : a.bv with
  | none => rfl
  | some y => exact Subst.comp_erase (h y hb)

theorem Subst.seq_eq_none {ρ θ : Subst} {x : Var} : (ρ ;ₛ θ) x = none ↔ ρ x = none := by
  cases h : ρ x <;> simp [Subst.seq, h]

theorem Subst.seq_app {ρ θ : Subst} {x : Var} (h : ρ x ≠ none) :
    (ρ ;ₛ θ).app x = (ρ.app x).subst θ := by
  cases hx : ρ x with
  | none => exact absurd hx h
  | some t =>
    have e : (ρ ;ₛ θ) x = some (t.subst θ) := by simp [Subst.seq, hx]
    rw [Subst.app_of_some e, Subst.app_of_some hx]

/-! ### Composition and congruence of substitutions on processes -/

theorem Term.subst_congr' {σ₁ σ₂ : Subst} (t : Term) (h : ∀ x, x ∈ t.vars → σ₁ x = σ₂ x) :
    t.subst σ₁ = t.subst σ₂ :=
  Term.subst_congr t (fun x hx => Subst.app_congr (h x hx))

theorem Term.substL_congr' {σ₁ σ₂ : Subst} (ts : List Term)
    (h : ∀ x, x ∈ Term.varsL ts → σ₁ x = σ₂ x) : Term.substL σ₁ ts = Term.substL σ₂ ts :=
  Term.substL_congr ts (fun x hx => Subst.app_congr (h x hx))

theorem Actual.subst_comp (ρ θ : Subst) (e : Actual) :
    (e.subst ρ).subst θ = e.subst (ρ.comp θ) := by
  cases e with
  | tm t =>
    show Actual.tm ((t.subst ρ).subst θ) = Actual.tm (t.subst (ρ.comp θ))
    rw [Term.subst_comp]
  | cap w => rfl

theorem Actual.substL_comp (ρ θ : Subst) : ∀ es : List Actual,
    (es.map (Actual.subst ρ)).map (Actual.subst θ) = es.map (Actual.subst (ρ.comp θ))
  | [] => rfl
  | e :: es => by
    show (e.subst ρ).subst θ :: (es.map (Actual.subst ρ)).map (Actual.subst θ) =
      e.subst (ρ.comp θ) :: es.map (Actual.subst (ρ.comp θ))
    rw [Actual.subst_comp, Actual.substL_comp ρ θ es]

theorem Actual.substL_congr {σ₁ σ₂ : Subst} : ∀ es : List Actual,
    (∀ x, x ∈ Actual.varsL es → σ₁ x = σ₂ x) →
    es.map (Actual.subst σ₁) = es.map (Actual.subst σ₂)
  | [], _ => rfl
  | .tm t :: es, h => by
    have ht : t.subst σ₁ = t.subst σ₂ :=
      Term.subst_congr' t (fun x hx => h x (by simp [Actual.varsL, Actual.vars, hx]))
    have ih := Actual.substL_congr es (fun x hx => h x (by simp [Actual.varsL, hx]))
    show Actual.tm (t.subst σ₁) :: es.map (Actual.subst σ₁) =
      Actual.tm (t.subst σ₂) :: es.map (Actual.subst σ₂)
    rw [ht, ih]
  | .cap w :: es, h => by
    have ih := Actual.substL_congr es (fun x hx => h x (by simp [Actual.varsL, hx]))
    show Actual.cap w :: es.map (Actual.subst σ₁) = Actual.cap w :: es.map (Actual.subst σ₂)
    rw [ih]

theorem Action.bv_subst (θ : Subst) (a : Action) : (a.subst θ).bv = a.bv := by
  cases a <;> rfl

theorem Action.subst_comp (ρ θ : Subst) (a : Action) :
    (a.subst ρ).subst θ = a.subst (ρ.comp θ) := by
  cases a <;>
    simp only [Action.subst, Term.subst_comp, Term.substL_comp, Actual.substL_comp]

theorem Action.subst_congr {σ₁ σ₂ : Subst} (a : Action)
    (h : ∀ x, x ∈ a.vars → σ₁ x = σ₂ x) : a.subst σ₁ = a.subst σ₂ := by
  cases a with
  | send k t =>
    show Action.send (k.subst σ₁) (t.subst σ₁) = Action.send (k.subst σ₂) (t.subst σ₂)
    rw [Term.subst_congr' k (fun x hx => h x (by simp [Action.vars, hx])),
      Term.subst_congr' t (fun x hx => h x (by simp [Action.vars, hx]))]
  | recv k y =>
    show Action.recv (k.subst σ₁) y = Action.recv (k.subst σ₂) y
    rw [Term.subst_congr' k (fun x hx => h x (by simp [Action.vars, hx]))]
  | unify t₁ t₂ =>
    show Action.unify (t₁.subst σ₁) (t₂.subst σ₁) = Action.unify (t₁.subst σ₂) (t₂.subst σ₂)
    rw [Term.subst_congr' t₁ (fun x hx => h x (by simp [Action.vars, hx])),
      Term.subst_congr' t₂ (fun x hx => h x (by simp [Action.vars, hx]))]
  | bind w t =>
    show Action.bind w (t.subst σ₁) = Action.bind w (t.subst σ₂)
    rw [Term.subst_congr' t (fun x hx => h x (by simp [Action.vars, hx]))]
  | wait k y =>
    show Action.wait (k.subst σ₁) y = Action.wait (k.subst σ₂) y
    rw [Term.subst_congr' k (fun x hx => h x (by simp [Action.vars, hx]))]
  | call q es =>
    show Action.call q (es.map (Actual.subst σ₁)) = Action.call q (es.map (Actual.subst σ₂))
    rw [Actual.substL_congr es (fun x hx => h x hx)]
  | spawn q es =>
    show Action.spawn q (es.map (Actual.subst σ₁)) = Action.spawn q (es.map (Actual.subst σ₂))
    rw [Actual.substL_congr es (fun x hx => h x hx)]
  | once p ū =>
    show Action.once p (Term.substL σ₁ ū) = Action.once p (Term.substL σ₂ ū)
    rw [Term.substL_congr' ū (fun x hx => h x hx)]
  | all kd d t p ū =>
    show Action.all kd (d.subst σ₁) (t.subst σ₁) p (Term.substL σ₁ ū) =
      Action.all kd (d.subst σ₂) (t.subst σ₂) p (Term.substL σ₂ ū)
    rw [Term.subst_congr' d (fun x hx => h x (by simp [Action.vars, hx])),
      Term.subst_congr' t (fun x hx => h x (by simp [Action.vars, hx])),
      Term.substL_congr' ū (fun x hx => h x (by simp [Action.vars, hx]))]
  | sendc k t ws =>
    show Action.sendc (k.subst σ₁) (t.subst σ₁) ws = Action.sendc (k.subst σ₂) (t.subst σ₂) ws
    rw [Term.subst_congr' k (fun x hx => h x (by simp [Action.vars, hx])),
      Term.subst_congr' t (fun x hx => h x (by simp [Action.vars, hx]))]
  | group w q es =>
    show Action.group w q (es.map (Actual.subst σ₁)) = Action.group w q (es.map (Actual.subst σ₂))
    rw [Actual.substL_congr es (fun x hx => h x hx)]

/-- `(Pρ)θ = P(ρθ)` with the ordinary composite, for a representative of `P`
in which no binder is both in the domain of `θ` and in the range of `ρ`. -/
theorem Proc.subst_comp : ∀ (P : Proc) (ρ θ : Subst),
    (∀ y, y ∈ P.bv → θ y ≠ none → ∀ z t, ρ z = some t → y ∉ t.vars) →
    (P.subst ρ).subst θ = P.subst (ρ.comp θ)
  | .nil, _, _, _ => rfl
  | .act a P, ρ, θ, h => by
    have e₁ : θ.under (a.subst ρ) = θ.under a := by
      unfold Subst.under
      rw [Action.bv_subst]
    have hbv : ∀ y, a.bv = some y → y ∈ (Proc.act a P).bv := fun y hy => by
      simp [Proc.bv, hy]
    have e₂ : (ρ.under a).comp (θ.under a) = (ρ.comp θ).under a :=
      Subst.comp_under a (fun y hy => h y (hbv y hy))
    have ih := Proc.subst_comp P (ρ.under a) (θ.under a)
      (fun y hy hθ z t hz => h y (Proc.mem_bv_act hy) (Subst.under_dom_sub a hθ) z t
        (Subst.under_eq_some a hz))
    show Proc.act ((a.subst ρ).subst θ) ((P.subst (ρ.under a)).subst (θ.under (a.subst ρ))) =
      Proc.act (a.subst (ρ.comp θ)) (P.subst ((ρ.comp θ).under a))
    rw [e₁, ih, e₂, Action.subst_comp]
  | .ite p ū P Q, ρ, θ, h => by
    have ihP := Proc.subst_comp P ρ θ (fun y hy => h y (by
      show y ∈ P.bv ++ Q.bv
      exact List.mem_append_left _ hy))
    have ihQ := Proc.subst_comp Q ρ θ (fun y hy => h y (by
      show y ∈ P.bv ++ Q.bv
      exact List.mem_append_right _ hy))
    show Proc.ite p (Term.substL θ (Term.substL ρ ū)) ((P.subst ρ).subst θ)
        ((Q.subst ρ).subst θ) =
      Proc.ite p (Term.substL (ρ.comp θ) ū) (P.subst (ρ.comp θ)) (Q.subst (ρ.comp θ))
    rw [Term.substL_comp, ihP, ihQ]
  | .par P Q, ρ, θ, h => by
    have ihP := Proc.subst_comp P ρ θ (fun y hy => h y (by
      show y ∈ P.bv ++ Q.bv
      exact List.mem_append_left _ hy))
    have ihQ := Proc.subst_comp Q ρ θ (fun y hy => h y (by
      show y ∈ P.bv ++ Q.bv
      exact List.mem_append_right _ hy))
    show Proc.par ((P.subst ρ).subst θ) ((Q.subst ρ).subst θ) =
      Proc.par (P.subst (ρ.comp θ)) (Q.subst (ρ.comp θ))
    rw [ihP, ihQ]
  | .newc c τ κ P, ρ, θ, h => by
    have ih := Proc.subst_comp P ρ θ (fun y hy => h y hy)
    show Proc.newc c τ κ ((P.subst ρ).subst θ) = Proc.newc c τ κ (P.subst (ρ.comp θ))
    rw [ih]
  | .newf φ τ P, ρ, θ, h => by
    have ih := Proc.subst_comp P ρ θ (fun y hy => h y hy)
    show Proc.newf φ τ ((P.subst ρ).subst θ) = Proc.newf φ τ (P.subst (ρ.comp θ))
    rw [ih]
  | .ex x τ P, ρ, θ, h => by
    have hx : x ∈ (Proc.ex x τ P).bv := by
      show x ∈ x :: P.bv
      exact List.mem_cons_self
    have ih := Proc.subst_comp P (ρ.erase x) (θ.erase x)
      (fun y hy hθ z t hz => h y (by
        show y ∈ x :: P.bv
        exact List.mem_cons_of_mem _ hy) (Subst.erase_dom_sub hθ) z t (Subst.erase_eq_some hz))
    show Proc.ex x τ ((P.subst (ρ.erase x)).subst (θ.erase x)) =
      Proc.ex x τ (P.subst ((ρ.comp θ).erase x))
    rw [ih, Subst.comp_erase (h x hx)]
  | .recvc k x ys P, ρ, θ, h => by
    have hx : x ∈ (Proc.recvc k x ys P).bv := by
      show x ∈ x :: (ys ++ P.bv)
      exact List.mem_cons_self
    have ih := Proc.subst_comp P (ρ.erase x) (θ.erase x)
      (fun y hy hθ z t hz => h y (by
        show y ∈ x :: (ys ++ P.bv)
        exact List.mem_cons_of_mem _ (List.mem_append_right _ hy))
        (Subst.erase_dom_sub hθ) z t (Subst.erase_eq_some hz))
    show Proc.recvc ((k.subst ρ).subst θ) x ys ((P.subst (ρ.erase x)).subst (θ.erase x)) =
      Proc.recvc (k.subst (ρ.comp θ)) x ys (P.subst ((ρ.comp θ).erase x))
    rw [ih, Subst.comp_erase (h x hx), Term.subst_comp]
  | .on k x ys P Q, ρ, θ, h => by
    have hx : x ∈ (Proc.on k x ys P Q).bv := by
      show x ∈ x :: (ys ++ (P.bv ++ Q.bv))
      exact List.mem_cons_self
    have ihP := Proc.subst_comp P (ρ.erase x) (θ.erase x)
      (fun y hy hθ z t hz => h y (by
        show y ∈ x :: (ys ++ (P.bv ++ Q.bv))
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hy)))
        (Subst.erase_dom_sub hθ) z t (Subst.erase_eq_some hz))
    have ihQ := Proc.subst_comp Q ρ θ (fun y hy => h y (by
      show y ∈ x :: (ys ++ (P.bv ++ Q.bv))
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hy))))
    show Proc.on ((k.subst ρ).subst θ) x ys ((P.subst (ρ.erase x)).subst (θ.erase x))
        ((Q.subst ρ).subst θ) =
      Proc.on (k.subst (ρ.comp θ)) x ys (P.subst ((ρ.comp θ).erase x)) (Q.subst (ρ.comp θ))
    rw [ihP, ihQ, Subst.comp_erase (h x hx), Term.subst_comp]
  | .newce c cp cm τ κ P, ρ, θ, h => by
    have ih := Proc.subst_comp P ρ θ (fun y hy => h y hy)
    show Proc.newce c cp cm τ κ ((P.subst ρ).subst θ) = Proc.newce c cp cm τ κ (P.subst (ρ.comp θ))
    rw [ih]

/-- A substitution acts on a process only through its values on the
variables of the process. -/
theorem Proc.subst_congr : ∀ (P : Proc) (σ₁ σ₂ : Subst),
    (∀ x, x ∈ P.vars → σ₁ x = σ₂ x) → P.subst σ₁ = P.subst σ₂
  | .nil, _, _, _ => rfl
  | .act a P, σ₁, σ₂, h => by
    have ea := Action.subst_congr a (fun x hx => h x (by simp [Proc.vars, hx]))
    have ih := Proc.subst_congr P (σ₁.under a) (σ₂.under a)
      (fun x hx => Subst.under_congr a (h x (by simp [Proc.vars, hx])))
    show Proc.act (a.subst σ₁) (P.subst (σ₁.under a)) =
      Proc.act (a.subst σ₂) (P.subst (σ₂.under a))
    rw [ea, ih]
  | .ite p ū P Q, σ₁, σ₂, h => by
    have eu := Term.substL_congr' ū (fun x hx => h x (by simp [Proc.vars, hx]))
    have ihP := Proc.subst_congr P σ₁ σ₂ (fun x hx => h x (by simp [Proc.vars, hx]))
    have ihQ := Proc.subst_congr Q σ₁ σ₂ (fun x hx => h x (by simp [Proc.vars, hx]))
    show Proc.ite p (Term.substL σ₁ ū) (P.subst σ₁) (Q.subst σ₁) =
      Proc.ite p (Term.substL σ₂ ū) (P.subst σ₂) (Q.subst σ₂)
    rw [eu, ihP, ihQ]
  | .par P Q, σ₁, σ₂, h => by
    have ihP := Proc.subst_congr P σ₁ σ₂ (fun x hx => h x (by simp [Proc.vars, hx]))
    have ihQ := Proc.subst_congr Q σ₁ σ₂ (fun x hx => h x (by simp [Proc.vars, hx]))
    show Proc.par (P.subst σ₁) (Q.subst σ₁) = Proc.par (P.subst σ₂) (Q.subst σ₂)
    rw [ihP, ihQ]
  | .newc c τ κ P, σ₁, σ₂, h => by
    have ih := Proc.subst_congr P σ₁ σ₂ (fun x hx => h x hx)
    show Proc.newc c τ κ (P.subst σ₁) = Proc.newc c τ κ (P.subst σ₂)
    rw [ih]
  | .newf φ τ P, σ₁, σ₂, h => by
    have ih := Proc.subst_congr P σ₁ σ₂ (fun x hx => h x hx)
    show Proc.newf φ τ (P.subst σ₁) = Proc.newf φ τ (P.subst σ₂)
    rw [ih]
  | .ex y τ P, σ₁, σ₂, h => by
    have ih := Proc.subst_congr P (σ₁.erase y) (σ₂.erase y)
      (fun x hx => Subst.erase_congr y (h x (by simp [Proc.vars, hx])))
    show Proc.ex y τ (P.subst (σ₁.erase y)) = Proc.ex y τ (P.subst (σ₂.erase y))
    rw [ih]
  | .recvc k y ys P, σ₁, σ₂, h => by
    have ek := Term.subst_congr' k (fun x hx => h x (by simp [Proc.vars, hx]))
    have ih := Proc.subst_congr P (σ₁.erase y) (σ₂.erase y)
      (fun x hx => Subst.erase_congr y (h x (by simp [Proc.vars, hx])))
    show Proc.recvc (k.subst σ₁) y ys (P.subst (σ₁.erase y)) =
      Proc.recvc (k.subst σ₂) y ys (P.subst (σ₂.erase y))
    rw [ek, ih]
  | .on k y ys P Q, σ₁, σ₂, h => by
    have ek := Term.subst_congr' k (fun x hx => h x (by simp [Proc.vars, hx]))
    have ihP := Proc.subst_congr P (σ₁.erase y) (σ₂.erase y)
      (fun x hx => Subst.erase_congr y (h x (by simp [Proc.vars, hx])))
    have ihQ := Proc.subst_congr Q σ₁ σ₂ (fun x hx => h x (by simp [Proc.vars, hx]))
    show Proc.on (k.subst σ₁) y ys (P.subst (σ₁.erase y)) (Q.subst σ₁) =
      Proc.on (k.subst σ₂) y ys (P.subst (σ₂.erase y)) (Q.subst σ₂)
    rw [ek, ihP, ihQ]
  | .newce c cp cm τ κ P, σ₁, σ₂, h => by
    have ih := Proc.subst_congr P σ₁ σ₂ (fun x hx => h x hx)
    show Proc.newce c cp cm τ κ (P.subst σ₁) = Proc.newce c cp cm τ κ (P.subst σ₂)
    rw [ih]

/-- `Pρ[x ↦ u] = P(ρ, x ↦ u)` for a variable `x` outside the domain and the
range of `ρ`. -/
theorem Proc.subst_upd (P : Proc) {ρ : Subst} {x : Var} (u : Term) (hx : ρ x = none)
    (hr : ∀ z t, ρ z = some t → x ∉ t.vars) :
    (P.subst ρ).subst (Subst.single x u) = P.subst (ρ.upd x u) := by
  have hb : ∀ y, y ∈ P.bv → Subst.single x u y ≠ none →
      ∀ z t, ρ z = some t → y ∉ t.vars := by
    intro y _ hy z t hz
    have hyx : y = x := Classical.byContradiction (fun hne => hy (Subst.single_other u hne))
    rw [hyx]
    exact hr z t hz
  have e : ρ.comp (Subst.single x u) = ρ.upd x u := by
    funext z
    by_cases hzx : z = x
    · rw [hzx, Subst.upd_same]
      simp [Subst.comp, hx]
    · rw [Subst.upd_other _ hzx]
      cases hz : ρ z with
      | none => simp [Subst.comp, hz, Subst.single_other u hzx]
      | some t =>
        have e' : t.subst (Subst.single x u) = t :=
          Term.subst_eq_self (fun y hy => Subst.single_other u
            (fun e => hr z t hz (by rw [← e]; exact hy)))
        simp [Subst.comp, hz, e']
  rw [Proc.subst_comp P ρ (Subst.single x u) hb, e]

/-- `(Pρ)θ = P(ρ ; θ)` with the domain-restricted composite, when `θ` does
not act on a binder of `P` or on a variable of `P` outside `dom ρ`. -/
theorem Proc.subst_seq (P : Proc) {ρ θ : Subst}
    (hfv : ∀ x, x ∈ P.vars → ρ x = none → θ x = none) (hb : ∀ y, y ∈ P.bv → θ y = none) :
    (P.subst ρ).subst θ = P.subst (ρ ;ₛ θ) := by
  rw [Proc.subst_comp P ρ θ (fun y hy hθ => absurd (hb y hy) hθ)]
  refine Proc.subst_congr P _ _ (fun x hx => ?_)
  cases hρ : ρ x with
  | none => simp [Subst.comp, Subst.seq, hρ, hfv x hx hρ]
  | some t => simp [Subst.comp, Subst.seq, hρ]

/-- The successors of R-EXISTS for two choices of the new variable differ by
the renaming of one into the other. -/
theorem Proc.ex_rename (Q : Proc) {x x' : Var} (x'' : Var) (h' : x' ∉ Q.vars) :
    (Q.subst (Subst.single x (.var x'))).subst (Subst.single x' (.var x'')) =
      Q.subst (Subst.single x (.var x'')) := by
  have hb : ∀ y, y ∈ Q.bv → Subst.single x' (.var x'') y ≠ none →
      ∀ z t, Subst.single x (.var x') z = some t → y ∉ t.vars := by
    intro y hy hθ
    have hyx : y = x' := Classical.byContradiction (fun hne => hθ (Subst.single_other _ hne))
    rw [hyx] at hy
    exact absurd (Proc.mem_vars_of_mem_bv hy) h'
  rw [Proc.subst_comp Q _ _ hb]
  refine Proc.subst_congr Q _ _ (fun z hz => ?_)
  by_cases hzx : z = x
  · rw [hzx]
    simp [Subst.comp, Term.subst, Subst.app]
  · have hzx' : z ≠ x' := fun e => h' (by rw [← e]; exact hz)
    simp [Subst.comp, Subst.single_other _ hzx, Subst.single_other _ hzx']

/-! ### The variables of a typed process -/

section VarsDom

variable {D : Decls} {Δ : NCtx} {Γ : Ctx}

theorem Ctx.ext_ne_none {x y : Var} {τ : Ty} {m : Mode} (h : (Γ.ext x τ m) y ≠ none) :
    y = x ∨ Γ y ≠ none := by
  by_cases hyx : y = x
  · exact Or.inl hyx
  · rw [Ctx.ext_other _ _ hyx] at h
    exact Or.inr h

theorem QArgs.vars_dom {sig : List (IO × Ty)} {ū : List Term} (h : QArgs D Δ Γ sig ū) :
    ∀ x, x ∈ Term.varsL ū → Γ x ≠ none := by
  induction h with
  | nil =>
    intro x hx
    have hx' : x ∈ ([] : List Var) := hx
    cases hx'
  | cons hu _ _ ih =>
    intro x hx
    rcases Term.mem_varsL_cons.mp hx with hx | hx
    · exact hu.vars_dom x hx
    · exact ih x hx

theorem Query.vars_dom {p : PredSym} {ū : List Term} {Γ₁ : Ctx} (h : Query D Δ Γ p ū Γ₁) :
    ∀ x, x ∈ Term.varsL ū → Γ x ≠ none := by
  obtain ⟨sig, _, ha, _⟩ := h
  exact ha.vars_dom

theorem PArgs.vars_dom {sig : List ParamTy} {es : List Actual} (h : PArgs D Δ Γ sig es) :
    ∀ x, x ∈ Actual.varsL es → Γ x ≠ none := by
  induction h with
  | nil =>
    intro x hx
    have hx' : x ∈ ([] : List Var) := hx
    cases hx'
  | @val m τ sig t es ht _ _ ih =>
    intro x hx
    have hx' : x ∈ t.vars ++ Actual.varsL es := hx
    rcases List.mem_append.mp hx' with hx' | hx'
    · exact ht.vars_dom x hx'
    · exact ih x hx'
  | @prom τ sig w es _ ih =>
    intro x hx
    have hx' : x ∈ ([] : List Var) ++ Actual.varsL es := hx
    exact ih x (by simpa using hx')

/-- Every variable of a typed process is in the context or bound in the
process. (Promise variables are not counted by `vars`.) -/
theorem Typed.vars_dom {O : VSet} {Pi : PCtx} {P : Proc} (h : Typed D O Γ Δ Pi P) :
    ∀ x, x ∈ P.vars → Γ x ≠ none ∨ x ∈ P.bv := by
  induction h with
  | nil _ _ =>
    intro y hy
    have hy' : y ∈ ([] : List Var) := hy
    cases hy'
  | @send Γ Δ Pi k t τ P hk _ ht _ _ ih =>
    intro y hy
    have hy' : y ∈ (k.vars ++ t.vars) ++ P.vars := hy
    rcases List.mem_append.mp hy' with hy' | hy'
    · rcases List.mem_append.mp hy' with hy' | hy'
      · exact Or.inl (hk.vars_dom y hy')
      · exact Or.inl (ht.vars_dom y hy')
    · rcases ih y hy' with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Proc.mem_bv_act h')
  | @recv Γ Δ Pi k x τ P hk _ _ _ _ _ ih =>
    intro y hy
    have hy' : y ∈ (x :: k.vars) ++ P.vars := hy
    have hhead : x ∈ (Proc.act (.recv k x) P).bv := by
      show x ∈ [x] ++ P.bv
      simp
    rcases List.mem_append.mp hy' with hy' | hy'
    · rcases List.mem_cons.mp hy' with hy' | hy'
      · rw [hy']
        exact Or.inr hhead
      · exact Or.inl (hk.vars_dom y hy')
    · rcases ih y hy' with h' | h'
      · rcases Ctx.ext_ne_none h' with h' | h'
        · rw [h']
          exact Or.inr hhead
        · exact Or.inl h'
      · exact Or.inr (Proc.mem_bv_act h')
  | @unify Γ Δ Pi t₁ t₂ τ P h₁ h₂ _ ih =>
    intro y hy
    have hy' : y ∈ (t₁.vars ++ t₂.vars) ++ P.vars := hy
    rcases List.mem_append.mp hy' with hy' | hy'
    · rcases List.mem_append.mp hy' with hy' | hy'
      · exact Or.inl (h₁.vars_dom y hy')
      · exact Or.inl (h₂.vars_dom y hy')
    · rcases ih y hy' with h' | h'
      · exact Or.inl (fun e => h' (Ctx.markEq_eq_none.mpr e))
      · exact Or.inr (Proc.mem_bv_act h')
  | @bind Γ Δ Pi w t τ P _ ht _ _ ih =>
    intro y hy
    have hy' : y ∈ t.vars ++ P.vars := hy
    rcases List.mem_append.mp hy' with hy' | hy'
    · exact Or.inl (ht.vars_dom y hy')
    · rcases ih y hy' with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Proc.mem_bv_act h')
  | @wait Γ Δ Pi k x τ P hk _ _ _ _ ih =>
    intro y hy
    have hy' : y ∈ (x :: k.vars) ++ P.vars := hy
    have hhead : x ∈ (Proc.act (.wait k x) P).bv := by
      show x ∈ [x] ++ P.bv
      simp
    rcases List.mem_append.mp hy' with hy' | hy'
    · rcases List.mem_cons.mp hy' with hy' | hy'
      · rw [hy']
        exact Or.inr hhead
      · exact Or.inl (hk.vars_dom y hy')
    · rcases ih y hy' with h' | h'
      · rcases Ctx.ext_ne_none h' with h' | h'
        · rw [h']
          exact Or.inr hhead
        · exact Or.inl h'
      · exact Or.inr (Proc.mem_bv_act h')
  | @call Γ Δ Pi q sig es P _ ha _ _ _ ih =>
    intro y hy
    have hy' : y ∈ Actual.varsL es ++ P.vars := hy
    rcases List.mem_append.mp hy' with hy' | hy'
    · exact Or.inl (ha.vars_dom y hy')
    · rcases ih y hy' with h' | h'
      · exact Or.inl (fun e => h' (Ctx.mark_eq_none.mpr e))
      · exact Or.inr (Proc.mem_bv_act h')
  | @spawn Γ Δ Pi q sig es P _ _ ha _ _ _ ih =>
    intro y hy
    have hy' : y ∈ Actual.varsL es ++ P.vars := hy
    rcases List.mem_append.mp hy' with hy' | hy'
    · exact Or.inl (ha.vars_dom y hy')
    · rcases ih y hy' with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Proc.mem_bv_act h')
  | @once Γ Γ₁ Δ Pi p ū P hq _ ih =>
    intro y hy
    have hy' : y ∈ Term.varsL ū ++ P.vars := hy
    rcases List.mem_append.mp hy' with hy' | hy'
    · exact Or.inl (hq.vars_dom y hy')
    · rcases ih y hy' with h' | h'
      · exact Or.inl (fun e => h' (hq.eq_none.mpr e))
      · exact Or.inr (Proc.mem_bv_act h')
  | @ite Γ Γ₁ Δ Pi p ū P₁ P₂ hq _ _ ih₁ ih₂ =>
    intro y hy
    have hy' : y ∈ (Term.varsL ū ++ P₁.vars) ++ P₂.vars := hy
    rcases List.mem_append.mp hy' with hy' | hy'
    · rcases List.mem_append.mp hy' with hy' | hy'
      · exact Or.inl (hq.vars_dom y hy')
      · rcases ih₁ y hy' with h' | h'
        · exact Or.inl (fun e => h' (hq.eq_none.mpr e))
        · refine Or.inr ?_
          show y ∈ P₁.bv ++ P₂.bv
          exact List.mem_append_left _ h'
    · rcases ih₂ y hy' with h' | h'
      · exact Or.inl h'
      · refine Or.inr ?_
        show y ∈ P₁.bv ++ P₂.bv
        exact List.mem_append_right _ h'
  | @all Γ Γ₁ Δ Pi kd d t τ p ū P hq ht _ hd _ _ _ ih =>
    intro y hy
    have hy' : y ∈ ((d.vars ++ t.vars) ++ Term.varsL ū) ++ P.vars := hy
    rcases List.mem_append.mp hy' with hy' | hy'
    · rcases List.mem_append.mp hy' with hy' | hy'
      · rcases List.mem_append.mp hy' with hy' | hy'
        · exact Or.inl (hd.vars_dom y hy')
        · exact Or.inl (fun e => ht.vars_dom y hy' (hq.eq_none.mpr e))
      · exact Or.inl (hq.vars_dom y hy')
    · rcases ih y hy' with h' | h'
      · exact Or.inl (fun e => h' (Ctx.mark_eq_none.mpr e))
      · exact Or.inr (Proc.mem_bv_act h')
  | @par Γ Δ Pi Pi₁ Pi₂ P Q _ _ _ ih₁ ih₂ =>
    intro y hy
    have hy' : y ∈ P.vars ++ Q.vars := hy
    rcases List.mem_append.mp hy' with hy' | hy'
    · rcases ih₁ y hy' with h' | h'
      · exact Or.inl h'
      · refine Or.inr ?_
        show y ∈ P.bv ++ Q.bv
        exact List.mem_append_left _ h'
    · rcases ih₂ y hy' with h' | h'
      · exact Or.inl h'
      · refine Or.inr ?_
        show y ∈ P.bv ++ Q.bv
        exact List.mem_append_right _ h'
  | @newc Γ Δ Pi c τ κ P _ _ ih => exact ih
  | @newf Γ Δ Pi φ τ P _ _ _ ih => exact ih
  | @ex Γ Δ Pi x τ P _ _ _ ih =>
    intro y hy
    have hy' : y ∈ x :: P.vars := hy
    have hhead : x ∈ (Proc.ex x τ P).bv := by
      show x ∈ x :: P.bv
      exact List.mem_cons_self
    rcases List.mem_cons.mp hy' with hy' | hy'
    · rw [hy']
      exact Or.inr hhead
    · rcases ih y hy' with h' | h'
      · rcases Ctx.ext_ne_none h' with h' | h'
        · rw [h']
          exact Or.inr hhead
        · exact Or.inl h'
      · refine Or.inr ?_
        show y ∈ x :: P.bv
        exact List.mem_cons_of_mem _ h'
  | @sendc Γ Δ Pi k t τ σs ws P hk _ ht _ _ _ _ _ ih =>
    intro y hy
    have hy' : y ∈ (k.vars ++ t.vars) ++ P.vars := hy
    rcases List.mem_append.mp hy' with hy' | hy'
    · rcases List.mem_append.mp hy' with hy' | hy'
      · exact Or.inl (hk.elim (·.vars_dom y hy') (·.vars_dom y hy'))
      · exact Or.inl (ht.vars_dom y hy')
    · rcases ih y hy' with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Proc.mem_bv_act h')
  | @recvc Γ Δ Pi k x ys τ σs P hk _ _ _ _ _ _ _ _ ih =>
    intro y hy
    have hy' : y ∈ (x :: (ys ++ k.vars)) ++ P.vars := hy
    have hbv : (Proc.recvc k x ys P).bv = x :: (ys ++ P.bv) := rfl
    rw [hbv]
    rcases List.mem_append.mp hy' with hy' | hy'
    · rcases List.mem_cons.mp hy' with hy' | hy'
      · rw [hy']; exact Or.inr List.mem_cons_self
      · rcases List.mem_append.mp hy' with hy' | hy'
        · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_left _ hy'))
        · exact Or.inl (hk.elim (·.vars_dom y hy') (·.vars_dom y hy'))
    · rcases ih y hy' with h' | h'
      · rcases Ctx.ext_ne_none h' with h' | h'
        · rw [h']; exact Or.inr List.mem_cons_self
        · exact Or.inl h'
      · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_right _ h'))
  | @on Γ Δ Pi k x ys τ σs P Q hk _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    intro y hy
    have hy' : y ∈ ((x :: (ys ++ k.vars)) ++ P.vars) ++ Q.vars := hy
    have hbv : (Proc.on k x ys P Q).bv = x :: (ys ++ (P.bv ++ Q.bv)) := rfl
    rw [hbv]
    rcases List.mem_append.mp hy' with hy' | hy'
    · rcases List.mem_append.mp hy' with hy' | hy'
      · rcases List.mem_cons.mp hy' with hy' | hy'
        · rw [hy']; exact Or.inr List.mem_cons_self
        · rcases List.mem_append.mp hy' with hy' | hy'
          · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_left _ hy'))
          · exact Or.inl (hk.elim (·.vars_dom y hy') (·.vars_dom y hy'))
      · rcases ih₁ y hy' with h' | h'
        · rcases Ctx.ext_ne_none h' with h' | h'
          · rw [h']; exact Or.inr List.mem_cons_self
          · exact Or.inl h'
        · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_append_left _ h')))
    · rcases ih₂ y hy' with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_append_right _ h')))
  | @group Γ Δ Pi w q sig es P _ _ ha _ _ _ _ _ ih =>
    intro y hy
    have hy' : y ∈ Actual.varsL es ++ P.vars := hy
    rcases List.mem_append.mp hy' with hy' | hy'
    · exact Or.inl (ha.vars_dom y hy')
    · rcases ih y hy' with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Proc.mem_bv_act h')
  | @newce Γ Δ Pi c cp cm μ κ P _ _ _ _ _ _ _ ih => exact ih

end VarsDom

/-! ### Lemma 4(iii-b): realization -/

section Lemma4iii

variable {D : Decls} {Δ : NCtx} {Pi : PCtx} {ρ : Subst} {Γ Γ' : Ctx}

/-- The range of a realization mentions only variables of the residual
context. -/
theorem Realizes.range_dom (hρ : Realizes D Δ Pi ρ Γ Γ') {z : Var} {t : Term}
    (hz : ρ z = some t) : ∀ y, y ∈ t.vars → Γ' y ≠ none := by
  intro y hy
  have hne : ρ z ≠ none := by
    rw [hz]
    exact Option.some_ne_none t
  obtain ⟨τ, m, hm⟩ := Ctx.hasType_of_ne_none ((hρ.dom_eq z).mp hne)
  have ht := hρ.substTyped.ty z τ m hm
  rw [Subst.app_of_some hz] at ht
  exact ht.vars_dom y hy

/-- A variable outside `dom Γ` is outside the domain of the realization. -/
theorem Realizes.fresh (hρ : Realizes D Δ Pi ρ Γ Γ') {x : Var} (hx : Γ x = none) :
    ρ x = none :=
  Classical.byContradiction (fun hne => (hρ.dom_eq x).mp hne hx)

/-- The image of a ground variable stays variable-free under any further
substitution. -/
theorem Realizes.ground_closed (hρ : Realizes D Δ Pi ρ Γ Γ') {z : Var} {σ : Ty}
    (hz : Γ z = some (σ, Mode.g)) (θ : Subst) : ((ρ.app z).subst θ).vars = [] := by
  have hc := (hρ.ground z σ hz).closed
  have e : (ρ.app z).subst θ = ρ.app z :=
    Term.subst_eq_self (fun y hy => by rw [hc] at hy; cases hy)
  rw [e]
  exact hc

/-- If `(tρ)θ` is variable-free, so is `(xρ)θ` for every variable `x` of `t`. -/
theorem closed_of_subst_closed {ρ θ : Subst} {t : Term}
    (h : ((t.subst ρ).subst θ).vars = []) {x : Var} (hx : x ∈ t.vars) :
    ((ρ.app x).subst θ).vars = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y hy
  obtain ⟨w, hw, hyw⟩ := (Term.mem_vars_subst (ρ.app x)).mp hy
  have h1 : w ∈ (t.subst ρ).vars := (Term.mem_vars_subst t).mpr ⟨x, hx, hw⟩
  have h2 : y ∈ ((t.subst ρ).subst θ).vars := (Term.mem_vars_subst (t.subst ρ)).mpr ⟨w, h1, hyw⟩
  rw [h] at h2
  cases h2

/-! #### A value for a binder (R-RECV, R-IN, R-WAIT-READY) -/

/-- Lemma 4(iii-b), a value for a binder: `ρ` extended by `x ↦ v` realizes
`Γ, x:τᵍ` over the unchanged residual context. -/
theorem Realizes.upd_value (hρ : Realizes D Δ Pi ρ Γ Γ') {x : Var} {τ : Ty} {v : Term}
    (hv : HasTy D Δ Ctx.empty v τ) :
    Realizes D Δ Pi (ρ.upd x v) (Γ.ext x τ .g) Γ' where
  dom_eq := fun z => by
    by_cases hzx : z = x
    · rw [hzx, Subst.upd_same, Ctx.ext_same]
      exact ⟨fun _ => Option.some_ne_none _, fun _ => Option.some_ne_none _⟩
    · rw [Subst.upd_other _ hzx, Ctx.ext_other _ _ hzx]
      exact hρ.dom_eq z
  allU := hρ.allU
  mixed := hρ.mixed
  ground := fun z σ hz => by
    by_cases hzx : z = x
    · rw [hzx, Ctx.ext_same] at hz
      cases hz
      rw [hzx, Subst.app_upd_self]
      exact hv
    · rw [Ctx.ext_other _ _ hzx] at hz
      rw [Subst.app_upd_ne _ hzx]
      exact hρ.ground z σ hz
  unbound := fun z σ hz => by
    by_cases hzx : z = x
    · rw [hzx, Ctx.ext_same] at hz
      cases hz
    · rw [Ctx.ext_other _ _ hzx] at hz
      rw [Subst.app_upd_ne _ hzx]
      exact hρ.unbound z σ hz

/-- **Lemma 4(iii-b), a value for a binder.** The head is `k(x)` or
`wait k(x)` with continuation `P₁`, typed under `Γ, x:τᵍ`; the binder is
outside `dom Γ` (typing) and outside `dom Γ'` (the capture-avoiding
convention, R11). The step replaces `x` by `v` in the continuation
`P₁(ρ∖x)` of the realized process. Then the residual context is unchanged,
the new realization is `ρ, x ↦ v`, and `P₁ρ[x ↦ v] = P₁(ρ, x ↦ v)`. -/
theorem lemma4_iiib_value (hρ : Realizes D Δ Pi ρ Γ Γ') {x : Var} {τ : Ty} {v : Term}
    (hx : Γ x = none) (hx' : Γ' x = none) (hv : HasTy D Δ Ctx.empty v τ) (P₁ : Proc) :
    Realizes D Δ Pi (ρ.upd x v) (Γ.ext x τ .g) Γ' ∧
      (P₁.subst (ρ.erase x)).subst (Subst.single x v) = P₁.subst (ρ.upd x v) := by
  refine ⟨hρ.upd_value hv, ?_⟩
  rw [Subst.erase_of_none (hρ.fresh hx)]
  exact Proc.subst_upd P₁ v (hρ.fresh hx)
    (fun z t hz hxt => hρ.range_dom hz x hxt hx')

/-! #### A unifier (R-UNIFY, R-ALL-DONE, R-TAB-ALL, R-GPU-ALL, R-ONCE-YES, R-IF-YES) -/

/-- Lemma 4(iii-b), a unifier, in its general form: if `θ` is admissible for
the residual context, then `ρ ; θ` realizes over `Γ'θ` every context `Γ̂`
that has the entries of `Γ` and marks ground only variables whose image
under `ρ ; θ` is variable-free. -/
theorem Realizes.seq (hρ : Realizes D Δ Pi ρ Γ Γ') {θ : Subst} (hθ : Admissible D Δ Γ' θ)
    {Γh : Ctx} (hsome : ∀ z σ m, Γh z = some (σ, m) → ∃ m₀, Γ z = some (σ, m₀))
    (hnone : ∀ z, Γh z = none → Γ z = none)
    (hgr : ∀ z σ, Γh z = some (σ, Mode.g) → ((ρ.app z).subst θ).vars = []) :
    Realizes D Δ Pi (ρ ;ₛ θ) Γh (Γ'.act θ) where
  dom_eq := fun z => by
    constructor
    · intro h e
      exact h (Subst.seq_eq_none.mpr (hρ.fresh (hnone z e)))
    · intro h e
      obtain ⟨σ, m, hm⟩ := Ctx.hasType_of_ne_none h
      obtain ⟨m₀, hm₀⟩ := hsome z σ m hm
      have hne : Γ z ≠ none := by
        rw [hm₀]
        exact Option.some_ne_none _
      exact (hρ.dom_eq z).mpr hne (Subst.seq_eq_none.mp e)
  allU := U1_allU hρ.allU
  mixed := fun z hz => hρ.mixed z (fun e => hz (Ctx.act_eq_none.mpr (Or.inr e)))
  ground := fun z σ hz => by
    obtain ⟨m₀, hm₀⟩ := hsome z σ Mode.g hz
    have hne : Γ z ≠ none := by
      rw [hm₀]
      exact Option.some_ne_none _
    have hcl := hgr z σ hz
    rw [Subst.seq_app ((hρ.dom_eq z).mpr hne)]
    exact (F1 hθ (hρ.substTyped.ty z σ m₀ hm₀)).of_no_vars
      (fun y hy => by rw [hcl] at hy; cases hy) Ctx.empty
  unbound := fun z σ hz => by
    obtain ⟨m₀, hm₀⟩ := hsome z σ Mode.u hz
    have hne : Γ z ≠ none := by
      rw [hm₀]
      exact Option.some_ne_none _
    rw [Subst.seq_app ((hρ.dom_eq z).mpr hne)]
    exact F1 hθ (hρ.substTyped.ty z σ m₀ hm₀)

/-- `Realizes.seq` for a continuation context `Γ ⊕ g(xs)`. -/
theorem Realizes.seq_mark (hρ : Realizes D Δ Pi ρ Γ Γ') {θ : Subst}
    (hθ : Admissible D Δ Γ' θ) {xs : List Var}
    (hgr : ∀ x, x ∈ xs → ((ρ.app x).subst θ).vars = []) :
    Realizes D Δ Pi (ρ ;ₛ θ) (Γ.mark xs) (Γ'.act θ) := by
  refine hρ.seq hθ (fun z σ m hz => ?_) (fun z hz => Ctx.mark_eq_none.mp hz)
    (fun z σ hz => ?_)
  · obtain ⟨m₀, hm₀, _⟩ := Ctx.mark_eq_some.mp hz
    exact ⟨m₀, hm₀⟩
  · obtain ⟨m₀, hm₀, hm⟩ := Ctx.mark_eq_some.mp hz
    cases m₀ with
    | g => exact hρ.ground_closed hm₀ θ
    | u =>
      by_cases hzx : z ∈ xs
      · exact hgr z hzx
      · rw [ite_eq_right hzx] at hm
        cases hm

/-- The equation of the unifier step: `(P₁ρ)θ = P₁(ρ ; θ)` for a continuation
typed under a context with the domain of `Γ`, in a representative whose
binders are apart from the residual context. It is the domain-restricted
composite: `θ` may act on residual variables outside `dom Γ` (R5), and those
do not occur in `P₁`. -/
theorem Realizes.subst_seq (hρ : Realizes D Δ Pi ρ Γ Γ') {θ : Subst}
    (hθ : Admissible D Δ Γ' θ) {O : VSet} {Γh : Ctx} {P₁ : Proc}
    (hty : Typed D O Γh Δ Pi P₁) (hnone : ∀ z, Γ z = none → Γh z = none)
    (hb : P₁.BindersApart Γ') :
    (P₁.subst ρ).subst θ = P₁.subst (ρ ;ₛ θ) := by
  have hb' : ∀ y, y ∈ P₁.bv → θ y = none := fun y hy =>
    Classical.byContradiction (fun hne => hθ.a1 y hne (hb y hy))
  refine Proc.subst_seq P₁ (fun x hx hρx => ?_) hb'
  rcases hty.vars_dom x hx with h | h
  · have hΓ : Γ x ≠ none := fun e => h (hnone x e)
    exact absurd hρx ((hρ.dom_eq x).mpr hΓ)
  · exact hb' x h

/-- **Lemma 4(iii-b), a unifier.** The step applies `θ`, admissible for the
residual context `Γ'`, to the realized process. The residual context becomes
`Γ'θ`, all-`ᵘ` by (U1), the new realization of the continuation context
`Γ ⊕ g(xs)` is `ρ ; θ`, and `(P₁ρ)θ = P₁(ρ ; θ)`. -/
theorem lemma4_iiib_unifier (hρ : Realizes D Δ Pi ρ Γ Γ') {θ : Subst}
    (hθ : Admissible D Δ Γ' θ) {xs : List Var}
    (hgr : ∀ x, x ∈ xs → ((ρ.app x).subst θ).vars = [])
    {O : VSet} {P₁ : Proc} (hty : Typed D O (Γ.mark xs) Δ Pi P₁) (hb : P₁.BindersApart Γ') :
    Realizes D Δ Pi (ρ ;ₛ θ) (Γ.mark xs) (Γ'.act θ) ∧ (Γ'.act θ).AllU ∧
      (P₁.subst ρ).subst θ = P₁.subst (ρ ;ₛ θ) :=
  ⟨hρ.seq_mark hθ hgr, U1_allU hρ.allU,
    hρ.subst_seq hθ hty (fun _ e => Ctx.mark_eq_none.mpr e) hb⟩

/-- Lemma 4(iii-b) for (unify) and R-UNIFY: the mgu of the two realized sides
is admissible for the residual context, and `ρ ; θ` realizes
`Γ ⊕ [t₁ = t₂]`. If one side is ground under `Γ`, it is a value after `ρ`
and the mgu maps every variable of the other side to a variable-free term;
if neither is, the continuation context is `Γ` itself. -/
theorem lemma4_iiib_unify (hmgu : MguTyped D) (hρ : Realizes D Δ Pi ρ Γ Γ') {t₁ t₂ : Term}
    {τ : Ty} (h₁ : HasTy D Δ Γ t₁ τ) (h₂ : HasTy D Δ Γ t₂ τ) {θ : Subst}
    (hθ : IsMgu θ [t₁.subst ρ] [t₂.subst ρ]) :
    Admissible D Δ Γ' θ ∧ Realizes D Δ Pi (ρ ;ₛ θ) (Γ.markEq t₁ t₂) (Γ'.act θ) := by
  have hadm : Admissible D Δ Γ' θ :=
    hθ.admissible hmgu (TyL.cons (hρ.substTyped.hasTy h₁) .nil)
      (TyL.cons (hρ.substTyped.hasTy h₂) .nil)
  refine ⟨hadm, ?_⟩
  by_cases hg : Γ.gr t₁ ∨ Γ.gr t₂
  · rw [Ctx.markEq_of_ground hg]
    have e := hθ.unif_single
    have hc₁ : ((t₁.subst ρ).subst θ).vars = [] := by
      rcases hg with hg | hg
      · have hc := lemma4_i_head hρ hg
        have e' : (t₁.subst ρ).subst θ = t₁.subst ρ :=
          Term.subst_eq_self (fun y hy => by rw [hc] at hy; cases hy)
        rw [e']
        exact hc
      · have hc := lemma4_i_head hρ hg
        have e' : (t₂.subst ρ).subst θ = t₂.subst ρ :=
          Term.subst_eq_self (fun y hy => by rw [hc] at hy; cases hy)
        rw [e, e']
        exact hc
    have hc₂ : ((t₂.subst ρ).subst θ).vars = [] := by
      rw [← e]
      exact hc₁
    refine hρ.seq_mark hadm (fun x hx => ?_)
    rcases List.mem_append.mp hx with hx | hx
    · exact closed_of_subst_closed hc₁ hx
    · exact closed_of_subst_closed hc₂ hx
  · have hg' := not_or.mp hg
    rw [Ctx.markEq_of_not_ground hg'.1 hg'.2]
    exact hρ.seq hadm (fun z σ m hz => ⟨m, hz⟩) (fun z hz => hz)
      (fun z σ hz => hρ.ground_closed hz θ)

/-- Lemma 4(iii-b) for R-ALL-DONE, R-TAB-ALL and R-GPU-ALL: the destination
is unified with a set value of its type. -/
theorem lemma4_iiib_dest (hmgu : MguTyped D) (hρ : Realizes D Δ Pi ρ Γ Γ') {d s : Term}
    {τ : Ty} (hd : HasTy D Δ Γ d (.set τ)) (hs : HasTy D Δ Ctx.empty s (.set τ)) {θ : Subst}
    (hθ : IsMgu θ [d.subst ρ] [s]) :
    Admissible D Δ Γ' θ ∧ Realizes D Δ Pi (ρ ;ₛ θ) (Γ.mark d.vars) (Γ'.act θ) := by
  have hadm : Admissible D Δ Γ' θ :=
    hθ.admissible hmgu (TyL.cons (hρ.substTyped.hasTy hd) .nil)
      (TyL.cons (hs.of_closed Γ') .nil)
  have hsc : s.vars = [] := hs.closed
  have hc : ((d.subst ρ).subst θ).vars = [] := by
    have e' : s.subst θ = s := Term.subst_eq_self (fun y hy => by rw [hsc] at hy; cases hy)
    rw [hθ.unif_single, e']
    exact hsc
  exact ⟨hadm, hρ.seq_mark hadm (fun x hx => closed_of_subst_closed hc hx)⟩

/-- Lemma 4(iii-b) for an answer of a query: `θ` is the mgu of the realized
argument tuple with a variable-free instance `r` of it, typed at the types of
the signature. -/
theorem lemma4_iiib_answer (hmgu : MguTyped D) (hρ : Realizes D Δ Pi ρ Γ Γ')
    {sig : List (IO × Ty)} {ū r : List Term} (ha : QArgs D Δ Γ sig ū)
    (hrc : ∀ x, x ∉ Term.varsL r) (hrt : TyL D Δ Ctx.empty r (sig.map Prod.snd))
    {θ : Subst} (hθ : IsMgu θ (Term.substL ρ ū) r) :
    Admissible D Δ Γ' θ ∧
      Realizes D Δ Pi (ρ ;ₛ θ) (Γ.mark (Term.varsL (qOuts sig ū))) (Γ'.act θ) := by
  have ha' : QArgs D Δ Γ' sig (Term.substL ρ ū) := ha.subst hρ.substTyped
  have hadm : Admissible D Δ Γ' θ :=
    hθ.admissible hmgu (TyL.of_qargs ha') (hrt.of_no_vars hrc Γ')
  refine ⟨hadm, hρ.seq_mark hadm (fun x hx => ?_)⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y hy
  obtain ⟨w, hw, hyw⟩ := (Term.mem_vars_subst (ρ.app x)).mp hy
  have hw' : w ∈ Term.varsL (Term.substL ρ ū) :=
    (Term.mem_varsL_substL ū).mpr ⟨x, ha.outs_sub x hx, hw⟩
  exact lemma5_d_subst hrc hθ w hw' y hyw

/-- **Lemma 4(iii-b) for R-ONCE-YES and R-IF-YES, by Lemma 5.** The answer on
top of the stack of a traversal of the realized query is a variable-free,
typed instance of the argument tuple (Lemma 5(d)); the mgu `θ` of the rule is
admissible for the residual context and `ρ ; θ` realizes the exit context
`Γ₁` of the query. -/
theorem lemma4_iiib_once {P : Program} (hP : P.Ok) (hmgu : MguTyped P.D)
    (hρ : Realizes P.D Δ Pi ρ Γ Γ') {p : PredSym} {ū : List Term} {Γ₁ : Ctx}
    (hq : Query P.D Δ Γ p ū Γ₁) {r : List Term} {Ξ : Stack} {Y : List Subst}
    (htrav : Trav P p (Term.substL ρ ū) ((r, .nil) :: Ξ, Y)) {θ : Subst}
    (hθ : IsMgu θ (Term.substL ρ ū) r) :
    Admissible P.D Δ Γ' θ ∧ Realizes P.D Δ Pi (ρ ;ₛ θ) Γ₁ (Γ'.act θ) := by
  obtain ⟨sig, hs, ha, e⟩ := hq
  have ha' : QArgs P.D Δ Γ' sig (Term.substL ρ ū) := ha.subst hρ.substTyped
  have hinv := Trav.inv hP hmgu (lemma5_a_sig hρ.allU hs ha') htrav
  have hans := lemma5_d_answer (hinv.1 (r, .nil) (List.mem_cons.mpr (Or.inl rfl)))
  rw [e]
  exact lemma4_iiib_answer hmgu hρ ha hans.1 hans.2 hθ

/-! #### The unifier instances without the hypothesis `MguTyped`

`MguTyped` is proved (`mguTyped`, in `Unify`); these are the four instances
above with it discharged. -/

theorem lemma4_iiib_unify' (hρ : Realizes D Δ Pi ρ Γ Γ') {t₁ t₂ : Term}
    {τ : Ty} (h₁ : HasTy D Δ Γ t₁ τ) (h₂ : HasTy D Δ Γ t₂ τ) {θ : Subst}
    (hθ : IsMgu θ [t₁.subst ρ] [t₂.subst ρ]) :
    Admissible D Δ Γ' θ ∧ Realizes D Δ Pi (ρ ;ₛ θ) (Γ.markEq t₁ t₂) (Γ'.act θ) :=
  lemma4_iiib_unify (mguTyped D) hρ h₁ h₂ hθ

theorem lemma4_iiib_dest' (hρ : Realizes D Δ Pi ρ Γ Γ') {d s : Term}
    {τ : Ty} (hd : HasTy D Δ Γ d (.set τ)) (hs : HasTy D Δ Ctx.empty s (.set τ)) {θ : Subst}
    (hθ : IsMgu θ [d.subst ρ] [s]) :
    Admissible D Δ Γ' θ ∧ Realizes D Δ Pi (ρ ;ₛ θ) (Γ.mark d.vars) (Γ'.act θ) :=
  lemma4_iiib_dest (mguTyped D) hρ hd hs hθ

theorem lemma4_iiib_answer' (hρ : Realizes D Δ Pi ρ Γ Γ')
    {sig : List (IO × Ty)} {ū r : List Term} (ha : QArgs D Δ Γ sig ū)
    (hrc : ∀ x, x ∉ Term.varsL r) (hrt : TyL D Δ Ctx.empty r (sig.map Prod.snd))
    {θ : Subst} (hθ : IsMgu θ (Term.substL ρ ū) r) :
    Admissible D Δ Γ' θ ∧
      Realizes D Δ Pi (ρ ;ₛ θ) (Γ.mark (Term.varsL (qOuts sig ū))) (Γ'.act θ) :=
  lemma4_iiib_answer (mguTyped D) hρ ha hrc hrt hθ

theorem lemma4_iiib_once' {P : Program} (hP : P.Ok)
    (hρ : Realizes P.D Δ Pi ρ Γ Γ') {p : PredSym} {ū : List Term} {Γ₁ : Ctx}
    (hq : Query P.D Δ Γ p ū Γ₁) {r : List Term} {Ξ : Stack} {Y : List Subst}
    (htrav : Trav P p (Term.substL ρ ū) ((r, .nil) :: Ξ, Y)) {θ : Subst}
    (hθ : IsMgu θ (Term.substL ρ ū) r) :
    Admissible P.D Δ Γ' θ ∧ Realizes P.D Δ Pi (ρ ;ₛ θ) Γ₁ (Γ'.act θ) :=
  lemma4_iiib_once hP (mguTyped P.D) hρ hq htrav hθ

/-! #### A new variable (R-EXISTS) -/

/-- Lemma 4(iii-b), a new variable: `ρ` extended by `x ↦ x''` realizes
`Γ, x:τᵘ` over `Γ', x'':τᵘ`. -/
theorem Realizes.upd_var (hρ : Realizes D Δ Pi ρ Γ Γ') {x x'' : Var} {τ : Ty}
    (hx'' : Γ' x'' = none) (hpv : Pi (.pvar x'') = none) :
    Realizes D Δ Pi (ρ.upd x (.var x'')) (Γ.ext x τ .u) (Γ'.ext x'' τ .u) where
  dom_eq := fun z => by
    by_cases hzx : z = x
    · rw [hzx, Subst.upd_same, Ctx.ext_same]
      exact ⟨fun _ => Option.some_ne_none _, fun _ => Option.some_ne_none _⟩
    · rw [Subst.upd_other _ hzx, Ctx.ext_other _ _ hzx]
      exact hρ.dom_eq z
  allU := fun z σ m hz => by
    by_cases hzx : z = x''
    · rw [hzx, Ctx.ext_same] at hz
      cases hz
      rfl
    · rw [Ctx.ext_other _ _ hzx] at hz
      exact hρ.allU z σ m hz
  mixed := fun z hz => by
    by_cases hzx : z = x''
    · rw [hzx]
      exact hpv
    · rw [Ctx.ext_other _ _ hzx] at hz
      exact hρ.mixed z hz
  ground := fun z σ hz => by
    by_cases hzx : z = x
    · rw [hzx, Ctx.ext_same] at hz
      cases hz
    · rw [Ctx.ext_other _ _ hzx] at hz
      rw [Subst.app_upd_ne _ hzx]
      exact (hρ.ground z σ hz)
  unbound := fun z σ hz => by
    by_cases hzx : z = x
    · rw [hzx, Ctx.ext_same] at hz
      cases hz
      rw [hzx, Subst.app_upd_self]
      exact HasTy.var (Ctx.ext_same Γ' x'' τ .u)
    · rw [Ctx.ext_other _ _ hzx] at hz
      rw [Subst.app_upd_ne _ hzx]
      exact (hρ.unbound z σ hz).weaken (Ctx.le_ext hx'' τ .u)

/-- **Lemma 4(iii-b), a new variable.** For a representative of R-EXISTS
whose variable `x''` is outside `dom Γ'` (and is not a promise variable), the
residual context becomes `Γ', x'':τᵘ`, the new realization is `ρ, x ↦ x''`,
and the successor `Q(ρ∖x)[x ↦ x'']` of the realized process is
`Q(ρ, x ↦ x'')`. The binder `x` is outside `dom Γ` (typing) and outside
`dom Γ'` (the capture-avoiding convention). -/
theorem lemma4_iiib_newvar (hρ : Realizes D Δ Pi ρ Γ Γ') {x x'' : Var} {τ : Ty}
    (hx : Γ x = none) (hx' : Γ' x = none) (hx'' : Γ' x'' = none)
    (hpv : Pi (.pvar x'') = none) (Q : Proc) :
    Realizes D Δ Pi (ρ.upd x (.var x'')) (Γ.ext x τ .u) (Γ'.ext x'' τ .u) ∧
      (Q.subst (ρ.erase x)).subst (Subst.single x (.var x'')) =
        Q.subst (ρ.upd x (.var x'')) := by
  refine ⟨hρ.upd_var hx'' hpv, ?_⟩
  rw [Subst.erase_of_none (hρ.fresh hx)]
  exact Proc.subst_upd Q (.var x'') (hρ.fresh hx)
    (fun z t hz hxt => hρ.range_dom hz x hxt hx')

end Lemma4iii

/-! ### Lemma 4(iii-a): lifting -/

/-- **Lemma 4(iii-a) (Lifting).** Of the rules listed in (iii) only R-EXISTS
introduces a variable. If it chose `x'`, then for every finite set `l` (in
the use: `dom Γ'` and `pv(Π)`) there is a representative of the same step,
by the same rule, whose variable `x''` is outside `l` and outside the
process, and the two successors differ by the renaming of `x'` into `x''`
and back. (The premise `x' ≠ x` of the rule is not needed.) -/
theorem lemma4_iiia (P : Program) (others : Name → Prop) (Φ : FStore) (M : MBoxes)
    {x : Var} (τ : Ty) {Q : Proc} {x' : Var} (h₂ : x' ∉ Q.vars) (l : List Var) :
    ∃ x'', x'' ∉ l ∧
      LStep P others Φ M ⟨.ex x τ Q, .run⟩ .tau Φ M
        ⟨Q.subst (Subst.single x (.var x'')), .run⟩ ∧
      (Q.subst (Subst.single x (.var x'))).subst (Subst.single x' (.var x'')) =
        Q.subst (Subst.single x (.var x'')) ∧
      (Q.subst (Subst.single x (.var x''))).subst (Subst.single x'' (.var x')) =
        Q.subst (Subst.single x (.var x')) := by
  obtain ⟨x'', hfr⟩ := exists_fresh (x :: (l ++ Q.vars))
  have h₁'' : x'' ≠ x := fun e => hfr (by rw [e]; exact List.mem_cons_self)
  have hl : x'' ∉ l := fun e =>
    hfr (List.mem_cons_of_mem _ (List.mem_append_left _ e))
  have h₂'' : x'' ∉ Q.vars := fun e =>
    hfr (List.mem_cons_of_mem _ (List.mem_append_right _ e))
  exact ⟨x'', hl, LStep.ex h₁'' h₂'', Proc.ex_rename Q x'' h₂, Proc.ex_rename Q x' h₂''⟩

/-- **Lemma 4(iii) for R-EXISTS: (iii-a) followed by (iii-b).** Let
`ρ : Γ ⇒ Γ'`, let the task run `((∃x:τ) Q)ρ = (∃x:τ) Q(ρ∖x)` with the
binder apart from `dom Γ` and `dom Γ'`, and let R-EXISTS choose any `x'`
fresh for the task. Then there is a representative of the step, with a
variable `x''` outside `dom Γ'`, whose successor is the successor for `x'`
up to the renaming of `x'` into `x''`, and for which `ρ, x ↦ x''` realizes
the continuation context `Γ, x:τᵘ` over `Γ', x'':τᵘ`, the successor being
`Q(ρ, x ↦ x'')`. Finiteness of `Γ'` and `Π` (§2.1) enters as the list `l`. -/
theorem lemma4_iii_exists {D : Decls} {Δ : NCtx} {Pi : PCtx} {ρ : Subst} {Γ Γ' : Ctx}
    (hρ : Realizes D Δ Pi ρ Γ Γ') (P : Program) (others : Name → Prop) (Φ : FStore)
    (M : MBoxes) {x : Var} (τ : Ty) (Q : Proc) (hx : Γ x = none) (hx' : Γ' x = none)
    {l : List Var} (hl : ∀ z, Γ' z ≠ none ∨ Pi (.pvar z) ≠ none → z ∈ l)
    {x' : Var} (h₂ : x' ∉ (Q.subst (ρ.erase x)).vars) :
    ∃ x'', Γ' x'' = none ∧
      LStep P others Φ M ⟨.ex x τ (Q.subst (ρ.erase x)), .run⟩ .tau Φ M
        ⟨(Q.subst (ρ.erase x)).subst (Subst.single x (.var x'')), .run⟩ ∧
      ((Q.subst (ρ.erase x)).subst (Subst.single x (.var x'))).subst
          (Subst.single x' (.var x'')) =
        (Q.subst (ρ.erase x)).subst (Subst.single x (.var x'')) ∧
      Realizes D Δ Pi (ρ.upd x (.var x'')) (Γ.ext x τ .u) (Γ'.ext x'' τ .u) ∧
      (Q.subst (ρ.erase x)).subst (Subst.single x (.var x'')) =
        Q.subst (ρ.upd x (.var x'')) := by
  obtain ⟨x'', hfr, hstep, hren, _⟩ := lemma4_iiia P others Φ M τ h₂ l
  have hΓ' : Γ' x'' = none :=
    Classical.byContradiction (fun hne => hfr (hl x'' (Or.inl hne)))
  have hpv : Pi (.pvar x'') = none :=
    Classical.byContradiction (fun hne => hfr (hl x'' (Or.inr hne)))
  obtain ⟨hreal, heq⟩ := lemma4_iiib_newvar (τ := τ) hρ hx hx' hΓ' hpv Q
  exact ⟨x'', hΓ', hstep, hren, hreal, heq⟩

end StreamLog
