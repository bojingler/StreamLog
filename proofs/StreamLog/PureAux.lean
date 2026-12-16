/-
StreamLog v0.10.1: auxiliary facts for the pure search (Lemma 5).

Lists of typed terms, composition of substitutions, the action of a
substitution on a threaded goal, the exit contexts of a typed goal, and the
instantiation `[ȳ ↦ ū]` of a pure clause head (the pure counterpart of the
parameter lemmas of `Expand.lean`).
-/
import StreamLog.Strengthen
import StreamLog.ConfigTyping
import StreamLog.DynBasic

namespace StreamLog

/-! ### Small facts -/

theorem Subst.erase_eq_none {θ : Subst} {y : Var} (x : Var) (h : θ y = none) :
    (θ.erase x) y = none := by
  by_cases hy : y = x
  · simp [Subst.erase, hy]
  · simp [Subst.erase, hy, h]

theorem Subst.eraseL_not_mem {x : Var} : ∀ {θ : Subst} {xs : List Var}, x ∉ xs →
    (θ.eraseL xs) x = θ x
  | _, [], _ => rfl
  | θ, y :: ys, h => by
    show ((θ.erase y).eraseL ys) x = θ x
    have hxy : x ≠ y := fun e => h (e ▸ List.mem_cons_self)
    rw [Subst.eraseL_not_mem (θ := θ.erase y) (fun hm => h (List.mem_cons_of_mem _ hm))]
    simp [Subst.erase, hxy]

theorem Subst.eraseL_eq_none {y : Var} : ∀ {θ : Subst} (xs : List Var), θ y = none →
    (θ.eraseL xs) y = none
  | _, [], h => h
  | θ, x :: xs, h => Subst.eraseL_eq_none (θ := θ.erase x) xs (Subst.erase_eq_none x h)

theorem Subst.eraseL_mem {x : Var} : ∀ {θ : Subst} {xs : List Var}, x ∈ xs → (θ.eraseL xs) x = none
  | _, [], h => by cases h
  | θ, y :: ys, h => by
    show ((θ.erase y).eraseL ys) x = none
    by_cases hx : x ∈ ys
    · exact Subst.eraseL_mem hx
    · have hxy : x = y := (List.mem_cons.mp h).resolve_right hx
      exact Subst.eraseL_eq_none ys (by simp [Subst.erase, hxy])

theorem Ctx.AllU.ext {Γ : Ctx} (h : Γ.AllU) (x : Var) (τ : Ty) : (Γ.ext x τ .u).AllU := by
  intro y σ m hy
  by_cases hyx : y = x
  · rw [hyx, Ctx.ext_same] at hy
    exact (Prod.mk.inj (Option.some.inj hy)).2.symm
  · rw [Ctx.ext_other _ _ hyx] at hy
    exact h y σ m hy

/-- Under an all-`ᵘ` context no variable is ground. -/
theorem Ctx.AllU.not_isG {Γ : Ctx} (h : Γ.AllU) (x : Var) : ¬ Γ.isG x = true := by
  intro hx
  obtain ⟨τ, hτ⟩ := Ctx.isG_iff.mp hx
  have := h x τ Mode.g hτ
  cases this

/-- `Γ ⊕ g(xs) ≤ Γ'` when `Γ ≤ Γ'` and the marked variables are ground in `Γ'`. -/
theorem Ctx.Le.mark_left {Γ Γ' : Ctx} (h : Γ.Le Γ') {xs : List Var}
    (hg : ∀ x, x ∈ xs → Γ x ≠ none → Γ'.isG x = true) : (Γ.mark xs).Le Γ' := by
  intro x τ m hx
  obtain ⟨m₀, h₀, hm⟩ := Ctx.mark_eq_some.mp hx
  obtain ⟨m₁, h₁, hg₁⟩ := h x τ m₀ h₀
  refine ⟨m₁, h₁, fun hmg => ?_⟩
  by_cases hxs : x ∈ xs
  · obtain ⟨τ', hτ'⟩ := Ctx.isG_iff.mp (hg x hxs (by rw [h₀]; exact Option.some_ne_none _))
    rw [h₁] at hτ'
    exact (Prod.mk.inj (Option.some.inj hτ')).2
  · rw [ite_eq_right hxs] at hm
    exact hg₁ (hm.symm.trans hmg)

/-- A term without variables is typed under every context. -/
theorem HasTy.of_no_vars {D : Decls} {Δ : NCtx} {Γ : Ctx} {t : Term} {τ : Ty}
    (h : HasTy D Δ Γ t τ) (hc : ∀ x, x ∉ t.vars) (Γ' : Ctx) : HasTy D Δ Γ' t τ :=
  h.congr_ctx (fun x hx _ _ => absurd hx (hc x))

/-! ### Lists of typed terms -/

namespace TyL

variable {D : Decls} {Δ : NCtx} {Γ : Ctx}

theorem weaken {ts : List Term} {τs : List Ty} (h : TyL D Δ Γ ts τs) {Γ' : Ctx}
    (hle : Γ.Le Γ') : TyL D Δ Γ' ts τs := by
  induction h with
  | nil => exact .nil
  | cons ht _ ih => exact .cons (ht.weaken hle) ih

theorem weaken_names {ts : List Term} {τs : List Ty} (h : TyL D Δ Γ ts τs) {Δ' : NCtx}
    (hΔ : Δ.Le Δ') : TyL D Δ' Γ ts τs := by
  induction h with
  | nil => exact .nil
  | cons ht _ ih => exact .cons (ht.weaken_names hΔ) ih

theorem subst {ts : List Term} {τs : List Ty} (h : TyL D Δ Γ ts τs) {θ : Subst} {Γ' : Ctx}
    (hθ : SubstTyped D Δ Γ θ Γ') : TyL D Δ Γ' (Term.substL θ ts) τs := by
  induction h with
  | nil => exact .nil
  | @cons t τ ts τs ht _ ih =>
    show TyL D Δ Γ' (t.subst θ :: Term.substL θ ts) (τ :: τs)
    exact .cons (hθ.hasTy ht) ih

theorem vars_dom {ts : List Term} {τs : List Ty} (h : TyL D Δ Γ ts τs) :
    ∀ x, x ∈ Term.varsL ts → Γ x ≠ none := by
  induction h with
  | nil =>
    intro x hx
    have hx' : x ∈ ([] : List Var) := hx
    cases hx'
  | @cons t τ ts τs ht _ ih =>
    intro x hx
    rcases Term.mem_varsL_cons.mp hx with h₁ | h₂
    · exact ht.vars_dom x h₁
    · exact ih x h₂

theorem restrictL {ts : List Term} {τs : List Ty} (h : TyL D Δ Γ ts τs) {ks : List Var}
    (hk : ∀ x, x ∈ Term.varsL ts → x ∈ ks) : TyL D Δ (Γ.restrictL ks) ts τs := by
  induction h with
  | nil => exact .nil
  | @cons t τ ts τs ht _ ih =>
    exact .cons (ht.restrictL (fun x hx => hk x (Term.mem_varsL_cons.mpr (Or.inl hx))))
      (ih (fun x hx => hk x (Term.mem_varsL_cons.mpr (Or.inr hx))))

theorem append {ts us : List Term} {τs σs : List Ty} (h₁ : TyL D Δ Γ ts τs)
    (h₂ : TyL D Δ Γ us σs) : TyL D Δ Γ (ts ++ us) (τs ++ σs) := by
  induction h₁ with
  | nil => exact h₂
  | cons ht _ ih => exact .cons ht ih

/-- The first part of a typed list, when the list of types is split. -/
theorem take_left {ts us : List Term} {τs σs : List Ty} (h : TyL D Δ Γ (ts ++ us) (τs ++ σs)) :
    ts.length = τs.length → TyL D Δ Γ ts τs := by
  induction ts generalizing τs with
  | nil =>
    intro hlen
    cases τs with
    | nil => exact .nil
    | cons τ τs => cases hlen
  | cons t ts ih =>
    intro hlen
    cases τs with
    | nil => cases hlen
    | cons τ τs =>
      have h' : TyL D Δ Γ (t :: (ts ++ us)) (τ :: (τs ++ σs)) := h
      cases h' with
      | cons ht hrest => exact .cons ht (ih hrest (Nat.succ.inj hlen))

theorem length_eq {ts : List Term} {τs : List Ty} (h : TyL D Δ Γ ts τs) :
    ts.length = τs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem of_qargs {sig : List (IO × Ty)} {ū : List Term} (h : QArgs D Δ Γ sig ū) :
    TyL D Δ Γ ū (sig.map Prod.snd) := by
  induction h with
  | nil => exact .nil
  | cons hu _ _ ih => exact .cons hu ih

theorem of_no_vars {ts : List Term} {τs : List Ty} (h : TyL D Δ Γ ts τs)
    (hc : ∀ x, x ∉ Term.varsL ts) (Γ' : Ctx) : TyL D Δ Γ' ts τs := by
  induction h with
  | nil => exact .nil
  | @cons t τ ts τs ht _ ih =>
    exact .cons
      (ht.of_no_vars (fun x hx => hc x (Term.mem_varsL_cons.mpr (Or.inl hx))) Γ')
      (ih (fun x hx => hc x (Term.mem_varsL_cons.mpr (Or.inr hx))))

end TyL

theorem Term.mem_varsL_append {ts us : List Term} {x : Var} :
    x ∈ Term.varsL (ts ++ us) ↔ x ∈ Term.varsL ts ∨ x ∈ Term.varsL us := by
  induction ts with
  | nil =>
    constructor
    · intro h
      exact Or.inr h
    · intro h
      rcases h with h | h
      · have h' : x ∈ ([] : List Var) := h
        cases h'
      · exact h
  | cons t ts ih =>
    have e : x ∈ Term.varsL (t :: ts ++ us) ↔ x ∈ t.vars ∨ x ∈ Term.varsL (ts ++ us) :=
      Term.mem_varsL_cons
    rw [e, ih, Term.mem_varsL_cons, or_assoc]

/-! ### Composition of substitutions -/

theorem Subst.app_comp (ρ θ : Subst) (x : Var) : (ρ.comp θ).app x = (ρ.app x).subst θ := by
  cases h : ρ x with
  | none =>
    have h₁ : (ρ.comp θ) x = θ x := by simp [Subst.comp, h]
    rw [Subst.app_of_none h]
    show (ρ.comp θ).app x = θ.app x
    unfold Subst.app
    rw [h₁]
  | some t =>
    have h₁ : (ρ.comp θ) x = some (t.subst θ) := by simp [Subst.comp, h]
    rw [Subst.app_of_some h, Subst.app_of_some h₁]

namespace Term

mutual
/-- `(tρ)θ = t(ρθ)`. -/
theorem subst_comp (ρ θ : Subst) : ∀ t : Term, (t.subst ρ).subst θ = t.subst (ρ.comp θ)
  | .var x => (Subst.app_comp ρ θ x).symm
  | .const _ => rfl
  | .con g args => by
    show Term.con g (substL θ (substL ρ args)) = Term.con g (substL (ρ.comp θ) args)
    rw [substL_comp ρ θ args]
  | .name _ => rfl
  | .setv vs => by
    show Term.setv (substL θ (substL ρ vs)) = Term.setv (substL (ρ.comp θ) vs)
    rw [substL_comp ρ θ vs]
theorem substL_comp (ρ θ : Subst) :
    ∀ ts : List Term, substL θ (substL ρ ts) = substL (ρ.comp θ) ts
  | [] => rfl
  | t :: ts => by
    show (t.subst ρ).subst θ :: substL θ (substL ρ ts) =
      t.subst (ρ.comp θ) :: substL (ρ.comp θ) ts
    rw [subst_comp ρ θ t, substL_comp ρ θ ts]
end

end Term

/-! ### Goals under a substitution -/

theorem Goal.bv_subst : ∀ (G : Goal) (θ : Subst), (G.subst θ).bv = G.bv
  | .nil, _ => rfl
  | .unify _ _ G, θ => by
    show (G.subst θ).bv = G.bv
    exact Goal.bv_subst G θ
  | .call _ _ G, θ => by
    show (G.subst θ).bv = G.bv
    exact Goal.bv_subst G θ
  | .ex x _ G, θ => by
    show x :: (G.subst (θ.erase x)).bv = x :: G.bv
    rw [Goal.bv_subst G (θ.erase x)]
  | .neg _ _ G, θ => by
    show (G.subst θ).bv = G.bv
    exact Goal.bv_subst G θ
  | .agg _ _ zs _ _ G, θ => by
    show zs.map Prod.fst ++ (G.subst θ).bv = zs.map Prod.fst ++ G.bv
    rw [Goal.bv_subst G θ]

/-- A substitution that is undefined on the variables of `G` leaves `G` alone. -/
theorem Goal.subst_eq_self : ∀ (G : Goal) (θ : Subst),
    (∀ x, x ∈ G.vars → θ x = none) → G.subst θ = G
  | .nil, _, _ => rfl
  | .unify t₁ t₂ G, θ, h => by
    show Goal.unify (t₁.subst θ) (t₂.subst θ) (G.subst θ) = Goal.unify t₁ t₂ G
    rw [Term.subst_eq_self (t := t₁) (fun x hx => h x (Goal.mem_vars_unify.mpr (Or.inl hx))),
      Term.subst_eq_self (t := t₂)
        (fun x hx => h x (Goal.mem_vars_unify.mpr (Or.inr (Or.inl hx)))),
      Goal.subst_eq_self G θ (fun x hx => h x (Goal.mem_vars_unify.mpr (Or.inr (Or.inr hx))))]
  | .call p ū G, θ, h => by
    show Goal.call p (Term.substL θ ū) (G.subst θ) = Goal.call p ū G
    rw [Term.substL_eq_self (ts := ū) (fun x hx => h x (Goal.mem_vars_call.mpr (Or.inl hx))),
      Goal.subst_eq_self G θ (fun x hx => h x (Goal.mem_vars_call.mpr (Or.inr hx)))]
  | .ex x τ G, θ, h => by
    show Goal.ex x τ (G.subst (θ.erase x)) = Goal.ex x τ G
    rw [Goal.subst_eq_self G (θ.erase x)
      (fun y hy => Subst.erase_eq_none x (h y (Goal.mem_vars_ex.mpr (Or.inr hy))))]
  | .neg p ū G, θ, h => by
    show Goal.neg p (Term.substL θ ū) (G.subst θ) = Goal.neg p ū G
    rw [Term.substL_eq_self (ts := ū) (fun x hx => h x (Goal.mem_vars_neg.mpr (Or.inl hx))),
      Goal.subst_eq_self G θ (fun x hx => h x (Goal.mem_vars_neg.mpr (Or.inr hx)))]
  | .agg k d zs p ū G, θ, h => by
    show Goal.agg k (d.subst θ) zs p (Term.substL (θ.eraseL (zs.map Prod.fst)) ū) (G.subst θ) =
      Goal.agg k d zs p ū G
    rw [Term.subst_eq_self (t := d) (fun x hx => h x (Goal.mem_vars_agg.mpr (Or.inl hx))),
      Term.substL_eq_self (ts := ū) (fun x hx => Subst.eraseL_eq_none _
        (h x (Goal.mem_vars_agg.mpr (Or.inr (Or.inr (Or.inl hx)))))),
      Goal.subst_eq_self G θ (fun x hx => h x (Goal.mem_vars_agg.mpr (Or.inr (Or.inr (Or.inr hx)))))]

/-- `(B ▹ G)θ = Bθ ▹ G` when no part of `θ` reaches `G`. -/
theorem Goal.thread_subst (G : Goal) : ∀ (B : Goal) (θ : Subst),
    (∀ θ' : Subst, (∀ x, θ' x ≠ none → θ x ≠ none) → G.subst θ' = G) →
    (B ▹ₚ G).subst θ = (B.subst θ) ▹ₚ G
  | .nil, θ, h => h θ (fun _ hx => hx)
  | .unify t₁ t₂ B, θ, h => by
    show Goal.unify (t₁.subst θ) (t₂.subst θ) ((B ▹ₚ G).subst θ) =
      Goal.unify (t₁.subst θ) (t₂.subst θ) ((B.subst θ) ▹ₚ G)
    rw [Goal.thread_subst G B θ h]
  | .call p ū B, θ, h => by
    show Goal.call p (Term.substL θ ū) ((B ▹ₚ G).subst θ) =
      Goal.call p (Term.substL θ ū) ((B.subst θ) ▹ₚ G)
    rw [Goal.thread_subst G B θ h]
  | .ex x τ B, θ, h => by
    show Goal.ex x τ ((B ▹ₚ G).subst (θ.erase x)) =
      Goal.ex x τ ((B.subst (θ.erase x)) ▹ₚ G)
    rw [Goal.thread_subst G B (θ.erase x)
      (fun θ' hθ' => h θ' (fun y hy => Subst.erase_dom_sub (hθ' y hy)))]
  | .neg p ū B, θ, h => by
    show Goal.neg p (Term.substL θ ū) ((B ▹ₚ G).subst θ) =
      Goal.neg p (Term.substL θ ū) ((B.subst θ) ▹ₚ G)
    rw [Goal.thread_subst G B θ h]
  | .agg k d zs p ū B, θ, h => by
    show Goal.agg k (d.subst θ) zs p (Term.substL (θ.eraseL (zs.map Prod.fst)) ū) ((B ▹ₚ G).subst θ) =
      Goal.agg k (d.subst θ) zs p (Term.substL (θ.eraseL (zs.map Prod.fst)) ū) ((B.subst θ) ▹ₚ G)
    rw [Goal.thread_subst G B θ h]

/-! ### Exit contexts of a typed goal -/

section Exit

variable {D : Decls} {Δ : NCtx}

/-- The binder of each `∃` of a goal is not bound again inside its scope. Before v0.12 the
binders of a typed goal were pairwise distinct; the tuple variables of an aggregate are
bound in its atom only (§1.4), so its continuation may bind their names again, and this is
what remains, and what the exit contexts need. -/
def Goal.ExApart : Goal → Prop
  | .nil => True
  | .unify _ _ G => G.ExApart
  | .call _ _ G => G.ExApart
  | .ex x _ G => x ∉ G.bv ∧ G.ExApart
  | .neg _ _ G => G.ExApart
  | .agg _ _ _ _ _ G => G.ExApart

theorem PTyped.exApart {O : VSet} {Γ : Ctx} {G : Goal} (h : PTyped D Δ O Γ G) : G.ExApart := by
  induction h with
  | nil _ => trivial
  | unify _ _ _ ih => exact ih
  | call _ _ ih => exact ih
  | @ex O Γ x τ G hx hG ih =>
    show x ∉ G.bv ∧ G.ExApart
    refine ⟨fun hmem => ?_, ih⟩
    have h' := hG.bv_fresh x hmem
    rw [Ctx.ext_same] at h'
    cases h'
  | neg _ _ _ ih => exact ih
  | agg _ _ _ _ _ _ _ _ ih => exact ih

/-- An exit context of `B` extends the entry context, and its domain is the
domain of the entry context together with the binders of `B`. -/
theorem PExit.le_dom {Γ Γl : Ctx} {B : Goal} (h : PExit D Δ Γ B Γl) :
    B.ExApart → (∀ x, x ∈ B.bv → Γ x = none) →
      Γ.Le Γl ∧ ∀ x, Γl x ≠ none → Γ x ≠ none ∨ x ∈ B.bv := by
  induction h with
  | nil =>
    intro _ _
    exact ⟨Ctx.Le.refl _, fun x hx => Or.inl hx⟩
  | @unify Γ Γl t₁ t₂ B _ ih =>
    intro hnd hfr
    obtain ⟨hle, hdom⟩ := ih hnd (fun x hx => Ctx.markEq_eq_none.mpr (hfr x hx))
    refine ⟨(Ctx.le_markEq Γ t₁ t₂).trans hle, fun x hx => ?_⟩
    rcases hdom x hx with h₁ | h₂
    · exact Or.inl (fun e => h₁ (Ctx.markEq_eq_none.mpr e))
    · exact Or.inr h₂
  | @call Γ Γ₁ Γl p ū B hq _ ih =>
    intro hnd hfr
    obtain ⟨hle, hdom⟩ := ih hnd (fun x hx => hq.eq_none.mpr (hfr x hx))
    refine ⟨hq.le.trans hle, fun x hx => ?_⟩
    rcases hdom x hx with h₁ | h₂
    · exact Or.inl (fun e => h₁ (hq.eq_none.mpr e))
    · exact Or.inr h₂
  | @ex Γ Γl x τ B _ ih =>
    intro hnd hfr
    have hnd' : x ∉ B.bv ∧ B.ExApart := hnd
    have hx : Γ x = none := hfr x Goal.mem_bv_ex_self
    obtain ⟨hle, hdom⟩ := ih hnd'.2 (fun y hy => by
      have hyx : y ≠ x := fun e => hnd'.1 (by rw [← e]; exact hy)
      rw [Ctx.ext_other _ _ hyx]
      exact hfr y (Goal.mem_bv_ex hy))
    refine ⟨(Ctx.le_ext hx τ .u).trans hle, fun y hy => ?_⟩
    rcases hdom y hy with h₁ | h₂
    · by_cases hyx : y = x
      · refine Or.inr ?_
        rw [hyx]
        exact Goal.mem_bv_ex_self
      · rw [Ctx.ext_other _ _ hyx] at h₁
        exact Or.inl h₁
    · exact Or.inr (Goal.mem_bv_ex h₂)
  | neg _ ih =>
    intro hnd hfr
    exact ih hnd hfr
  | @agg Γ Γl k d zs p ū B _ ih =>
    intro hnd hfr
    have hfr' : ∀ x, x ∈ zs.map Prod.fst ++ B.bv → Γ x = none := hfr
    obtain ⟨hle, hdom⟩ := ih hnd
      (fun x hx => Ctx.mark_eq_none.mpr (hfr' x (List.mem_append_right _ hx)))
    refine ⟨(Ctx.le_mark Γ d.vars).trans hle, fun x hx => ?_⟩
    show Γ x ≠ none ∨ x ∈ zs.map Prod.fst ++ B.bv
    rcases hdom x hx with h₁ | h₂
    · exact Or.inl (fun e => h₁ (Ctx.mark_eq_none.mpr e))
    · exact Or.inr (List.mem_append_right _ h₂)

end Exit

/-! ### The instantiation of a pure clause head -/

section QParams

variable {D : Decls} {Δ : NCtx} {Γ : Ctx}

/-- An obligation of a pure clause head is one of its parameters. -/
theorem qparamObl_mem : ∀ (sig : List (IO × Ty)) (ys : List Var) (x : Var),
    qparamObl sig ys x → x ∈ ys
  | [], [], _, h => False.elim h
  | [], _ :: _, _, h => False.elim h
  | (.out, _) :: _, [], _, h => False.elim h
  | (.inp, _) :: _, [], _, h => False.elim h
  | (.out, _) :: sig, y :: ys, x, h => by
    have h' : x = y ∨ qparamObl sig ys x := h
    rcases h' with e | h''
    · exact List.mem_cons.mpr (Or.inl e)
    · exact List.mem_cons.mpr (Or.inr (qparamObl_mem sig ys x h''))
  | (.inp, _) :: sig, _ :: ys, x, h =>
    List.mem_cons.mpr (Or.inr (qparamObl_mem sig ys x h))

theorem Subst.zip_dom : ∀ (ys : List Var) (ū : List Term) (x : Var),
    Subst.zip ys ū x ≠ none → x ∈ ys
  | [], [], _, h => absurd rfl h
  | [], _ :: _, _, h => absurd rfl h
  | _ :: _, [], _, h => absurd rfl h
  | y :: ys, u :: ū, x, h => by
    have h' : ((Subst.zip ys ū).upd y u) x ≠ none := h
    by_cases hxy : x = y
    · rw [hxy]
      exact List.mem_cons.mpr (Or.inl rfl)
    · rw [Subst.upd_other _ hxy] at h'
      exact List.mem_cons.mpr (Or.inr (Subst.zip_dom ys ū x h'))

/-- A parameter is mapped to its actual, which has the type of the parameter
and is ground if the parameter is a `+` parameter. -/
theorem qzip_lookup {sig : List (IO × Ty)} {ū : List Term} (ha : QArgs D Δ Γ sig ū) :
    ∀ (ys : List Var) (x : Var) (τ : Ty) (m : Mode), qparamCtx sig ys x = some (τ, m) →
      ∃ t, Subst.zip ys ū x = some t ∧ HasTy D Δ Γ t τ ∧ (m = Mode.g → Γ.gr t) := by
  induction ha with
  | nil =>
    intro ys x τ m h
    cases ys with
    | nil =>
      have h' : (none : Option (Ty × Mode)) = some (τ, m) := h
      cases h'
    | cons y ys =>
      have h' : (none : Option (Ty × Mode)) = some (τ, m) := h
      cases h'
  | @cons m₀ τ₀ sig u ū hu hg _ ih =>
    intro ys x τ m h
    cases ys with
    | nil =>
      have h' : (none : Option (Ty × Mode)) = some (τ, m) := h
      cases h'
    | cons y ys =>
      have h' : ((qparamCtx sig ys).ext y τ₀ (if m₀ = .inp then Mode.g else Mode.u)) x =
          some (τ, m) := h
      by_cases hxy : x = y
      · rw [hxy] at h'
        rw [Ctx.ext_same] at h'
        obtain ⟨e₁, e₂⟩ := Prod.mk.inj (Option.some.inj h')
        refine ⟨u, ?_, ?_, ?_⟩
        · show ((Subst.zip ys ū).upd y u) x = some u
          rw [hxy]
          exact Subst.upd_same _ _ _
        · rw [← e₁]
          exact hu
        · intro hm
          apply hg
          by_cases hm₀ : m₀ = .inp
          · exact hm₀
          · rw [ite_eq_right hm₀, hm] at e₂
            cases e₂
      · rw [Ctx.ext_other _ _ hxy] at h'
        obtain ⟨t', ht', hty, hgr⟩ := ih ys x τ m h'
        refine ⟨t', ?_, hty, hgr⟩
        show ((Subst.zip ys ū).upd y u) x = some t'
        rw [Subst.upd_other _ hxy]
        exact ht'

theorem qzip_dom {sig : List (IO × Ty)} {ū : List Term} (ha : QArgs D Δ Γ sig ū) :
    ∀ (ys : List Var) (x : Var), Subst.zip ys ū x ≠ none → qparamCtx sig ys x ≠ none := by
  induction ha with
  | nil =>
    intro ys x h
    cases ys with
    | nil => exact absurd rfl h
    | cons y ys => exact absurd rfl h
  | @cons m₀ τ₀ sig u ū _ _ _ ih =>
    intro ys x h
    cases ys with
    | nil => exact absurd rfl h
    | cons y ys =>
      have h' : ((Subst.zip ys ū).upd y u) x ≠ none := h
      show ((qparamCtx sig ys).ext y τ₀ (if m₀ = .inp then Mode.g else Mode.u)) x ≠ none
      by_cases hxy : x = y
      · rw [hxy, Ctx.ext_same]
        exact Option.some_ne_none _
      · rw [Ctx.ext_other _ _ hxy]
        rw [Subst.upd_other _ hxy] at h'
        exact ih ys x h'

/-- `[ȳ ↦ ū]` is typed from the context of the clause head into the context
of the caller. -/
theorem qzip_typed {sig : List (IO × Ty)} {ū : List Term} (ha : QArgs D Δ Γ sig ū)
    (ys : List Var) : SubstTyped D Δ (qparamCtx sig ys) (Subst.zip ys ū) Γ where
  dom := qzip_dom ha ys
  ty := fun x τ m h => by
    obtain ⟨t, ht, hty, _⟩ := qzip_lookup ha ys x τ m h
    rw [Subst.app_of_some ht]
    exact hty
  gr := fun x τ h => by
    obtain ⟨t, ht, _, hgr⟩ := qzip_lookup ha ys x τ Mode.g h
    rw [Subst.app_of_some ht]
    exact hgr rfl

/-- The variables of the `−` actuals are in the image of the obligation of
the clause head: `vars(out(ū)) ⊆ O[ȳ ↦ ū]`. -/
theorem qOuts_covered {sig : List (IO × Ty)} {ū : List Term} (ha : QArgs D Δ Γ sig ū) :
    ∀ (ys : List Var), ys.length = sig.length → ys.Nodup →
      ∀ z, z ∈ Term.varsL (qOuts sig ū) → (qparamObl sig ys).act (Subst.zip ys ū) z := by
  induction ha with
  | nil =>
    intro ys _ _ z hz
    have hz' : z ∈ ([] : List Var) := hz
    cases hz'
  | @cons m₀ τ₀ sig u ū _ _ _ ih =>
    intro ys hlen hnd z hz
    cases ys with
    | nil => exact (length_nil_cons hlen).elim
    | cons y ys =>
      have hlen' : ys.length = sig.length := length_tail_eq hlen
      have hnd' := List.nodup_cons.mp hnd
      cases m₀ with
      | out =>
        have hz' : z ∈ u.vars ++ Term.varsL (qOuts sig ū) := hz
        rcases List.mem_append.mp hz' with h₁ | h₂
        · refine VSet.act_intro y ?_ ?_
          · show y = y ∨ qparamObl sig ys y
            exact Or.inl rfl
          · show z ∈ (((Subst.zip ys ū).upd y u).app y).vars
            rw [Subst.app_upd_self]
            exact h₁
        · obtain ⟨x, hx, hzx⟩ := ih ys hlen' hnd'.2 z h₂
          have hxy : x ≠ y := by
            intro e
            have hmem : x ∈ ys := qparamObl_mem sig ys x hx
            rw [e] at hmem
            exact hnd'.1 hmem
          refine VSet.act_intro x ?_ ?_
          · show x = y ∨ qparamObl sig ys x
            exact Or.inr hx
          · show z ∈ (((Subst.zip ys ū).upd y u).app x).vars
            rw [Subst.app_upd_ne u hxy]
            exact hzx
      | inp =>
        have hz' : z ∈ Term.varsL (qOuts sig ū) := hz
        obtain ⟨x, hx, hzx⟩ := ih ys hlen' hnd'.2 z hz'
        have hxy : x ≠ y := by
          intro e
          have hmem : x ∈ ys := qparamObl_mem sig ys x hx
          rw [e] at hmem
          exact hnd'.1 hmem
        refine VSet.act_intro x ?_ ?_
        · show qparamObl sig ys x
          exact hx
        · show z ∈ (((Subst.zip ys ū).upd y u).app x).vars
          rw [Subst.app_upd_ne u hxy]
          exact hzx

/-- Every variable of the arguments of a checked query is ground in the
entry context or occurs in an output argument. -/
theorem QArgs.vars_cases {sig : List (IO × Ty)} {ū : List Term} (h : QArgs D Δ Γ sig ū) :
    ∀ x, x ∈ Term.varsL ū → Γ.isG x = true ∨ x ∈ Term.varsL (qOuts sig ū) := by
  induction h with
  | nil =>
    intro x hx
    have hx' : x ∈ ([] : List Var) := hx
    cases hx'
  | @cons m τ sig u ū hu hg _ ih =>
    intro x hx
    rcases Term.mem_varsL_cons.mp hx with h₁ | h₂
    · cases m with
      | inp => exact Or.inl (hg rfl x h₁)
      | out =>
        refine Or.inr ?_
        show x ∈ Term.varsL (u :: qOuts sig ū)
        exact Term.mem_varsL_cons.mpr (Or.inl h₁)
    · rcases ih x h₂ with h | h
      · exact Or.inl h
      · cases m with
        | inp =>
          refine Or.inr ?_
          show x ∈ Term.varsL (qOuts sig ū)
          exact h
        | out =>
          refine Or.inr ?_
          show x ∈ Term.varsL (u :: qOuts sig ū)
          exact Term.mem_varsL_cons.mpr (Or.inr h)

/-- After a query every variable of its arguments is ground. -/
theorem Query.vars_ground {p : PredSym} {ū : List Term} {Γ₁ : Ctx} (h : Query D Δ Γ p ū Γ₁) :
    ∀ x, x ∈ Term.varsL ū → Γ₁.isG x = true := by
  obtain ⟨sig, _, ha, e⟩ := h
  intro x hx
  rw [e]
  refine Ctx.isG_mark.mpr ?_
  rcases ha.vars_cases x hx with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, (TyL.of_qargs ha).vars_dom x hx⟩

end QParams

/-! ### Most general unifiers are admissible -/

/-- An mgu of two tuples that are typed under `Γ` at the same types is
admissible for `Γ`: (A1) and (A2) by the convention on mgus, (A3) by
`MguTyped` (proved as `mguTyped`; `IsMgu.admissible'` in `Unify` is this
statement without the premise). -/
theorem IsMgu.admissible {D : Decls} {Δ : NCtx} {Γ : Ctx} (hmgu : MguTyped D) {θ : Subst}
    {ts us : List Term} {τs : List Ty} (hθ : IsMgu θ ts us) (hts : TyL D Δ Γ ts τs)
    (hus : TyL D Δ Γ us τs) : Admissible D Δ Γ θ where
  a1 := fun x hx => (hθ.dom x hx).elim (hts.vars_dom x) (hus.vars_dom x)
  a2 := fun x t hx z hz =>
    ⟨(hθ.rng x t hx z hz).1.elim (hts.vars_dom z) (hus.vars_dom z), (hθ.rng x t hx z hz).2⟩
  a3 := hmgu Δ Γ ts us τs θ hts hus hθ

/-- The unifier of an S-UNIFY step makes the two sides equal. -/
theorem IsMgu.unif_single {θ : Subst} {t₁ t₂ : Term} (h : IsMgu θ [t₁] [t₂]) :
    t₁.subst θ = t₂.subst θ := by
  have h' : [t₁.subst θ] = [t₂.subst θ] := h.unif
  exact List.head_eq_of_cons_eq h'

end StreamLog
