/-
StreamLog v0.10.1, §4.2, Lemma 6: most general unifiers are unique up to
renaming.

Lemma 6 states determinism of the search up to variant equivalence `≐`,
because "any two mgus of the same problem differ by a renaming" (its
sketch). This module proves that fact for the mgus of the development
(`IsMgu`: idempotent, most general, variables among those of the problem):

* `Ren.extend`: an assignment that is injective on a finite set of variables,
  inside a finite set `P` and into it, extends to a renaming that leaves every
  variable outside `P` alone;
* `IsMgu.variant`: for two mgus `θ`, `θ'` of the same problem some renaming
  `π`, which leaves every variable outside the problem alone, has
  `θ'(x) = θ(x)π` for every variable `x`;
* `IsMgu.substL_variant`, `IsMgu.goal_variant`: so what the two mgus make of a
  tuple, and of a goal whose binders are apart from the problem, are variants.
-/
import StreamLog.Variants

namespace StreamLog

/-! ### Extending a finite injective assignment to a renaming -/

/-- A bijection that leaves every variable outside `P` alone maps `P` into `P`. -/
theorem Ren.mem_of_fixed {π : Ren} {P : List Nat} (hπ : ∀ x, x ∉ P → π.f x = x) {a : Nat}
    (ha : a ∈ P) : π.f a ∈ P := by
  refine Classical.byContradiction (fun hn => ?_)
  have e := hπ _ hn
  rw [π.f_inj e] at hn
  exact hn ha

/-- **Extension.** If `f` is injective on `A`, and `A` and its image lie in `P`, some
renaming agrees with `f` on `A` and leaves every variable outside `P` alone. -/
theorem Ren.extend (f : Nat → Nat) (P : List Nat) :
    ∀ A : List Nat, (∀ a, a ∈ A → ∀ b, b ∈ A → f a = f b → a = b) →
      (∀ a, a ∈ A → a ∈ P ∧ f a ∈ P) →
      ∃ π : Ren, (∀ a, a ∈ A → π.f a = f a) ∧ ∀ x, x ∉ P → π.f x = x
  | [], _, _ => ⟨Ren.id, fun _ h => (by cases h), fun _ _ => rfl⟩
  | a :: A, hinj, hP => by
    have hinj' : ∀ x, x ∈ A → ∀ y, y ∈ A → f x = f y → x = y := fun x hx y hy e =>
      hinj x (List.mem_cons.mpr (Or.inr hx)) y (List.mem_cons.mpr (Or.inr hy)) e
    obtain ⟨π, hπ, hout⟩ :=
      Ren.extend f P A hinj' (fun x hx => hP x (List.mem_cons.mpr (Or.inr hx)))
    have ha := hP a (List.mem_cons.mpr (Or.inl rfl))
    by_cases haA : a ∈ A
    · refine ⟨π, fun x hx => ?_, hout⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hπ _ haA
      · exact hπ x hx
    · refine ⟨π.comp (Ren.swap (π.f a) (f a)), fun x hx => ?_, fun x hx => ?_⟩
      · show (Ren.swap (π.f a) (f a)).f (π.f x) = f x
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Ren.swap_left _ _
        · rw [hπ x hx']
          have h₁ : f x ≠ π.f a := by
            intro e
            rw [← hπ x hx'] at e
            rw [π.f_inj e] at hx'
            exact haA hx'
          have h₂ : f x ≠ f a := by
            intro e
            have := hinj x (List.mem_cons.mpr (Or.inr hx')) a (List.mem_cons.mpr (Or.inl rfl)) e
            rw [this] at hx'
            exact haA hx'
          exact Ren.swap_other h₁ h₂
      · show (Ren.swap (π.f a) (f a)).f (π.f x) = x
        rw [hout x hx]
        have h₁ : x ≠ π.f a := fun e => hx (e ▸ Ren.mem_of_fixed hout ha.1)
        have h₂ : x ≠ f a := fun e => hx (e ▸ ha.2)
        exact Ren.swap_other h₁ h₂

/-! ### Substitutions that agree with a renaming -/

section Agree

variable (π : Ren)

mutual
/-- If `σ'` is `σ` followed by `π` on the variables of `t`, then `tσ' = (tσ)π`. -/
theorem Term.subst_agree {σ σ' : Subst} :
    ∀ t : Term, (∀ x, x ∈ t.vars → σ'.app x = (σ.app x).ren π Ren.id) →
      t.subst σ' = (t.subst σ).ren π Ren.id
  | .var x, h => h x (List.mem_cons.mpr (Or.inl rfl))
  | .const _, _ => rfl
  | .con _ args, h => by
    simp only [Term.subst, Term.ren]
    rw [Term.substL_agree args h]
  | .name _, _ => rfl
  | .setv vs, h => by
    simp only [Term.subst, Term.ren]
    rw [Term.substL_agree vs h]
theorem Term.substL_agree {σ σ' : Subst} :
    ∀ ts : List Term, (∀ x, x ∈ Term.varsL ts → σ'.app x = (σ.app x).ren π Ren.id) →
      Term.substL σ' ts = Term.renL π Ren.id (Term.substL σ ts)
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Term.substL, Term.renL]
    rw [Term.subst_agree t (fun x hx => h x (List.mem_append.mpr (Or.inl hx))),
      Term.substL_agree ts (fun x hx => h x (List.mem_append.mpr (Or.inr hx)))]
end

/-- Two substitutions that agree up to `π` still agree without a variable `π` fixes. -/
theorem Subst.agree_erase {σ σ' : Subst} {x : Var} (hx : π.f x = x)
    (h : ∀ y, σ'.app y = (σ.app y).ren π Ren.id) :
    ∀ y, (σ'.erase x).app y = ((σ.erase x).app y).ren π Ren.id := by
  intro y
  by_cases hy : y = x
  · rw [hy]
    show ((σ'.erase x) x).getD (.var x) = (((σ.erase x) x).getD (.var x)).ren π Ren.id
    simp [Subst.erase, Term.ren, hx]
  · have e₁ : σ'.erase x y = σ' y := by simp [Subst.erase, hy]
    have e₂ : σ.erase x y = σ y := by simp [Subst.erase, hy]
    show (σ'.erase x y).getD (.var y) = ((σ.erase x y).getD (.var y)).ren π Ren.id
    rw [e₁, e₂]
    exact h y

theorem Subst.agree_eraseL : ∀ (xs : List Var) {σ σ' : Subst}, (∀ x, x ∈ xs → π.f x = x) →
    (∀ y, σ'.app y = (σ.app y).ren π Ren.id) →
    ∀ y, (σ'.eraseL xs).app y = ((σ.eraseL xs).app y).ren π Ren.id
  | [], _, _, _, h => h
  | x :: xs, _, _, hxs, h =>
    Subst.agree_eraseL xs (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
      (Subst.agree_erase π (hxs x List.mem_cons_self) h)

/-- The same for a goal whose binders `π` leaves alone. -/
theorem Goal.subst_agree :
    ∀ (G : Goal) (σ σ' : Subst), (∀ x, x ∈ G.bv → π.f x = x) →
      (∀ x, σ'.app x = (σ.app x).ren π Ren.id) → G.subst σ' = (G.subst σ).ren π Ren.id
  | .nil, _, _, _, _ => rfl
  | .unify t₁ t₂ G, σ, σ', hb, h => by
    simp only [Goal.subst, Goal.ren]
    rw [Term.subst_agree π t₁ (fun x _ => h x), Term.subst_agree π t₂ (fun x _ => h x),
      Goal.subst_agree G σ σ' hb h]
  | .call p ū G, σ, σ', hb, h => by
    simp only [Goal.subst, Goal.ren]
    rw [Term.substL_eq_map, Term.substL_eq_map, List.map_map, Goal.subst_agree G σ σ' hb h]
    congr 1
    exact List.map_congr_left (fun t _ => Term.subst_agree π t (fun x _ => h x))
  | .ex x τ G, σ, σ', hb, h => by
    have hx : π.f x = x := hb x (List.mem_cons.mpr (Or.inl rfl))
    simp only [Goal.subst, Goal.ren]
    rw [hx, Goal.subst_agree G (σ.erase x) (σ'.erase x)
      (fun y hy => hb y (List.mem_cons.mpr (Or.inr hy))) ?_]
    intro y
    by_cases hy : y = x
    · rw [hy]
      show ((σ'.erase x) x).getD (.var x) = (((σ.erase x) x).getD (.var x)).ren π Ren.id
      simp [Subst.erase, Term.ren, hx]
    · have e₁ : σ'.erase x y = σ' y := by simp [Subst.erase, hy]
      have e₂ : σ.erase x y = σ y := by simp [Subst.erase, hy]
      show (σ'.erase x y).getD (.var y) = ((σ.erase x y).getD (.var y)).ren π Ren.id
      rw [e₁, e₂]
      exact h y
  | .neg p ū G, σ, σ', hb, h => by
    simp only [Goal.subst, Goal.ren]
    rw [Term.substL_eq_map, Term.substL_eq_map, List.map_map, Goal.subst_agree G σ σ' hb h]
    congr 1
    exact List.map_congr_left (fun t _ => Term.subst_agree π t (fun x _ => h x))
  | .agg k d zs p ū G, σ, σ', hb, h => by
    have hz : ∀ x, x ∈ zs.map Prod.fst → π.f x = x := fun x hx => hb x (List.mem_append_left _ hx)
    have hzs : (zs.map fun z => (π.f z.1, z.2)) = zs := by
      have e : ∀ z, z ∈ zs → (π.f z.1, z.2) = z := fun z hz' => by
        rw [hz z.1 (List.mem_map.mpr ⟨z, hz', rfl⟩)]
      exact (List.map_congr_left e).trans (by simp)
    simp only [Goal.subst, Goal.ren]
    rw [hzs, Term.subst_agree π d (fun x _ => h x), Term.substL_eq_map, Term.substL_eq_map,
      List.map_map, Goal.subst_agree G σ σ' (fun y hy => hb y (List.mem_append_right _ hy)) h]
    congr 1
    exact List.map_congr_left
      (fun t _ => Term.subst_agree π t (fun x _ => Subst.agree_eraseL π _ hz h x))

end Agree

/-! ### Two mgus of one problem differ by a renaming -/

/-- A term that a substitution sends to a variable is a variable. -/
theorem Term.var_of_subst_var {σ : Subst} {x : Var} :
    ∀ {t : Term}, t.subst σ = .var x → ∃ y, t = .var y ∧ σ.app y = .var x
  | .var y, h => ⟨y, rfl, h⟩
  | .const _, h => by cases h
  | .con _ _, h => by cases h
  | .name _, h => by cases h
  | .setv _, h => by cases h

/-- A variable outside the problem is not in the domain of an mgu of it. -/
theorem IsMgu.not_dom {θ : Subst} {ts us : List Term} (h : IsMgu θ ts us) {x : Var}
    (hx : x ∉ Term.varsL ts ++ Term.varsL us) : θ x = none := by
  cases hθ : θ x with
  | none => rfl
  | some t => exact absurd (List.mem_append.mpr (h.dom x (by simp [hθ]))) hx

/-- **Mgus are unique up to renaming** (§4.2, Lemma 6, "any two mgus of the same problem
differ by a renaming"). For two mgus `θ`, `θ'` of `t̄ = ū`, some renaming `π` that leaves
every variable outside the problem alone has `θ'(x) = θ(x)π` for every variable `x`. -/
theorem IsMgu.variant {θ θ' : Subst} {ts us : List Term} (h : IsMgu θ ts us)
    (h' : IsMgu θ' ts us) :
    ∃ π : Ren, (∀ x, θ'.app x = (θ.app x).ren π Ren.id) ∧
      ∀ x, x ∉ Term.varsL ts ++ Term.varsL us → π.f x = x := by
  let P := Term.varsL ts ++ Term.varsL us
  -- A variable that `θ` leaves alone is sent by `θ'` to a variable that `θ` sends back.
  have back : ∀ x, θ x = none → ∃ y, θ'.app x = .var y ∧ θ.app y = .var x := by
    intro x hx
    have e := h'.mg θ h.unif x
    have hθx : θ.app x = .var x := by simp [Subst.app, hx]
    rw [hθx] at e
    exact Term.var_of_subst_var e
  let f : Nat → Nat := fun x => match θ'.app x with
    | .var y => y
    | _ => x
  have hf : ∀ x, θ x = none → θ'.app x = .var (f x) := by
    intro x hx
    obtain ⟨y, hy, _⟩ := back x hx
    simp only [f, hy]
  let R := P.filter (fun x => (θ x).isNone)
  have memR : ∀ x, x ∈ R ↔ x ∈ P ∧ θ x = none := by
    intro x
    simp [R, List.mem_filter, Option.isNone_iff_eq_none]
  have hinj : ∀ a, a ∈ R → ∀ b, b ∈ R → f a = f b → a = b := by
    intro a ha b hb e
    obtain ⟨ya, hya, hθa⟩ := back a ((memR a).mp ha).2
    obtain ⟨yb, hyb, hθb⟩ := back b ((memR b).mp hb).2
    have ea : f a = ya := Term.var.inj ((hf a ((memR a).mp ha).2).symm.trans hya)
    have eb : f b = yb := Term.var.inj ((hf b ((memR b).mp hb).2).symm.trans hyb)
    rw [ea, eb] at e
    subst e
    rw [hθa] at hθb
    exact Term.var.inj hθb
  have hP : ∀ a, a ∈ R → a ∈ P ∧ f a ∈ P := by
    intro a ha
    obtain ⟨haP, hθa⟩ := (memR a).mp ha
    refine ⟨haP, ?_⟩
    cases h₀ : θ' a with
    | none =>
      have : θ'.app a = .var a := by simp [Subst.app, h₀]
      rw [hf a hθa] at this
      rw [Term.var.inj this]
      exact haP
    | some t =>
      have ht : θ'.app a = t := by simp [Subst.app, h₀]
      rw [hf a hθa] at ht
      have := (h'.rng a t h₀ (f a) (by rw [← ht]; exact List.mem_cons.mpr (Or.inl rfl))).1
      exact List.mem_append.mpr this
  obtain ⟨π, hπ, hout⟩ := Ren.extend f P R hinj hP
  refine ⟨π, fun x => ?_, hout⟩
  by_cases hxP : x ∈ P
  · cases hθx : θ x with
    | none =>
      rw [hf x hθx, ← hπ x ((memR x).mpr ⟨hxP, hθx⟩)]
      simp [Subst.app, hθx, Term.ren]
    | some s =>
      have hs : θ.app x = s := by simp [Subst.app, hθx]
      -- `θ` is most general, so `θ' = θθ'`.
      have e := h.mg θ' h'.unif x
      rw [hs] at e
      rw [← e, hs]
      have := Term.subst_agree π (σ := Subst.empty) (σ' := θ') s ?_
      · rw [this, Term.subst_empty]
      · intro z hz
        obtain ⟨hzP, hθz⟩ := h.rng x s hθx z hz
        have hzR : z ∈ R := (memR z).mpr ⟨List.mem_append.mpr hzP, hθz⟩
        show θ'.app z = .var (π.f z)
        rw [hf z hθz, hπ z hzR]
  · have hn : θ x = none := h.not_dom hxP
    have hn' : θ' x = none := h'.not_dom hxP
    simp [Subst.app, hn, hn', Term.ren, hout x hxP]

/-- What two mgus of one problem make of a tuple are variants. -/
theorem IsMgu.substL_variant {θ θ' : Subst} {ts us : List Term} (h : IsMgu θ ts us)
    (h' : IsMgu θ' ts us) :
    ∃ π : Ren, (∀ x, x ∉ Term.varsL ts ++ Term.varsL us → π.f x = x) ∧
      ∀ r : List Term, Term.substL θ' r = (Term.substL θ r).map (Term.ren π Ren.id) := by
  obtain ⟨π, hπ, hout⟩ := h.variant h'
  refine ⟨π, hout, fun r => ?_⟩
  rw [← Term.renL_eq_map]
  exact Term.substL_agree π r (fun x _ => hπ x)

/-- What two mgus of one problem make of a branch are variants, if the binders of its
goal are apart from the problem: one renaming relates the tuples and the goals. -/
theorem IsMgu.goal_variant {θ θ' : Subst} {ts us : List Term} (h : IsMgu θ ts us)
    (h' : IsMgu θ' ts us) :
    ∃ π : Ren, ∀ (r : List Term) (G : Goal),
      (∀ x, x ∈ G.bv → x ∉ Term.varsL ts ++ Term.varsL us) →
      Term.substL θ' r = (Term.substL θ r).map (Term.ren π Ren.id) ∧
        G.subst θ' = (G.subst θ).ren π Ren.id := by
  obtain ⟨π, hπ, hout⟩ := h.variant h'
  refine ⟨π, fun r G hG => ⟨?_, ?_⟩⟩
  · rw [← Term.renL_eq_map]
    exact Term.substL_agree π r (fun x _ => hπ x)
  · exact Goal.subst_agree π G θ θ' (fun x hx => hout x (hG x hx)) hπ

end StreamLog
