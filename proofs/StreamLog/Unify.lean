/-
StreamLog v0.10.1, §1.7 and §4.2: first-order unification with occurs check.

The rules of §3 use `mgu(t̄, ū)`, "an idempotent most general unifier whose
variables are among those of the two sides" (convention before Lemma 1),
which `Dynamic.lean` formalizes as the relation `IsMgu`. This module proves
the two facts about it that the specification uses by reference:

* `exists_mgu`: unifiable lists of terms have an mgu in the sense of `IsMgu`
  (`mguExists` in `SearchProgress` is the case of one equation);
* `mguTyped : MguTyped D`: **every** `IsMgu` of two lists that are typed at
  the same types under `Γ;Δ` is type-preserving on `Γ`, (A3) for most general
  unifiers (§4.2, the paragraph after (A3)).

*Existence* is the Martelli–Montanari procedure, read as an induction
(`mguFor_step`, `mguFor_all`): on the number of variables of the problem (an
equation `x = s` with `x ∉ vars(s)` eliminates `x`, `IsMgu.elim`), and inside
it on the size of the problem (deleting `x = x` and decomposing
`f(ā) = f(b̄)` make it smaller, `IsMgu.of_equiv`). A clash of head symbols and
the occurs check (`Term.occurs_no_unifier`) have no unifier. Set values are
decomposed like constructor terms; `con g ā` and `setv v̄` carry their arity
in their head (`Term.hd`).

*Type preservation of the constructed mgu* is an invariant of the procedure:
every equation of the problem is between two terms of one common type
(`TyEq`), and a binding `x ↦ s` is made only for an equation `x = s`, so `s`
has the type of `x`. The invariant asks for *some* common type of each
equation and never that the type of a term be unique. The empty set value,
which has every type `set(τ)`, therefore needs no special treatment: the only
uniqueness used is that of the type of a variable, its entry in `Γ`.

*From the constructed mgu `θ₀` to an arbitrary `IsMgu θ`* (`TyPres.of_mgu`):
each of the two is more general than the other, `θ₀θ = θ` and `θθ₀ = θ₀`. A
variable `z` outside `dom θ₀` has `(zθ)θ₀ = z`, so `zθ` is a variable `w`
with `wθ₀ = z`: either `w = z`, or `θ₀` binds `w` to `z` and then `w` and `z`
have one type because `θ₀` is type-preserving. Every variable of an image
`xθ₀` is outside `dom θ₀`, so `xθ = (xθ₀)θ` has the type of `xθ₀`, which is
the type of `x`. Uniqueness of mgus up to renaming is not needed.
-/
import StreamLog.PureAux

namespace StreamLog

/-! ### The size of a term -/

namespace Term

mutual
/-- The number of symbol occurrences of a term. -/
def size : Term → Nat
  | .var _ => 1
  | .const _ => 1
  | .con _ args => sizeL args + 1
  | .name _ => 1
  | .setv vs => sizeL vs + 1
def sizeL : List Term → Nat
  | [] => 0
  | t :: ts => t.size + sizeL ts
end

theorem size_pos : ∀ t : Term, 0 < t.size
  | .var _ => by simp [size]
  | .const _ => by simp [size]
  | .con _ _ => by simp [size]
  | .name _ => by simp [size]
  | .setv _ => by simp [size]

theorem sizeL_append : ∀ ts us : List Term, sizeL (ts ++ us) = sizeL ts + sizeL us
  | [], us => by simp [sizeL]
  | t :: ts, us => by
    show t.size + sizeL (ts ++ us) = t.size + sizeL ts + sizeL us
    rw [sizeL_append ts us]
    omega

mutual
/-- The image of a variable of `t` is not larger than the image of `t`. -/
theorem size_app_le (σ : Subst) (x : Var) :
    ∀ t : Term, x ∈ t.vars → (σ.app x).size ≤ (t.subst σ).size
  | .var y, h => by
    have e : x = y := by simpa [vars] using h
    rw [e]
    exact Nat.le_refl _
  | .const _, h => by simp [vars] at h
  | .con _ args, h => by
    have := size_app_leL σ x args (by simpa [vars] using h)
    show (σ.app x).size ≤ sizeL (substL σ args) + 1
    omega
  | .name _, h => by simp [vars] at h
  | .setv vs, h => by
    have := size_app_leL σ x vs (by simpa [vars] using h)
    show (σ.app x).size ≤ sizeL (substL σ vs) + 1
    omega
theorem size_app_leL (σ : Subst) (x : Var) :
    ∀ ts : List Term, x ∈ varsL ts → (σ.app x).size ≤ sizeL (substL σ ts)
  | [], h => by simp [varsL] at h
  | t :: ts, h => by
    show (σ.app x).size ≤ (t.subst σ).size + sizeL (substL σ ts)
    rcases Term.mem_varsL_cons.mp h with h | h
    · have := size_app_le σ x t h
      omega
    · have := size_app_leL σ x ts h
      omega
end

/-- **Occurs check.** An equation `x = s` in which `x` occurs in `s` and `s`
is not `x` itself has no unifier. -/
theorem occurs_no_unifier {x : Var} {s : Term} (hx : x ∈ s.vars) (hs : s ≠ .var x)
    (σ : Subst) : σ.app x ≠ s.subst σ := by
  intro e
  cases s with
  | var y =>
    have h : x = y := by simpa [vars] using hx
    exact hs (by rw [h])
  | const _ => simp [vars] at hx
  | con g args =>
    have h := size_app_leL σ x args (by simpa [vars] using hx)
    have h2 : (σ.app x).size = ((Term.con g args).subst σ).size := congrArg size e
    have h3 : ((Term.con g args).subst σ).size = sizeL (substL σ args) + 1 := rfl
    omega
  | name _ => simp [vars] at hx
  | setv vs =>
    have h := size_app_leL σ x vs (by simpa [vars] using hx)
    have h2 : (σ.app x).size = ((Term.setv vs).subst σ).size := congrArg size e
    have h3 : ((Term.setv vs).subst σ).size = sizeL (substL σ vs) + 1 := rfl
    omega

end Term

/-! ### Head symbols -/

/-- The head symbol of a term that is not a variable, with its arity. -/
inductive Head where
  | const (a : Const)
  | con (g : Sym) (n : Nat)
  | name (n : Name)
  | setv (n : Nat)
  deriving DecidableEq

namespace Term

/-- The head of a term; `none` for a variable. -/
def hd : Term → Option Head
  | .var _ => none
  | .const a => some (.const a)
  | .con g args => some (.con g args.length)
  | .name n => some (.name n)
  | .setv vs => some (.setv vs.length)

/-- The immediate subterms of a term. -/
def args : Term → List Term
  | .var _ => []
  | .const _ => []
  | .con _ args => args
  | .name _ => []
  | .setv vs => vs

theorem hd_eq_none {t : Term} (h : t.hd = none) : ∃ x, t = .var x := by
  cases t with
  | var x => exact ⟨x, rfl⟩
  | const _ => simp [hd] at h
  | con _ _ => simp [hd] at h
  | name _ => simp [hd] at h
  | setv _ => simp [hd] at h

theorem hd_subst {t : Term} (h : t.hd ≠ none) (σ : Subst) : (t.subst σ).hd = t.hd := by
  cases t with
  | var x => exact absurd rfl h
  | const a => rfl
  | con g args => simp [subst, hd]
  | name n => rfl
  | setv vs => simp [subst, hd]

theorem args_subst {t : Term} (h : t.hd ≠ none) (σ : Subst) :
    (t.subst σ).args = substL σ t.args := by
  cases t with
  | var x => exact absurd rfl h
  | const a => rfl
  | con g args => rfl
  | name n => rfl
  | setv vs => rfl

/-- A term that is not a variable is determined by its head and its
immediate subterms. -/
theorem eq_of_hd_args {t u : Term} (h : t.hd ≠ none) (hh : t.hd = u.hd)
    (ha : t.args = u.args) : t = u := by
  cases t <;> cases u <;> simp_all [hd, args]

/-- Two terms that are not variables have equal instances iff they have one
head and their immediate subterms have equal instances. -/
theorem subst_eq_iff {t u : Term} (ht : t.hd ≠ none) (hu : u.hd ≠ none) (σ : Subst) :
    t.subst σ = u.subst σ ↔ t.hd = u.hd ∧ substL σ t.args = substL σ u.args := by
  constructor
  · intro e
    refine ⟨?_, ?_⟩
    · rw [← hd_subst ht σ, ← hd_subst hu σ, e]
    · rw [← args_subst ht σ, ← args_subst hu σ, e]
  · rintro ⟨hh, ha⟩
    apply eq_of_hd_args
    · rw [hd_subst ht σ]
      exact ht
    · rw [hd_subst ht σ, hd_subst hu σ]
      exact hh
    · rw [args_subst ht σ, args_subst hu σ]
      exact ha

theorem vars_eq_args {t : Term} (h : t.hd ≠ none) : t.vars = varsL t.args := by
  cases t with
  | var x => exact absurd rfl h
  | const a => rfl
  | con g args => rfl
  | name n => rfl
  | setv vs => rfl

theorem size_eq_args {t : Term} (h : t.hd ≠ none) : t.size = sizeL t.args + 1 := by
  cases t with
  | var x => exact absurd rfl h
  | const a => rfl
  | con g args => rfl
  | name n => rfl
  | setv vs => rfl

/-- The head carries the arity. -/
theorem length_args_of_hd {t u : Term} (h : t.hd = u.hd) : t.args.length = u.args.length := by
  cases t <;> cases u <;> simp_all [hd, args]

/-- A term whose instance is a variable is a variable. -/
theorem eq_var_of_subst {t : Term} {σ : Subst} {z : Var} (h : t.subst σ = .var z) :
    ∃ w, t = .var w ∧ σ.app w = .var z := by
  cases t with
  | var w => exact ⟨w, rfl, h⟩
  | const _ => simp [subst] at h
  | con _ _ => simp [subst] at h
  | name _ => simp [subst] at h
  | setv _ => simp [subst] at h

/-! ### Substitutions -/

/-- `(tρ)σ = tθ` when `(yρ)σ = yθ` for every variable `y`. -/
theorem subst_subst_of {ρ σ θ : Subst} (h : ∀ y, (ρ.app y).subst σ = θ.app y) (t : Term) :
    (t.subst ρ).subst σ = t.subst θ := by
  rw [subst_comp]
  exact subst_congr t (fun y _ => by rw [Subst.app_comp, h])

theorem substL_subst_of {ρ σ θ : Subst} (h : ∀ y, (ρ.app y).subst σ = θ.app y)
    (ts : List Term) : substL σ (substL ρ ts) = substL θ ts := by
  rw [substL_comp]
  exact substL_congr ts (fun y _ => by rw [Subst.app_comp, h])

theorem app_single_same (x : Var) (s : Term) : (Subst.single x s).app x = s := by
  simp [Subst.app, Subst.single]

theorem app_single_other {x y : Var} (s : Term) (h : y ≠ x) :
    (Subst.single x s).app y = .var y :=
  Subst.app_of_none (Subst.single_other s h)

/-- The variables of `t̄[x ↦ s]` are those of `t̄` other than `x`, and those of `s`. -/
theorem mem_varsL_single {x z : Var} {s : Term} {ts : List Term}
    (h : z ∈ varsL (substL (Subst.single x s) ts)) : (z ∈ varsL ts ∧ z ≠ x) ∨ z ∈ s.vars := by
  obtain ⟨y, hy, hz⟩ := (mem_varsL_substL ts).mp h
  by_cases hyx : y = x
  · rw [hyx, app_single_same] at hz
    exact Or.inr hz
  · rw [app_single_other s hyx] at hz
    have e : z = y := by simpa [vars] using hz
    rw [e]
    exact Or.inl ⟨hy, hyx⟩

/-- A unifier of `x = s` agrees with `[x ↦ s]` followed by itself. -/
theorem single_app_subst {x : Var} {s : Term} {σ : Subst} (h : σ.app x = s.subst σ) :
    ∀ y, ((Subst.single x s).app y).subst σ = σ.app y := by
  intro y
  by_cases hy : y = x
  · rw [hy, app_single_same]
    exact h.symm
  · rw [app_single_other s hy]
    rfl

end Term

/-! ### Unification problems -/

theorem Unifiable.length_eq {ts us : List Term} (h : Unifiable ts us) :
    ts.length = us.length := by
  obtain ⟨σ, hσ⟩ := h
  have := congrArg List.length hσ
  simpa using this

theorem substL_cons_eq {σ : Subst} {t u : Term} {ts us : List Term} :
    Term.substL σ (t :: ts) = Term.substL σ (u :: us) ↔
      t.subst σ = u.subst σ ∧ Term.substL σ ts = Term.substL σ us := by
  show t.subst σ :: Term.substL σ ts = u.subst σ :: Term.substL σ us ↔ _
  constructor
  · intro e
    exact List.cons.inj e
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂]

theorem mem_varsL_swap {z : Var} {t u : Term} {ts us : List Term}
    (h : z ∈ Term.varsL (t :: ts) ∨ z ∈ Term.varsL (u :: us)) :
    z ∈ Term.varsL (u :: ts) ∨ z ∈ Term.varsL (t :: us) := by
  rcases h with h | h <;> rcases Term.mem_varsL_cons.mp h with h | h
  · exact Or.inr (Term.mem_varsL_cons.mpr (Or.inl h))
  · exact Or.inl (Term.mem_varsL_cons.mpr (Or.inr h))
  · exact Or.inl (Term.mem_varsL_cons.mpr (Or.inl h))
  · exact Or.inr (Term.mem_varsL_cons.mpr (Or.inr h))

/-! ### Most general unifiers -/

/-- The empty problem. -/
theorem IsMgu.nil : IsMgu Subst.empty [] [] where
  unif := rfl
  mg := fun _ _ _ => rfl
  dom := fun _ hx => absurd rfl hx
  rng := fun _ _ hx => by simp [Subst.empty] at hx

/-- An mgu of an equivalent problem with no more variables is an mgu. -/
theorem IsMgu.of_equiv {θ : Subst} {ts us ts' us' : List Term} (h : IsMgu θ ts' us')
    (hu : ∀ σ : Subst, Term.substL σ ts = Term.substL σ us ↔
      Term.substL σ ts' = Term.substL σ us')
    (hv : ∀ z, z ∈ Term.varsL ts' ∨ z ∈ Term.varsL us' → z ∈ Term.varsL ts ∨ z ∈ Term.varsL us) :
    IsMgu θ ts us where
  unif := (hu θ).mpr h.unif
  mg := fun σ hσ => h.mg σ ((hu σ).mp hσ)
  dom := fun x hx => hv x (h.dom x hx)
  rng := fun x t hx z hz => ⟨hv z (h.rng x t hx z hz).1, (h.rng x t hx z hz).2⟩

/-- The variables of the problem after eliminating `x` are variables of the
problem before, other than `x`. -/
theorem vars_elim {x : Var} {s : Term} {ts us : List Term} (hxs : x ∉ s.vars) {z : Var}
    (hz : z ∈ Term.varsL (Term.substL (Subst.single x s) ts) ∨
      z ∈ Term.varsL (Term.substL (Subst.single x s) us)) :
    (z ∈ Term.varsL (.var x :: ts) ∨ z ∈ Term.varsL (s :: us)) ∧ z ≠ x := by
  have hzs : z ∈ s.vars → z ≠ x := fun h e => hxs (e ▸ h)
  rcases hz with hz | hz
  · rcases Term.mem_varsL_single hz with ⟨h₁, h₂⟩ | h₁
    · exact ⟨Or.inl (Term.mem_varsL_cons.mpr (Or.inr h₁)), h₂⟩
    · exact ⟨Or.inr (Term.mem_varsL_cons.mpr (Or.inl h₁)), hzs h₁⟩
  · rcases Term.mem_varsL_single hz with ⟨h₁, h₂⟩ | h₁
    · exact ⟨Or.inr (Term.mem_varsL_cons.mpr (Or.inr h₁)), h₂⟩
    · exact ⟨Or.inr (Term.mem_varsL_cons.mpr (Or.inl h₁)), hzs h₁⟩

/-- **Variable elimination.** If `x ∉ vars(s)` and `θ'` is an mgu of the
problem with `x` replaced by `s`, then `[x ↦ s]θ'` is an mgu of `x = s`
together with the problem. -/
theorem IsMgu.elim {x : Var} {s : Term} {ts us : List Term} {θ' : Subst} (hxs : x ∉ s.vars)
    (h : IsMgu θ' (Term.substL (Subst.single x s) ts) (Term.substL (Subst.single x s) us)) :
    IsMgu ((Subst.single x s).comp θ') (.var x :: ts) (s :: us) := by
  have hoff : ∀ z, z ≠ x → ((Subst.single x s).comp θ') z = θ' z := by
    intro z hz
    simp [Subst.comp, Subst.single_other s hz]
  have hss : s.subst (Subst.single x s) = s :=
    Term.subst_eq_self (fun z hz => Subst.single_other s (fun e => hxs (e ▸ hz)))
  have hvx : (Term.var x).subst (Subst.single x s) = s := Term.app_single_same x s
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- a unifier
    show Term.subst _ (.var x) :: Term.substL _ ts = Term.subst _ s :: Term.substL _ us
    rw [← Term.subst_comp, ← Term.subst_comp, ← Term.substL_comp, ← Term.substL_comp, h.unif,
      hss, hvx]
  · -- most general
    intro σ hσ
    obtain ⟨hhd, htl⟩ := substL_cons_eq.mp hσ
    have hη := Term.single_app_subst (σ := σ) (x := x) (s := s) hhd
    have hσ' : Term.substL σ (Term.substL (Subst.single x s) ts) =
        Term.substL σ (Term.substL (Subst.single x s) us) := by
      rw [Term.substL_subst_of hη, Term.substL_subst_of hη]
      exact htl
    have hθ' := h.mg σ hσ'
    intro y
    rw [Subst.app_comp, Term.subst_subst_of hθ', hη]
  · -- domain
    intro y hy
    by_cases hyx : y = x
    · rw [hyx]
      exact Or.inl (Term.mem_varsL_cons.mpr (Or.inl (by simp [Term.vars])))
    · rw [hoff y hyx] at hy
      exact (vars_elim hxs (h.dom y hy)).1
  · -- range
    intro y t hy z hz
    by_cases hyx : y = x
    · rw [hyx] at hy
      have hx' : ((Subst.single x s).comp θ') x = some (s.subst θ') := by
        simp [Subst.comp]
      rw [hx'] at hy
      rw [← Option.some.inj hy] at hz
      obtain ⟨w, hw, hzw⟩ := (Term.mem_vars_subst s).mp hz
      cases e : θ' w with
      | none =>
        rw [Subst.app_of_none e] at hzw
        have hzw' : z = w := by simpa [Term.vars] using hzw
        rw [hzw']
        have hwx : w ≠ x := fun e' => hxs (e' ▸ hw)
        exact ⟨Or.inr (Term.mem_varsL_cons.mpr (Or.inl hw)), by rw [hoff w hwx]; exact e⟩
      | some t' =>
        rw [Subst.app_of_some e] at hzw
        obtain ⟨hz₁, hz₂⟩ := h.rng w t' e z hzw
        obtain ⟨hz₃, hzx⟩ := vars_elim hxs hz₁
        exact ⟨hz₃, by rw [hoff z hzx]; exact hz₂⟩
    · rw [hoff y hyx] at hy
      obtain ⟨hz₁, hz₂⟩ := h.rng y t hy z hz
      obtain ⟨hz₃, hzx⟩ := vars_elim hxs hz₁
      exact ⟨hz₃, by rw [hoff z hzx]; exact hz₂⟩

/-! ### Typed problems -/

/-- `θ` is type-preserving on `Γ`: the condition (A3). -/
def TyPres (D : Decls) (Δ : NCtx) (Γ : Ctx) (θ : Subst) : Prop :=
  ∀ x τ m, Γ x = some (τ, m) → HasTy D Δ Γ (θ.app x) τ

/-- A typed term stays typed under a substitution that is type-preserving on
the variables of the term. -/
theorem HasTy.subst_of {D : Decls} {Δ : NCtx} {Γ : Ctx} {t : Term} {τ : Ty}
    (h : HasTy D Δ Γ t τ) {σ : Subst}
    (hσ : ∀ z, z ∈ t.vars → ∀ τ' m, Γ z = some (τ', m) → HasTy D Δ Γ (σ.app z) τ') :
    HasTy D Δ Γ (t.subst σ) τ := by
  induction h with
  | @var Γ x τ m h =>
    simp only [Term.subst]
    exact hσ x (by simp [Term.vars]) τ m h
  | const h => exact .const h
  | @con Γ g args τs δ targs hs hl _ ih =>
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
  | @set Γ vs τ h hnf _ =>
    simp only [Term.subst]
    have e : Term.substL σ vs = vs := Term.substL_eq_self (fun x hx => by
      obtain ⟨v, hv, hxv⟩ := Term.mem_varsL.mp hx
      exact absurd rfl ((h v hv).vars_dom x hxv))
    rw [e]
    exact .set h hnf

theorem HasTy.subst_tp {D : Decls} {Δ : NCtx} {Γ : Ctx} {t : Term} {τ : Ty}
    (h : HasTy D Δ Γ t τ) {θ : Subst} (hθ : TyPres D Δ Γ θ) : HasTy D Δ Γ (t.subst θ) τ :=
  h.subst_of (fun z _ τ' m hz => hθ z τ' m hz)

theorem TyPres.empty {D : Decls} {Δ : NCtx} {Γ : Ctx} : TyPres D Δ Γ Subst.empty :=
  fun _ _ _ h => .var h

/-- Two lists of terms whose entries are pairwise typed at one common type:
the invariant of unification. Each equation has *some* common type; the type
need not be unique (the empty set value has every set type). -/
inductive TyEq (D : Decls) (Δ : NCtx) (Γ : Ctx) : List Term → List Term → Prop where
  | nil : TyEq D Δ Γ [] []
  | cons {t u : Term} {ts us : List Term} {τ : Ty} :
      HasTy D Δ Γ t τ → HasTy D Δ Γ u τ → TyEq D Δ Γ ts us → TyEq D Δ Γ (t :: ts) (u :: us)

theorem TyL.of_zip {D : Decls} {Δ : NCtx} {Γ : Ctx} {ts : List Term} {τs : List Ty}
    (hl : ts.length = τs.length) (h : ∀ p, p ∈ ts.zip τs → HasTy D Δ Γ p.1 p.2) :
    TyL D Δ Γ ts τs := by
  induction ts generalizing τs with
  | nil =>
    cases τs with
    | nil => exact .nil
    | cons _ _ => simp at hl
  | cons t ts ih =>
    cases τs with
    | nil => simp at hl
    | cons τ τs =>
      exact .cons (h (t, τ) (by simp)) (ih (by simpa using hl) (fun p hp => h p (by simp [hp])))

namespace TyEq

variable {D : Decls} {Δ : NCtx} {Γ : Ctx}

theorem of_tyL {ts us : List Term} {τs : List Ty} (h₁ : TyL D Δ Γ ts τs)
    (h₂ : TyL D Δ Γ us τs) : TyEq D Δ Γ ts us := by
  induction h₁ generalizing us with
  | nil =>
    cases h₂
    exact .nil
  | cons ht _ ih =>
    cases h₂ with
    | cons hu hus => exact .cons ht hu (ih hus)

theorem of_all {vs ws : List Term} {τ : Ty} (hl : vs.length = ws.length)
    (hv : ∀ v, v ∈ vs → HasTy D Δ Γ v τ) (hw : ∀ w, w ∈ ws → HasTy D Δ Γ w τ) :
    TyEq D Δ Γ vs ws := by
  induction vs generalizing ws with
  | nil =>
    cases ws with
    | nil => exact .nil
    | cons _ _ => simp at hl
  | cons v vs ih =>
    cases ws with
    | nil => simp at hl
    | cons w ws =>
      exact .cons (hv v List.mem_cons_self) (hw w List.mem_cons_self)
        (ih (by simpa using hl) (fun v' h => hv v' (List.mem_cons_of_mem _ h))
          (fun w' h => hw w' (List.mem_cons_of_mem _ h)))

theorem append {ts us ts' us' : List Term} (h₁ : TyEq D Δ Γ ts us) (h₂ : TyEq D Δ Γ ts' us') :
    TyEq D Δ Γ (ts ++ ts') (us ++ us') := by
  induction h₁ with
  | nil => exact h₂
  | cons ht hu _ ih => exact .cons ht hu ih

theorem subst {ts us : List Term} (h : TyEq D Δ Γ ts us) {θ : Subst}
    (hθ : TyPres D Δ Γ θ) : TyEq D Δ Γ (Term.substL θ ts) (Term.substL θ us) := by
  induction h with
  | nil => exact .nil
  | @cons t u ts us τ ht hu _ ih =>
    show TyEq D Δ Γ (t.subst θ :: Term.substL θ ts) (u.subst θ :: Term.substL θ us)
    exact .cons (ht.subst_tp hθ) (hu.subst_tp hθ) ih

theorem vars_dom {ts us : List Term} (h : TyEq D Δ Γ ts us) :
    ∀ z, z ∈ Term.varsL ts ∨ z ∈ Term.varsL us → Γ z ≠ none := by
  induction h with
  | nil =>
    intro z hz
    simp [Term.varsL] at hz
  | cons ht hu _ ih =>
    intro z hz
    rcases hz with hz | hz
    · rcases Term.mem_varsL_cons.mp hz with hz | hz
      · exact ht.vars_dom z hz
      · exact ih z (Or.inl hz)
    · rcases Term.mem_varsL_cons.mp hz with hz | hz
      · exact hu.vars_dom z hz
      · exact ih z (Or.inr hz)

theorem tail {t u : Term} {ts us : List Term} (h : TyEq D Δ Γ (t :: ts) (u :: us)) :
    TyEq D Δ Γ ts us := by
  cases h with
  | cons _ _ hr => exact hr

theorem swap_head {t u : Term} {ts us : List Term} (h : TyEq D Δ Γ (t :: ts) (u :: us)) :
    TyEq D Δ Γ (u :: ts) (t :: us) := by
  cases h with
  | cons ht hu hr => exact .cons hu ht hr

/-- The immediate subterms of two terms of one type and one head are pairwise
typed at common types: the constructor's argument types, or the element type
of the set type (whichever one the two set values share). -/
theorem args {t u : Term} {τ : Ty} (ht : HasTy D Δ Γ t τ) (hu : HasTy D Δ Γ u τ)
    (hh : t.hd = u.hd) : TyEq D Δ Γ t.args u.args := by
  cases t with
  | con g as =>
    cases u with
    | con g' bs =>
      simp only [Term.hd, Option.some.injEq, Head.con.injEq] at hh
      obtain ⟨rfl, _⟩ := hh
      cases ht with
      | con hs hl₁ ha =>
        cases hu with
        | con hs' hl₂ hb =>
          obtain rfl := Decls.ConInst.unique hs hs'
          exact of_tyL (TyL.of_zip hl₁ ha) (TyL.of_zip hl₂ hb)
    | var _ => simp [Term.hd] at hh
    | const _ => simp [Term.hd] at hh
    | name _ => simp [Term.hd] at hh
    | setv _ => simp [Term.hd] at hh
  | setv vs =>
    cases u with
    | setv ws =>
      simp only [Term.hd, Option.some.injEq, Head.setv.injEq] at hh
      cases ht with
      | set hv _ =>
        cases hu with
        | set hw _ =>
          exact of_all hh (fun v h => (hv v h).of_closed Γ) (fun w h => (hw w h).of_closed Γ)
    | var _ => simp [Term.hd] at hh
    | const _ => simp [Term.hd] at hh
    | con _ _ => simp [Term.hd] at hh
    | name _ => simp [Term.hd] at hh
  | var x =>
    have e : u.args = [] := List.eq_nil_of_length_eq_zero (Term.length_args_of_hd hh).symm
    rw [e]
    exact .nil
  | const a =>
    have e : u.args = [] := List.eq_nil_of_length_eq_zero (Term.length_args_of_hd hh).symm
    rw [e]
    exact .nil
  | name n =>
    have e : u.args = [] := List.eq_nil_of_length_eq_zero (Term.length_args_of_hd hh).symm
    rw [e]
    exact .nil

/-- Decomposition keeps the invariant. -/
theorem decomp {t u : Term} {ts us : List Term} (h : TyEq D Δ Γ (t :: ts) (u :: us))
    (hh : t.hd = u.hd) : TyEq D Δ Γ (t.args ++ ts) (u.args ++ us) := by
  cases h with
  | cons ht hu hr => exact append (args ht hu hh) hr

end TyEq

/-- Variable elimination keeps type preservation: `[x ↦ s]` is type-preserving
because `s` has the type of `x`, so the reduced problem is typed, and the
composite of two type-preserving substitutions is type-preserving. -/
theorem TyPres.elim {D : Decls} {Δ : NCtx} {Γ : Ctx} {x : Var} {s : Term} {ts us : List Term}
    {θ' : Subst} (hte : TyEq D Δ Γ (.var x :: ts) (s :: us))
    (h' : TyEq D Δ Γ (Term.substL (Subst.single x s) ts) (Term.substL (Subst.single x s) us) →
      TyPres D Δ Γ θ') :
    TyPres D Δ Γ ((Subst.single x s).comp θ') := by
  cases hte with
  | cons hx hs hr =>
    cases hx with
    | var hΓx =>
      have hη : TyPres D Δ Γ (Subst.single x s) := by
        intro y τ' m' hy
        by_cases hyx : y = x
        · rw [hyx, Term.app_single_same]
          rw [hyx, hΓx] at hy
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hy)
          exact hs
        · rw [Term.app_single_other s hyx]
          exact .var hy
      have hθ' := h' (hr.subst hη)
      intro y τ' m' hy
      rw [Subst.app_comp]
      exact (hη y τ' m' hy).subst_tp hθ'

/-- **Transfer of (A3).** If one mgu `θ₀` of a typed problem is
type-preserving, every mgu `θ` of it is: the two are instances of each other,
and the variables that `θ` puts in place of residual variables of `θ₀` have
the right types. -/
theorem TyPres.of_mgu {D : Decls} {Δ : NCtx} {Γ : Ctx} {θ₀ θ : Subst} {ts us : List Term}
    (h₀ : IsMgu θ₀ ts us) (htp : TyPres D Δ Γ θ₀) (hte : TyEq D Δ Γ ts us)
    (h : IsMgu θ ts us) : TyPres D Δ Γ θ := by
  -- a variable outside `dom θ₀` is sent by `θ` to a variable of its own type
  have hres : ∀ z τ m, Γ z = some (τ, m) → θ₀ z = none → HasTy D Δ Γ (θ.app z) τ := by
    intro z τ m hz hz₀
    have e : (θ.app z).subst θ₀ = .var z := by
      rw [h.mg θ₀ h₀.unif z, Subst.app_of_none hz₀]
    obtain ⟨w, hw, hwz⟩ := Term.eq_var_of_subst e
    rw [hw]
    cases hw₀ : θ₀ w with
    | none =>
      rw [Subst.app_of_none hw₀] at hwz
      have e' : w = z := Term.var.inj hwz
      rw [e']
      exact .var hz
    | some t₀ =>
      have hΓw : Γ w ≠ none :=
        hte.vars_dom w (h₀.dom w (by rw [hw₀]; exact Option.some_ne_none _))
      cases hΓ : Γ w with
      | none => exact absurd hΓ hΓw
      | some p =>
        obtain ⟨τw, mw⟩ := p
        have hty := htp w τw mw hΓ
        rw [hwz] at hty
        cases hty with
        | var hz' =>
          rw [hz] at hz'
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hz')
          exact .var hΓ
  intro x τ m hx
  rw [← h₀.mg θ h.unif x]
  refine (htp x τ m hx).subst_of (fun z hz τ' m' hz' => hres z τ' m' hz' ?_)
  cases hx₀ : θ₀ x with
  | none =>
    rw [Subst.app_of_none hx₀] at hz
    have e : z = x := by simpa [Term.vars] using hz
    rw [e]
    exact hx₀
  | some t =>
    rw [Subst.app_of_some hx₀] at hz
    exact (h₀.rng x t hx₀ z hz).2

/-! ### Existence -/

/-- What the induction proves of a problem: an mgu that is type-preserving
under every typing of the problem. -/
abbrev MguFor (ts us : List Term) : Prop :=
  ∃ θ, IsMgu θ ts us ∧ ∀ (D : Decls) (Δ : NCtx) (Γ : Ctx), TyEq D Δ Γ ts us → TyPres D Δ Γ θ

/-- The hypothesis of the outer induction: problems over fewer than `n`
variables. -/
abbrev MguBelow (n : Nat) : Prop :=
  ∀ V : List Var, V.length < n → ∀ ts us : List Term,
    (∀ z, z ∈ Term.varsL ts ∨ z ∈ Term.varsL us → z ∈ V) → Unifiable ts us → MguFor ts us

/-- An equation `x = s` with `x ∉ vars(s)`, by the outer induction. -/
theorem mguFor_elim {n : Nat} (ihn : MguBelow n) {V : List Var} (hV : V.length ≤ n) {x : Var}
    {s : Term} {ts us : List Term} (hxs : x ∉ s.vars)
    (hv : ∀ z, z ∈ Term.varsL (.var x :: ts) ∨ z ∈ Term.varsL (s :: us) → z ∈ V)
    (hu : Unifiable (.var x :: ts) (s :: us)) : MguFor (.var x :: ts) (s :: us) := by
  obtain ⟨σ, hσ⟩ := hu
  obtain ⟨hhd, htl⟩ := substL_cons_eq.mp hσ
  have hη := Term.single_app_subst (σ := σ) (x := x) (s := s) hhd
  have hu' : Unifiable (Term.substL (Subst.single x s) ts) (Term.substL (Subst.single x s) us) :=
    ⟨σ, by rw [Term.substL_subst_of hη, Term.substL_subst_of hη]; exact htl⟩
  have hxV : x ∈ V := hv x (Or.inl (Term.mem_varsL_cons.mpr (Or.inl (by simp [Term.vars]))))
  have hlen : (V.erase x).length < n := by
    rw [List.length_erase_of_mem hxV]
    have := List.length_pos_of_mem hxV
    omega
  have hv' : ∀ z, z ∈ Term.varsL (Term.substL (Subst.single x s) ts) ∨
      z ∈ Term.varsL (Term.substL (Subst.single x s) us) → z ∈ V.erase x := by
    intro z hz
    obtain ⟨h₁, h₂⟩ := vars_elim hxs hz
    exact (List.mem_erase_of_ne h₂).mpr (hv z h₁)
  obtain ⟨θ', h₁, h₂⟩ := ihn (V.erase x) hlen _ _ hv' hu'
  exact ⟨_, IsMgu.elim hxs h₁, fun D Δ Γ hte => TyPres.elim hte (h₂ D Δ Γ)⟩

/-- The inner induction, on the size of the problem. -/
theorem mguFor_step (n : Nat) (ihn : MguBelow n) :
    ∀ (k : Nat) (V : List Var), V.length ≤ n → ∀ ts us : List Term,
      Term.sizeL ts + Term.sizeL us ≤ k →
      (∀ z, z ∈ Term.varsL ts ∨ z ∈ Term.varsL us → z ∈ V) → Unifiable ts us →
      MguFor ts us := by
  intro k
  induction k with
  | zero =>
    intro V _ ts us hk _ hu
    cases ts with
    | nil =>
      cases us with
      | nil => exact ⟨Subst.empty, IsMgu.nil, fun _ _ _ _ => TyPres.empty⟩
      | cons u us => exact absurd hu.length_eq (by simp)
    | cons t ts =>
      have := Term.size_pos t
      have hk' : t.size + Term.sizeL ts + Term.sizeL us ≤ 0 := hk
      omega
  | succ k ihk =>
    intro V hV ts us hk hv hu
    cases ts with
    | nil =>
      cases us with
      | nil => exact ⟨Subst.empty, IsMgu.nil, fun _ _ _ _ => TyPres.empty⟩
      | cons u us => exact absurd hu.length_eq (by simp)
    | cons t ts =>
      cases us with
      | nil => exact absurd hu.length_eq (by simp)
      | cons u us =>
        have hsz : t.size + Term.sizeL ts + (u.size + Term.sizeL us) ≤ k + 1 := hk
        obtain ⟨σ₀, hσ₀⟩ := id hu
        obtain ⟨hhd, htl⟩ := substL_cons_eq.mp hσ₀
        cases ht : t.hd with
        | none =>
          obtain ⟨x, rfl⟩ := Term.hd_eq_none ht
          by_cases hux : u = .var x
          · -- delete `x = x`
            subst hux
            have hsz' : Term.sizeL ts + Term.sizeL us ≤ k := by
              simp only [Term.size] at hsz
              omega
            have hv' : ∀ z, z ∈ Term.varsL ts ∨ z ∈ Term.varsL us → z ∈ V := by
              intro z hz
              rcases hz with hz | hz
              · exact hv z (Or.inl (Term.mem_varsL_cons.mpr (Or.inr hz)))
              · exact hv z (Or.inr (Term.mem_varsL_cons.mpr (Or.inr hz)))
            obtain ⟨θ, h₁, h₂⟩ := ihk V hV ts us hsz' hv' ⟨σ₀, htl⟩
            refine ⟨θ, IsMgu.of_equiv h₁ (fun σ => ?_) (fun z hz => ?_),
              fun D Δ Γ hte => h₂ D Δ Γ hte.tail⟩
            · rw [substL_cons_eq]
              exact ⟨fun e => e.2, fun e => ⟨rfl, e⟩⟩
            · rcases hz with hz | hz
              · exact Or.inl (Term.mem_varsL_cons.mpr (Or.inr hz))
              · exact Or.inr (Term.mem_varsL_cons.mpr (Or.inr hz))
          · by_cases hxu : x ∈ u.vars
            · -- occurs check
              exact absurd hhd (Term.occurs_no_unifier hxu hux σ₀)
            · -- eliminate `x`
              exact mguFor_elim ihn hV hxu hv hu
        | some a =>
          have ht' : t.hd ≠ none := by
            rw [ht]
            exact Option.some_ne_none a
          cases hu' : u.hd with
          | none =>
            obtain ⟨y, rfl⟩ := Term.hd_eq_none hu'
            have hty : t ≠ .var y := by
              intro e
              rw [e] at ht
              simp [Term.hd] at ht
            by_cases hyt : y ∈ t.vars
            · -- occurs check
              exact absurd hhd.symm (Term.occurs_no_unifier hyt hty σ₀)
            · -- orient `t = y` to `y = t` and eliminate `y`
              have hv' : ∀ z, z ∈ Term.varsL (.var y :: ts) ∨ z ∈ Term.varsL (t :: us) →
                  z ∈ V := fun z hz => hv z (mem_varsL_swap hz)
              have hu'' : Unifiable (.var y :: ts) (t :: us) :=
                ⟨σ₀, substL_cons_eq.mpr ⟨hhd.symm, htl⟩⟩
              obtain ⟨θ, h₁, h₂⟩ := mguFor_elim ihn hV hyt hv' hu''
              refine ⟨θ, IsMgu.of_equiv h₁ (fun σ => ?_) (fun z hz => mem_varsL_swap hz),
                fun D Δ Γ hte => h₂ D Δ Γ hte.swap_head⟩
              rw [substL_cons_eq, substL_cons_eq]
              exact ⟨fun e => ⟨e.1.symm, e.2⟩, fun e => ⟨e.1.symm, e.2⟩⟩
          | some b =>
            have hu'' : u.hd ≠ none := by
              rw [hu']
              exact Option.some_ne_none b
            by_cases hab : t.hd = u.hd
            · -- decompose
              have hlen : t.args.length = u.args.length := Term.length_args_of_hd hab
              have hsz' : Term.sizeL (t.args ++ ts) + Term.sizeL (u.args ++ us) ≤ k := by
                rw [Term.sizeL_append, Term.sizeL_append]
                rw [Term.size_eq_args ht', Term.size_eq_args hu''] at hsz
                omega
              have hvars : ∀ z, z ∈ Term.varsL (t.args ++ ts) ∨ z ∈ Term.varsL (u.args ++ us) →
                  z ∈ Term.varsL (t :: ts) ∨ z ∈ Term.varsL (u :: us) := by
                intro z hz
                rcases hz with hz | hz
                · rcases Term.mem_varsL_append.mp hz with hz | hz
                  · rw [← Term.vars_eq_args ht'] at hz
                    exact Or.inl (Term.mem_varsL_cons.mpr (Or.inl hz))
                  · exact Or.inl (Term.mem_varsL_cons.mpr (Or.inr hz))
                · rcases Term.mem_varsL_append.mp hz with hz | hz
                  · rw [← Term.vars_eq_args hu''] at hz
                    exact Or.inr (Term.mem_varsL_cons.mpr (Or.inl hz))
                  · exact Or.inr (Term.mem_varsL_cons.mpr (Or.inr hz))
              have hequiv : ∀ σ : Subst, Term.substL σ (t :: ts) = Term.substL σ (u :: us) ↔
                  Term.substL σ (t.args ++ ts) = Term.substL σ (u.args ++ us) := by
                intro σ
                rw [substL_cons_eq, Term.subst_eq_iff ht' hu'' σ]
                simp only [Term.substL_eq_map, List.map_append]
                constructor
                · rintro ⟨⟨_, h₁⟩, h₂⟩
                  rw [h₁, h₂]
                · intro e
                  have hl : (t.args.map (Term.subst σ)).length =
                      (u.args.map (Term.subst σ)).length := by
                    simp [hlen]
                  obtain ⟨h₁, h₂⟩ := List.append_inj e hl
                  exact ⟨⟨hab, h₁⟩, h₂⟩
              obtain ⟨θ, h₁, h₂⟩ := ihk V hV _ _ hsz' (fun z hz => hv z (hvars z hz))
                ⟨σ₀, (hequiv σ₀).mp hσ₀⟩
              exact ⟨θ, IsMgu.of_equiv h₁ hequiv hvars, fun D Δ Γ hte => h₂ D Δ Γ (hte.decomp hab)⟩
            · -- clash
              exact absurd ((Term.subst_eq_iff ht' hu'' σ₀).mp hhd).1 hab

/-- The outer induction, on the number of variables. -/
theorem mguFor_all : ∀ (n : Nat) (V : List Var), V.length ≤ n → ∀ ts us : List Term,
    (∀ z, z ∈ Term.varsL ts ∨ z ∈ Term.varsL us → z ∈ V) → Unifiable ts us →
    MguFor ts us := by
  intro n
  induction n with
  | zero =>
    intro V hV ts us hv hu
    exact mguFor_step 0 (fun _ h => absurd h (Nat.not_lt_zero _)) _ V hV ts us
      (Nat.le_refl _) hv hu
  | succ n ihn =>
    intro V hV ts us hv hu
    exact mguFor_step (n + 1) (fun V' h => ihn V' (Nat.le_of_lt_succ h)) _ V hV ts us
      (Nat.le_refl _) hv hu

/-- Unifiable lists have an mgu that is type-preserving under every typing of
the problem. -/
theorem exists_mgu_typed {ts us : List Term} (hu : Unifiable ts us) : MguFor ts us :=
  mguFor_all _ (Term.varsL ts ++ Term.varsL us) (Nat.le_refl _) ts us
    (fun _ hz => List.mem_append.mpr hz) hu

/-- **Existence of mgus** (the convention before Lemma 1, §1.7): two unifiable
lists of terms have a most general unifier in the sense of `IsMgu`. -/
theorem exists_mgu {ts us : List Term} (hu : Unifiable ts us) : ∃ θ, IsMgu θ ts us :=
  let ⟨θ, h, _⟩ := exists_mgu_typed hu
  ⟨θ, h⟩

/-- **(A3) for most general unifiers** (§4.2, the paragraph after (A3)):
every mgu of two lists of terms typed at the same types under `Γ;Δ` is
type-preserving on `Γ`. This discharges the standing hypothesis `MguTyped`. -/
theorem mguTyped (D : Decls) : MguTyped D := by
  intro Δ Γ ts us τs θ hts hus hθ
  obtain ⟨θ₀, h₀, htp⟩ := exists_mgu_typed ⟨θ, hθ.unif⟩
  have hte := TyEq.of_tyL hts hus
  exact TyPres.of_mgu h₀ (htp D Δ Γ hte) hte hθ

/-- `IsMgu.admissible` without the hypothesis `MguTyped`: an mgu of two tuples
typed under `Γ` at the same types is admissible for `Γ`. -/
theorem IsMgu.admissible' {D : Decls} {Δ : NCtx} {Γ : Ctx} {θ : Subst} {ts us : List Term}
    {τs : List Ty} (hθ : IsMgu θ ts us) (hts : TyL D Δ Γ ts τs) (hus : TyL D Δ Γ us τs) :
    Admissible D Δ Γ θ :=
  hθ.admissible (mguTyped D) hts hus

/-! ### Examples -/

/-- The occurs check: `x = g(x)` has no unifier. -/
example (x : Var) (g : Sym) : ¬ Unifiable [.var x] [.con g [.var x]] := by
  rintro ⟨σ, hσ⟩
  exact Term.occurs_no_unifier (by simp [Term.vars, Term.varsL]) (by simp) σ
    (substL_cons_eq.mp hσ).1

/-- The empty set value has every set type: the equation `{} = {}` is typed at
`set(int)` and at `set(string)` alike, and `TyEq` asks for one common type. -/
example (D : Decls) (Δ : NCtx) (Γ : Ctx) : TyEq D Δ Γ [.setv []] [.setv []] :=
  .cons (τ := .set (.base .int)) (.set (fun _ h => by cases h) (fun h => by cases h))
    (.set (fun _ h => by cases h) (fun h => by cases h)) .nil

/-- (A3) for a set-typed variable and the empty set value: whichever mgu of
`x = {}` is chosen, its image of `x` has the type of `x`. -/
example (D : Decls) (θ : Subst) (h : IsMgu θ [.var 0] [.setv []]) :
    HasTy D NCtx.empty (Ctx.empty.ext 0 (.set (.base .int)) .u) (θ.app 0) (.set (.base .int)) :=
  mguTyped D NCtx.empty (Ctx.empty.ext 0 (.set (.base .int)) .u) [.var 0] [.setv []]
    [.set (.base .int)] θ (.cons (.var (Ctx.ext_same _ _ _ _)) .nil)
    (.cons (.set (fun _ h => by cases h) (fun h => by cases h)) .nil) h 0 _ .u
    (Ctx.ext_same _ _ _ _)

end StreamLog
