/-
StreamLog v0.10.1, §4.2: Lemma 4(iv), procedure expansion.

* substitutions do not change the binders of a process, nor whether it is
  sequential;
* Lemma 2(ii) with the exit contexts described by what they extend
  (`Reaches`);
* a substitution apart from the context of a typed process is the identity
  on it, and `▹` commutes with the two substitutions;
* the parameter lists of a call: `[ȳ ↦ ē]` is typed from the context of the
  clause head into the context of the caller, `[ȳ ↦ w̄]` is injective on the
  linear context of the head and its image is `Π_args`;
* Lemma 4(iv).

`Pi` stands for the linear context `Π` of the specification.
-/
import StreamLog.SubstLemma
import StreamLog.Promise

namespace StreamLog

/-! ### Binders under substitution -/

/-- The variable bound by an action, as a list. -/
def Action.bvL (a : Action) : List Var :=
  match a.bv with
  | some x => [x]
  | none => []

namespace Action

theorem bvL_subst (θ : Subst) (a : Action) : (a.subst θ).bvL = a.bvL := by
  cases a <;> rfl

theorem bvL_csubst (ρ : CapSubst) (a : Action) : (a.csubst ρ).bvL = a.bvL := by
  cases a <;> rfl

end Action

namespace Proc

theorem bv_act (a : Action) (P : Proc) : (Proc.act a P).bv = a.bvL ++ P.bv := by
  cases a <;> rfl

theorem bv_subst : ∀ (P : Proc) (θ : Subst), (P.subst θ).bv = P.bv
  | .nil, _ => rfl
  | .act a P, θ => by
    show (Proc.act (a.subst θ) (P.subst (θ.under a))).bv = (Proc.act a P).bv
    rw [bv_act, bv_act, Action.bvL_subst, bv_subst P (θ.under a)]
  | .ite p ū P Q, θ => by
    show (P.subst θ).bv ++ (Q.subst θ).bv = P.bv ++ Q.bv
    rw [bv_subst P θ, bv_subst Q θ]
  | .par P Q, θ => by
    show (P.subst θ).bv ++ (Q.subst θ).bv = P.bv ++ Q.bv
    rw [bv_subst P θ, bv_subst Q θ]
  | .newc _ _ _ P, θ => bv_subst P θ
  | .newf _ _ P, θ => bv_subst P θ
  | .ex x τ P, θ => by
    show x :: (P.subst (θ.erase x)).bv = x :: P.bv
    rw [bv_subst P (θ.erase x)]
  | .recvc k x ys P, θ => by
    show x :: (ys ++ (P.subst (θ.erase x)).bv) = x :: (ys ++ P.bv)
    rw [bv_subst P (θ.erase x)]
  | .on k x ys P Q, θ => by
    show x :: (ys ++ ((P.subst (θ.erase x)).bv ++ (Q.subst θ).bv)) = x :: (ys ++ (P.bv ++ Q.bv))
    rw [bv_subst P (θ.erase x), bv_subst Q θ]
  | .newce _ _ _ _ _ P, θ => bv_subst P θ

theorem bn_subst : ∀ (P : Proc) (θ : Subst), (P.subst θ).bn = P.bn
  | .nil, _ => rfl
  | .act a P, θ => bn_subst P (θ.under a)
  | .ite p ū P Q, θ => by
    show (P.subst θ).bn ++ (Q.subst θ).bn = P.bn ++ Q.bn
    rw [bn_subst P θ, bn_subst Q θ]
  | .par P Q, θ => by
    show (P.subst θ).bn ++ (Q.subst θ).bn = P.bn ++ Q.bn
    rw [bn_subst P θ, bn_subst Q θ]
  | .newc c τ κ P, θ => by
    show c :: (P.subst θ).bn = c :: P.bn
    rw [bn_subst P θ]
  | .newf φ τ P, θ => by
    show φ :: (P.subst θ).bn = φ :: P.bn
    rw [bn_subst P θ]
  | .ex x _ P, θ => bn_subst P (θ.erase x)
  | .recvc _ x _ P, θ => bn_subst P (θ.erase x)
  | .on _ x _ P Q, θ => by
    show (P.subst (θ.erase x)).bn ++ (Q.subst θ).bn = P.bn ++ Q.bn
    rw [bn_subst P (θ.erase x), bn_subst Q θ]
  | .newce c cp cm τ κ P, θ => by
    show c :: cp :: cm :: (P.subst θ).bn = c :: cp :: cm :: P.bn
    rw [bn_subst P θ]

theorem seq_subst : ∀ (P : Proc) (θ : Subst), P.Seq → (P.subst θ).Seq
  | .nil, _, _ => trivial
  | .act a P, θ, h => seq_subst P (θ.under a) h
  | .ite _ _ P Q, θ, h =>
    have h' : P.Seq ∧ Q.Seq := h
    show (P.subst θ).Seq ∧ (Q.subst θ).Seq from ⟨seq_subst P θ h'.1, seq_subst Q θ h'.2⟩
  | .par _ _, _, h => False.elim h
  | .newc _ _ _ P, θ, h => seq_subst P θ h
  | .newf _ _ P, θ, h => seq_subst P θ h
  | .ex x _ P, θ, h => seq_subst P (θ.erase x) h
  | .recvc _ x _ P, θ, h => seq_subst P (θ.erase x) h
  | .on _ x _ P Q, θ, h =>
    have h' : P.Seq ∧ Q.Seq := h
    show (P.subst (θ.erase x)).Seq ∧ (Q.subst θ).Seq from
      ⟨seq_subst P (θ.erase x) h'.1, seq_subst Q θ h'.2⟩
  | .newce _ _ _ _ _ P, θ, h => seq_subst P θ h

theorem bv_csubst : ∀ (P : Proc) (ρ : CapSubst), (P.csubst ρ).bv = P.bv
  | .nil, _ => rfl
  | .act a P, ρ => by
    show (Proc.act (a.csubst ρ) (P.csubst ρ)).bv = (Proc.act a P).bv
    rw [bv_act, bv_act, Action.bvL_csubst, bv_csubst P ρ]
  | .ite p ū P Q, ρ => by
    show (P.csubst ρ).bv ++ (Q.csubst ρ).bv = P.bv ++ Q.bv
    rw [bv_csubst P ρ, bv_csubst Q ρ]
  | .par P Q, ρ => by
    show (P.csubst ρ).bv ++ (Q.csubst ρ).bv = P.bv ++ Q.bv
    rw [bv_csubst P ρ, bv_csubst Q ρ]
  | .newc _ _ _ P, ρ => bv_csubst P ρ
  | .newf _ _ P, ρ => bv_csubst P ρ
  | .ex x τ P, ρ => by
    show x :: (P.csubst ρ).bv = x :: P.bv
    rw [bv_csubst P ρ]
  | .recvc k x ys P, ρ => by
    show x :: (ys ++ (P.csubst (ρ.eraseL ys)).bv) = x :: (ys ++ P.bv)
    rw [bv_csubst P (ρ.eraseL ys)]
  | .on k x ys P Q, ρ => by
    show x :: (ys ++ ((P.csubst (ρ.eraseL ys)).bv ++ (Q.csubst ρ).bv)) = x :: (ys ++ (P.bv ++ Q.bv))
    rw [bv_csubst P (ρ.eraseL ys), bv_csubst Q ρ]
  | .newce _ _ _ _ _ P, ρ => bv_csubst P ρ

theorem bn_csubst : ∀ (P : Proc) (ρ : CapSubst), (P.csubst ρ).bn = P.bn
  | .nil, _ => rfl
  | .act _ P, ρ => bn_csubst P ρ
  | .ite p ū P Q, ρ => by
    show (P.csubst ρ).bn ++ (Q.csubst ρ).bn = P.bn ++ Q.bn
    rw [bn_csubst P ρ, bn_csubst Q ρ]
  | .par P Q, ρ => by
    show (P.csubst ρ).bn ++ (Q.csubst ρ).bn = P.bn ++ Q.bn
    rw [bn_csubst P ρ, bn_csubst Q ρ]
  | .newc c τ κ P, ρ => by
    show c :: (P.csubst ρ).bn = c :: P.bn
    rw [bn_csubst P ρ]
  | .newf φ τ P, ρ => by
    show φ :: (P.csubst ρ).bn = φ :: P.bn
    rw [bn_csubst P ρ]
  | .ex _ _ P, ρ => bn_csubst P ρ
  | .recvc _ _ ys P, ρ => bn_csubst P (ρ.eraseL ys)
  | .on _ _ ys P Q, ρ => by
    show (P.csubst (ρ.eraseL ys)).bn ++ (Q.csubst ρ).bn = P.bn ++ Q.bn
    rw [bn_csubst P (ρ.eraseL ys), bn_csubst Q ρ]
  | .newce c cp cm τ κ P, ρ => by
    show c :: cp :: cm :: (P.csubst ρ).bn = c :: cp :: cm :: P.bn
    rw [bn_csubst P ρ]

theorem seq_csubst : ∀ (P : Proc) (ρ : CapSubst), P.Seq → (P.csubst ρ).Seq
  | .nil, _, _ => trivial
  | .act _ P, ρ, h => seq_csubst P ρ h
  | .ite _ _ P Q, ρ, h =>
    have h' : P.Seq ∧ Q.Seq := h
    show (P.csubst ρ).Seq ∧ (Q.csubst ρ).Seq from ⟨seq_csubst P ρ h'.1, seq_csubst Q ρ h'.2⟩
  | .par _ _, _, h => False.elim h
  | .newc _ _ _ P, ρ, h => seq_csubst P ρ h
  | .newf _ _ P, ρ, h => seq_csubst P ρ h
  | .ex _ _ P, ρ, h => seq_csubst P ρ h
  | .recvc _ _ ys P, ρ, h => seq_csubst P (ρ.eraseL ys) h
  | .on _ _ ys P Q, ρ, h =>
    have h' : P.Seq ∧ Q.Seq := h
    show (P.csubst (ρ.eraseL ys)).Seq ∧ (Q.csubst ρ).Seq from
      ⟨seq_csubst P (ρ.eraseL ys) h'.1, seq_csubst Q ρ h'.2⟩
  | .newce _ _ _ _ _ P, ρ, h => seq_csubst P ρ h

end Proc

/-! ### Composition, with the exit contexts described by what they extend -/

/-- `Γl;Δl` is reached from `Γ;Δ` by marking variables ground and by binding
variables of `xs` and names of `cs`. -/
structure Reaches (Γ : Ctx) (Δ : NCtx) (xs : List Var) (cs : List Name) (Γl : Ctx)
    (Δl : NCtx) : Prop where
  le : Γ.Le Γl
  nle : Δ.Le Δl
  dom : ∀ x, Γl x ≠ none → Γ x ≠ none ∨ x ∈ xs
  ndom : ∀ c, Δl c ≠ none → Δ c ≠ none ∨ c ∈ cs

namespace Reaches

theorem refl (Γ : Ctx) (Δ : NCtx) (xs : List Var) (cs : List Name) : Reaches Γ Δ xs cs Γ Δ :=
  ⟨Ctx.Le.refl Γ, NCtx.Le.refl Δ, fun _ h => Or.inl h, fun _ h => Or.inl h⟩

theorem step {Γ Γ₁ Γl : Ctx} {Δ Δ₁ Δl : NCtx} {xs xs' : List Var} {cs cs' : List Name}
    (h : Reaches Γ₁ Δ₁ xs cs Γl Δl) (hΓ : Γ.Le Γ₁) (hΔ : Δ.Le Δ₁)
    (hdom : ∀ x, Γ₁ x ≠ none → Γ x ≠ none ∨ x ∈ xs')
    (hndom : ∀ c, Δ₁ c ≠ none → Δ c ≠ none ∨ c ∈ cs')
    (hxs : ∀ x, x ∈ xs → x ∈ xs') (hcs : ∀ c, c ∈ cs → c ∈ cs') :
    Reaches Γ Δ xs' cs' Γl Δl where
  le := hΓ.trans h.le
  nle := fun n σ hn => h.nle n σ (hΔ n σ hn)
  dom := fun x hx => (h.dom x hx).elim (hdom x) (fun hm => Or.inr (hxs x hm))
  ndom := fun c hc => (h.ndom c hc).elim (hndom c) (fun hm => Or.inr (hcs c hm))

/-- A step that keeps the domains: marking, or nothing. -/
theorem same {Γ Γ₁ Γl : Ctx} {Δ Δl : NCtx} {xs xs' : List Var} {cs cs' : List Name}
    (h : Reaches Γ₁ Δ xs cs Γl Δl) (hΓ : Γ.Le Γ₁) (hd : ∀ x, Γ x = none → Γ₁ x = none)
    (hxs : ∀ x, x ∈ xs → x ∈ xs') (hcs : ∀ c, c ∈ cs → c ∈ cs') :
    Reaches Γ Δ xs' cs' Γl Δl :=
  h.step hΓ (NCtx.Le.refl Δ) (fun x hx => Or.inl (fun e => hx (hd x e)))
    (fun _ hc => Or.inl hc) hxs hcs

/-- A step that binds the variable `x`. -/
theorem bind {Γ Γl : Ctx} {Δ Δl : NCtx} {x : Var} {τ : Ty} {m : Mode} {xs xs' : List Var}
    {cs cs' : List Name} (h : Reaches (Γ.ext x τ m) Δ xs cs Γl Δl) (hx : Γ x = none)
    (hmem : x ∈ xs') (hxs : ∀ y, y ∈ xs → y ∈ xs') (hcs : ∀ c, c ∈ cs → c ∈ cs') :
    Reaches Γ Δ xs' cs' Γl Δl :=
  h.step (Ctx.le_ext hx τ m) (NCtx.Le.refl Δ)
    (fun y hy => by
      by_cases hyx : y = x
      · rw [hyx]; exact Or.inr hmem
      · rw [Ctx.ext_other _ _ hyx] at hy; exact Or.inl hy)
    (fun _ hc => Or.inl hc) hxs hcs

/-- A step that binds the name `c`. -/
theorem name {Γ Γl : Ctx} {Δ Δl : NCtx} {c : Name} {σ : Ty} {xs xs' : List Var}
    {cs cs' : List Name} (h : Reaches Γ (Δ.ext c σ) xs cs Γl Δl) (hc : Δ c = none)
    (hmem : c ∈ cs') (hxs : ∀ y, y ∈ xs → y ∈ xs') (hcs : ∀ c', c' ∈ cs → c' ∈ cs') :
    Reaches Γ Δ xs' cs' Γl Δl :=
  h.step (Ctx.Le.refl Γ) (NCtx.le_ext hc σ) (fun _ hy => Or.inl hy)
    (fun c' hc' => by
      by_cases hcc : c' = c
      · rw [hcc]; exact Or.inr hmem
      · rw [NCtx.ext_other _ hcc] at hc'; exact Or.inl hc')
    hxs hcs

end Reaches

section ComposeReach

variable {D : Decls} {O OP : VSet} {Γ : Ctx} {Δ : NCtx} {PiB PiP : PCtx} {B P : Proc}

/-- Lemma 2(ii) in the form that Lemma 4(iv) uses: the continuation is typed
at every pair of contexts that the body can reach, and may assume there that
the obligation of the body is ground. -/
theorem lemma2_ii_reach (hB : Typed D O Γ Δ PiB B) :
    ∀ {Pi : PCtx}, B.Seq → Pi.Split PiB PiP →
      (∀ x, x ∈ B.bv → PiP (.pvar x) = none) →
      (∀ φ, φ ∈ B.bn → PiP (.fut φ) = none) →
      (∀ Γl Δl, Reaches Γ Δ B.bv B.bn Γl Δl → (∀ x, O x → Γl.isG x = true) →
        Typed D OP Γl Δl PiP P) →
      Typed D OP Γ Δ Pi (B ▹ P) := by
  induction hB with
  | nil ho hpi =>
    intro Pi _ hsplit _ _ hexit
    rw [hsplit.eq_of_left_empty hpi]
    exact hexit _ _ (Reaches.refl _ _ _ _) ho
  | send hk gk ht gt _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    exact .send hk gk ht gt
      (ih hseq hsplit (fun x hx => hbv x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc))
        (fun Γl Δl hr hg => hexit Γl Δl
          (hr.same (Ctx.Le.refl _) (fun _ e => e) (fun _ h => Proc.mem_bv_act h)
            (fun _ h => Proc.mem_bn_act h)) hg))
  | @recv Γ Δ PiB k x τ B hk gk hx hpi hτm _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    have hpi' : Pi (.pvar x) = none := hsplit.eq_none hpi (hbv x Proc.mem_bv_recv)
    exact .recv hk gk hx hpi' hτm
      (ih hseq hsplit (fun y hy => hbv y (Proc.mem_bv_act hy))
        (fun c hc => hbn c (Proc.mem_bn_act hc))
        (fun Γl Δl hr hg => hexit Γl Δl
          (hr.bind hx Proc.mem_bv_recv (fun _ h => Proc.mem_bv_act h)
            (fun _ h => Proc.mem_bn_act h)) hg))
  | unify h₁ h₂ _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    exact .unify h₁ h₂
      (ih hseq hsplit (fun x hx => hbv x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc))
        (fun Γl Δl hr hg => hexit Γl Δl
          (hr.same (Ctx.le_markEq _ _ _) (fun _ e => Ctx.markEq_eq_none.mpr e)
            (fun _ h => Proc.mem_bv_act h) (fun _ h => Proc.mem_bn_act h)) hg))
  | @bind Γ Δ PiB w t τ B hw ht gt _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    have hw' := hsplit.left_some hw
    exact .bind hw'.1 ht gt
      (ih hseq (hsplit.erase_left hw'.2) (fun x hx => hbv x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc))
        (fun Γl Δl hr hg => hexit Γl Δl
          (hr.same (Ctx.Le.refl _) (fun _ e => e) (fun _ h => Proc.mem_bv_act h)
            (fun _ h => Proc.mem_bn_act h)) hg))
  | @wait Γ Δ PiB k x τ B hk gk hx hpi _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    have hpi' : Pi (.pvar x) = none := hsplit.eq_none hpi (hbv x Proc.mem_bv_wait)
    exact .wait hk gk hx hpi'
      (ih hseq hsplit (fun y hy => hbv y (Proc.mem_bv_act hy))
        (fun c hc => hbn c (Proc.mem_bn_act hc))
        (fun Γl Δl hr hg => hexit Γl Δl
          (hr.bind hx Proc.mem_bv_wait (fun _ h => Proc.mem_bv_act h)
            (fun _ h => Proc.mem_bn_act h)) hg))
  | @call Γ Δ PiB q sig es B hs ha hnd hcaps _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    have hcaps' : ∀ w τ, (w, τ) ∈ pCaps sig es → Pi w = some τ :=
      fun w τ hw => (hsplit.left_some (hcaps w τ hw)).1
    have hfree : ∀ w, w ∈ (pCaps sig es).map Prod.fst → PiP w = none := by
      intro w hw
      obtain ⟨p, hp, hpw⟩ := List.mem_map.mp hw
      have hp' : PiB p.1 = some p.2 := hcaps p.1 p.2 hp
      rw [← hpw]
      exact (hsplit.left_some hp').2
    exact .call hs ha hnd hcaps'
      (ih hseq (hsplit.eraseL_left hfree) (fun x hx => hbv x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc))
        (fun Γl Δl hr hg => hexit Γl Δl
          (hr.same (Ctx.le_mark _ _) (fun _ e => Ctx.mark_eq_none.mpr e)
            (fun _ h => Proc.mem_bv_act h) (fun _ h => Proc.mem_bn_act h)) hg))
  | @spawn Γ Δ PiB q sig es B hs hai ha hnd hcaps _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    have hcaps' : ∀ w τ, (w, τ) ∈ pCaps sig es → Pi w = some τ :=
      fun w τ hw => (hsplit.left_some (hcaps w τ hw)).1
    have hfree : ∀ w, w ∈ (pCaps sig es).map Prod.fst → PiP w = none := by
      intro w hw
      obtain ⟨p, hp, hpw⟩ := List.mem_map.mp hw
      have hp' : PiB p.1 = some p.2 := hcaps p.1 p.2 hp
      rw [← hpw]
      exact (hsplit.left_some hp').2
    exact .spawn hs hai ha hnd hcaps'
      (ih hseq (hsplit.eraseL_left hfree) (fun x hx => hbv x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc))
        (fun Γl Δl hr hg => hexit Γl Δl
          (hr.same (Ctx.Le.refl _) (fun _ e => e) (fun _ h => Proc.mem_bv_act h)
            (fun _ h => Proc.mem_bn_act h)) hg))
  | once hq _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    exact .once hq
      (ih hseq hsplit (fun x hx => hbv x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc))
        (fun Γl Δl hr hg => hexit Γl Δl
          (hr.same hq.le (fun _ e => hq.eq_none.mpr e) (fun _ h => Proc.mem_bv_act h)
            (fun _ h => Proc.mem_bn_act h)) hg))
  | @ite Γ Γ₁ Δ PiB p ū B₁ B₂ hq _ _ ih₁ ih₂ =>
    intro Pi hseq hsplit hbv hbn hexit
    have hseq' : B₁.Seq ∧ B₂.Seq := hseq
    exact .ite hq
      (ih₁ hseq'.1 hsplit (fun x hx => hbv x (Proc.mem_bv_ite_left hx))
        (fun c hc => hbn c (Proc.mem_bn_ite_left hc))
        (fun Γl Δl hr hg => hexit Γl Δl
          (hr.same hq.le (fun _ e => hq.eq_none.mpr e) (fun _ h => Proc.mem_bv_ite_left h)
            (fun _ h => Proc.mem_bn_ite_left h)) hg))
      (ih₂ hseq'.2 hsplit (fun x hx => hbv x (Proc.mem_bv_ite_right hx))
        (fun c hc => hbn c (Proc.mem_bn_ite_right hc))
        (fun Γl Δl hr hg => hexit Γl Δl
          (hr.same (Ctx.Le.refl _) (fun _ e => e) (fun _ h => Proc.mem_bv_ite_right h)
            (fun _ h => Proc.mem_bn_ite_right h)) hg))
  | all hq ht gt hd hnf hgpu _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    exact .all hq ht gt hd hnf hgpu
      (ih hseq hsplit (fun x hx => hbv x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc))
        (fun Γl Δl hr hg => hexit Γl Δl
          (hr.same (Ctx.le_mark _ _) (fun _ e => Ctx.mark_eq_none.mpr e)
            (fun _ h => Proc.mem_bv_act h) (fun _ h => Proc.mem_bn_act h)) hg))
  | par _ _ _ _ _ =>
    intro Pi hseq
    exact False.elim hseq
  | @newc Γ Δ PiB c τ κ B hc _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    exact .newc hc
      (ih hseq hsplit (fun x hx => hbv x (Proc.mem_bv_newc hx))
        (fun c' hc' => hbn c' (Proc.mem_bn_newc hc'))
        (fun Γl Δl hr hg => hexit Γl Δl
          (hr.name hc Proc.mem_bn_newc_self (fun _ h => Proc.mem_bv_newc h)
            (fun _ h => Proc.mem_bn_newc h)) hg))
  | @newf Γ Δ PiB φ τ B hφ hpi _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    have hφP : PiP (.fut φ) = none := hbn φ Proc.mem_bn_newf_self
    have hpi' : Pi (.fut φ) = none := hsplit.eq_none hpi hφP
    exact .newf hφ hpi'
      (ih hseq (hsplit.ins_left hφP τ) (fun x hx => hbv x (Proc.mem_bv_newf hx))
        (fun c' hc' => hbn c' (Proc.mem_bn_newf hc'))
        (fun Γl Δl hr hg => hexit Γl Δl
          (hr.name hφ Proc.mem_bn_newf_self (fun _ h => Proc.mem_bv_newf h)
            (fun _ h => Proc.mem_bn_newf h)) hg))
  | @ex Γ Δ PiB x τ B hx hpi _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    have hpi' : Pi (.pvar x) = none := hsplit.eq_none hpi (hbv x Proc.mem_bv_ex_self)
    exact .ex hx hpi'
      (ih hseq hsplit (fun y hy => hbv y (Proc.mem_bv_ex hy))
        (fun c hc => hbn c (Proc.mem_bn_ex hc))
        (fun Γl Δl hr hg => hexit Γl Δl
          (hr.bind hx Proc.mem_bv_ex_self (fun _ h => Proc.mem_bv_ex h)
            (fun _ h => Proc.mem_bn_ex h)) hg))
  | @sendc Γ Δ PiB k t τ σs ws B hk gk ht gt hnd hlen hcaps _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    have hcaps' : ∀ w σ, (w, σ) ∈ ws.zip σs → Pi w = some σ :=
      fun w σ hw => (hsplit.left_some (hcaps w σ hw)).1
    have hfree : ∀ w, w ∈ ws → PiP w = none := by
      intro w hw
      obtain ⟨σ, hσ⟩ := List.exists_mem_zip_left hw hlen
      exact (hsplit.left_some (hcaps w σ hσ)).2
    exact .sendc hk gk ht gt hnd hlen hcaps'
      (ih hseq (hsplit.eraseL_left hfree) (fun x hx => hbv x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc))
        (fun Γl Δl hr hg => hexit Γl Δl
          (hr.same (Ctx.Le.refl _) (fun _ e => e) (fun _ h => Proc.mem_bv_act h)
            (fun _ h => Proc.mem_bn_act h)) hg))
  | @recvc Γ Δ PiB k x ys τ σs B hk gk hx hpi hys hnd hlen hτm _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    have hpi' : Pi (.pvar x) = none := hsplit.eq_none hpi (hbv x List.mem_cons_self)
    have hys' : ∀ y, y ∈ ys → Γ y = none ∧ Pi (.pvar y) = none := fun y hy =>
      ⟨(hys y hy).1, hsplit.eq_none (hys y hy).2
        (hbv y (List.mem_cons_of_mem _ (List.mem_append_left _ hy)))⟩
    have hL : ∀ p, p ∈ (ys.map Cap.pvar).zip σs → PiP p.1 = none := by
      intro p hp
      obtain ⟨y, hy, e⟩ := List.mem_map.mp (List.of_mem_zip hp).1
      rw [← e]
      exact hbv y (List.mem_cons_of_mem _ (List.mem_append_left _ hy))
    exact .recvc hk gk hx hpi' hys' hnd hlen hτm
      (ih hseq (hsplit.insL_left hL)
        (fun y hy => hbv y (List.mem_cons_of_mem _ (List.mem_append_right _ hy)))
        (fun c hc => hbn c hc)
        (fun Γl Δl hr hg => hexit Γl Δl
          (hr.bind hx List.mem_cons_self
            (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)) (fun _ h => h)) hg))
  | @on Γ Δ PiB k x ys τ σs B₁ B₂ hk gk hx hpi hys hnd hlen hτm _ _ ih₁ ih₂ =>
    intro Pi hseq hsplit hbv hbn hexit
    have hseq' : B₁.Seq ∧ B₂.Seq := hseq
    have hpi' : Pi (.pvar x) = none := hsplit.eq_none hpi (hbv x List.mem_cons_self)
    have hys' : ∀ y, y ∈ ys → Γ y = none ∧ Pi (.pvar y) = none := fun y hy =>
      ⟨(hys y hy).1, hsplit.eq_none (hys y hy).2
        (hbv y (List.mem_cons_of_mem _ (List.mem_append_left _ hy)))⟩
    have hL : ∀ p, p ∈ (ys.map Cap.pvar).zip σs → PiP p.1 = none := by
      intro p hp
      obtain ⟨y, hy, e⟩ := List.mem_map.mp (List.of_mem_zip hp).1
      rw [← e]
      exact hbv y (List.mem_cons_of_mem _ (List.mem_append_left _ hy))
    exact .on hk gk hx hpi' hys' hnd hlen hτm
      (ih₁ hseq'.1 (hsplit.insL_left hL)
        (fun y hy => hbv y (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_append_left _ hy))))
        (fun c hc => hbn c (List.mem_append_left _ hc))
        (fun Γl Δl hr hg => hexit Γl Δl
          (hr.bind hx List.mem_cons_self
            (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ h)))
            (fun _ h => List.mem_append_left _ h)) hg))
      (ih₂ hseq'.2 hsplit
        (fun y hy => hbv y (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_append_right _ hy))))
        (fun c hc => hbn c (List.mem_append_right _ hc))
        (fun Γl Δl hr hg => hexit Γl Δl
          (hr.same (Ctx.Le.refl _) (fun _ e => e)
            (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ h)))
            (fun _ h => List.mem_append_right _ h)) hg))
  | @group Γ Δ PiB w q sig es B hs hai ha hnd hcaps hw hpw _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    have hcaps' : ∀ w' τ, (w', τ) ∈ pCaps sig es → Pi w' = some τ :=
      fun w' τ hw' => (hsplit.left_some (hcaps w' τ hw')).1
    have hfree : ∀ w', w' ∈ w :: (pCaps sig es).map Prod.fst → PiP w' = none := by
      intro w' hw'
      rcases List.mem_cons.mp hw' with e | hw'
      · rw [e]; exact (hsplit.left_some hpw).2
      · obtain ⟨p, hp, hpw'⟩ := List.mem_map.mp hw'
        rw [← hpw']
        exact (hsplit.left_some (hcaps p.1 p.2 hp)).2
    exact .group hs hai ha hnd hcaps' hw (hsplit.left_some hpw).1
      (ih hseq (hsplit.eraseL_left hfree) (fun x hx => hbv x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc))
        (fun Γl Δl hr hg => hexit Γl Δl
          (hr.same (Ctx.Le.refl _) (fun _ e => e) (fun _ h => Proc.mem_bv_act h)
            (fun _ h => Proc.mem_bn_act h)) hg))
  | @newce Γ Δ PiB c cp cm μ κ B hc hcp hcm h₁ h₂ h₃ _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    have hcp' : (Δ.ext c (.ch μ)) cp = none := by rw [NCtx.ext_other _ (Ne.symm h₁)]; exact hcp
    have hcm' : ((Δ.ext c (.ch μ)).ext cp (.snd μ)) cm = none := by
      rw [NCtx.ext_other _ (Ne.symm h₃), NCtx.ext_other _ (Ne.symm h₂)]; exact hcm
    have m₁ : c ∈ (Proc.newce c cp cm μ κ B).bn := List.mem_cons_self
    have m₂ : cp ∈ (Proc.newce c cp cm μ κ B).bn := List.mem_cons_of_mem _ List.mem_cons_self
    have m₃ : cm ∈ (Proc.newce c cp cm μ κ B).bn :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have mB : ∀ c', c' ∈ B.bn → c' ∈ (Proc.newce c cp cm μ κ B).bn := fun c' h =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    exact .newce hc hcp hcm h₁ h₂ h₃
      (ih hseq hsplit (fun x hx => hbv x hx) (fun c' hc' => hbn c' (mB c' hc'))
        (fun Γl Δl hr hg => hexit Γl Δl
          (((hr.name hcm' m₃ (fun _ h => h) mB).name hcp' m₂ (fun _ h => h) (fun _ h => h)).name
            hc m₁ (fun _ h => h) (fun _ h => h)) hg))

end ComposeReach

/-! ### Substitutions that do not reach a process

A value substitution whose domain is apart from the context of a typed
process is the identity on it, and so is a capability substitution apart from
its linear context. At a call the continuation is such a process: the
parameters of the clause variant are fresh for the caller. -/

theorem HasTy.subst_id {D : Decls} {Δ : NCtx} {Γ : Ctx} {t : Term} {τ : Ty} {θ : Subst}
    (h : HasTy D Δ Γ t τ) (hθ : ∀ x, Γ x ≠ none → θ x = none) : t.subst θ = t :=
  Term.subst_eq_self (fun x hx => hθ x (h.vars_dom x hx))

section SubstId

variable {D : Decls} {Δ : NCtx} {Γ : Ctx} {θ : Subst}

theorem QArgs.subst_id {sig : List (IO × Ty)} {ū : List Term} (h : QArgs D Δ Γ sig ū)
    (hθ : ∀ x, Γ x ≠ none → θ x = none) : Term.substL θ ū = ū := by
  induction h with
  | nil => rfl
  | @cons m τ sig u ū ht _ _ ih =>
    show u.subst θ :: Term.substL θ ū = u :: ū
    rw [ht.subst_id hθ, ih]

theorem Query.subst_id {p : PredSym} {ū : List Term} {Γ₁ : Ctx} (h : Query D Δ Γ p ū Γ₁)
    (hθ : ∀ x, Γ x ≠ none → θ x = none) : Term.substL θ ū = ū := by
  obtain ⟨sig, _, ha, _⟩ := h
  exact ha.subst_id hθ

theorem PArgs.subst_id {sig : List ParamTy} {es : List Actual} (h : PArgs D Δ Γ sig es)
    (hθ : ∀ x, Γ x ≠ none → θ x = none) : es.map (Actual.subst θ) = es := by
  induction h with
  | nil => rfl
  | @val m τ sig t es ht _ _ ih =>
    show Actual.tm (t.subst θ) :: es.map (Actual.subst θ) = Actual.tm t :: es
    rw [ht.subst_id hθ, ih]
  | @prom τ sig w es _ ih =>
    show Actual.cap w :: es.map (Actual.subst θ) = Actual.cap w :: es
    rw [ih]

end SubstId

/-- The domain of `θ` under a binder is inside the domain of `θ`. -/
theorem Subst.erase_dom_sub {θ : Subst} {y x : Var} (h : (θ.erase y) x ≠ none) :
    θ x ≠ none := by
  intro e
  apply h
  by_cases hxy : x = y
  · rw [hxy]
    simp [Subst.erase]
  · simp [Subst.erase, hxy, e]

theorem Subst.under_dom_sub {θ : Subst} (a : Action) {x : Var} (h : (θ.under a) x ≠ none) :
    θ x ≠ none := by
  cases a with
  | send k t => exact h
  | recv k y =>
    have h' : (θ.erase y) x ≠ none := h
    exact Subst.erase_dom_sub h'
  | unify t₁ t₂ => exact h
  | bind w t => exact h
  | wait k y =>
    have h' : (θ.erase y) x ≠ none := h
    exact Subst.erase_dom_sub h'
  | call q es => exact h
  | spawn q es => exact h
  | once p ū => exact h
  | all kd d t p ū => exact h
  | sendc k t ws => exact h
  | group w q es => exact h

/-- A substitution apart from `Γ` stays apart under a binder. -/
theorem Subst.erase_apart_ext {θ : Subst} {Γ : Ctx} {x : Var} {τ : Ty} {m : Mode}
    (hθ : ∀ y, Γ y ≠ none → θ y = none) :
    ∀ y, (Γ.ext x τ m) y ≠ none → (θ.erase x) y = none := by
  intro y hy
  by_cases hyx : y = x
  · rw [hyx]
    simp [Subst.erase]
  · rw [Ctx.ext_other _ _ hyx] at hy
    simp [Subst.erase, hyx, hθ y hy]

theorem Subst.app_upd_self (θ : Subst) (x : Var) (t : Term) : (θ.upd x t).app x = t :=
  Subst.app_of_some (Subst.upd_same θ x t)

theorem Subst.app_upd_ne {θ : Subst} {x y : Var} (t : Term) (h : y ≠ x) :
    (θ.upd x t).app y = θ.app y := by
  unfold Subst.app
  rw [Subst.upd_other t h]

section ProcId

variable {D : Decls} {O : VSet} {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {P : Proc}

/-- A typed process mentions only variables of its context: a substitution
whose domain is apart from `Γ` does not change it. -/
theorem Typed.subst_id (h : Typed D O Γ Δ Pi P) :
    ∀ {θ : Subst}, (∀ x, Γ x ≠ none → θ x = none) → P.subst θ = P := by
  induction h with
  | nil _ _ =>
    intro θ _
    rfl
  | @send Γ Δ Pi k t τ P hk _ ht _ _ ih =>
    intro θ hθ
    show Proc.act (.send (k.subst θ) (t.subst θ)) (P.subst θ) = Proc.act (.send k t) P
    rw [hk.subst_id hθ, ht.subst_id hθ, ih hθ]
  | @recv Γ Δ Pi k x τ P hk _ _ _ _ _ ih =>
    intro θ hθ
    show Proc.act (.recv (k.subst θ) x) (P.subst (θ.erase x)) = Proc.act (.recv k x) P
    rw [hk.subst_id hθ, ih (θ := θ.erase x) (Subst.erase_apart_ext hθ)]
  | @unify Γ Δ Pi t₁ t₂ τ P h₁ h₂ _ ih =>
    intro θ hθ
    show Proc.act (.unify (t₁.subst θ) (t₂.subst θ)) (P.subst θ) =
      Proc.act (.unify t₁ t₂) P
    rw [h₁.subst_id hθ, h₂.subst_id hθ,
      ih (θ := θ) (fun x hx => hθ x (fun e => hx (Ctx.markEq_eq_none.mpr e)))]
  | @bind Γ Δ Pi w t τ P _ ht _ _ ih =>
    intro θ hθ
    show Proc.act (.bind w (t.subst θ)) (P.subst θ) = Proc.act (.bind w t) P
    rw [ht.subst_id hθ, ih hθ]
  | @wait Γ Δ Pi k x τ P hk _ _ _ _ ih =>
    intro θ hθ
    show Proc.act (.wait (k.subst θ) x) (P.subst (θ.erase x)) = Proc.act (.wait k x) P
    rw [hk.subst_id hθ, ih (θ := θ.erase x) (Subst.erase_apart_ext hθ)]
  | @call Γ Δ Pi q sig es P _ ha _ _ _ ih =>
    intro θ hθ
    show Proc.act (.call q (es.map (Actual.subst θ))) (P.subst θ) = Proc.act (.call q es) P
    rw [ha.subst_id hθ,
      ih (θ := θ) (fun x hx => hθ x (fun e => hx (Ctx.mark_eq_none.mpr e)))]
  | @spawn Γ Δ Pi q sig es P _ _ ha _ _ _ ih =>
    intro θ hθ
    show Proc.act (.spawn q (es.map (Actual.subst θ))) (P.subst θ) =
      Proc.act (.spawn q es) P
    rw [ha.subst_id hθ, ih hθ]
  | @once Γ Γ₁ Δ Pi p ū P hq _ ih =>
    intro θ hθ
    show Proc.act (.once p (Term.substL θ ū)) (P.subst θ) = Proc.act (.once p ū) P
    rw [hq.subst_id hθ, ih (θ := θ) (fun x hx => hθ x (fun e => hx (hq.eq_none.mpr e)))]
  | @ite Γ Γ₁ Δ Pi p ū P₁ P₂ hq _ _ ih₁ ih₂ =>
    intro θ hθ
    show Proc.ite p (Term.substL θ ū) (P₁.subst θ) (P₂.subst θ) = Proc.ite p ū P₁ P₂
    rw [hq.subst_id hθ,
      ih₁ (θ := θ) (fun x hx => hθ x (fun e => hx (hq.eq_none.mpr e))), ih₂ hθ]
  | @all Γ Γ₁ Δ Pi kd d t τ p ū P hq ht _ hd _ _ _ ih =>
    intro θ hθ
    have hθ₁ : ∀ x, Γ₁ x ≠ none → θ x = none :=
      fun x hx => hθ x (fun e => hx (hq.eq_none.mpr e))
    show Proc.act (.all kd (d.subst θ) (t.subst θ) p (Term.substL θ ū)) (P.subst θ) =
      Proc.act (.all kd d t p ū) P
    rw [hd.subst_id hθ, ht.subst_id hθ₁, hq.subst_id hθ,
      ih (θ := θ) (fun x hx => hθ x (fun e => hx (Ctx.mark_eq_none.mpr e)))]
  | @par Γ Δ Pi Pi₁ Pi₂ P Q _ _ _ ih₁ ih₂ =>
    intro θ hθ
    show Proc.par (P.subst θ) (Q.subst θ) = Proc.par P Q
    rw [ih₁ hθ, ih₂ hθ]
  | @newc Γ Δ Pi c τ κ P _ _ ih =>
    intro θ hθ
    show Proc.newc c τ κ (P.subst θ) = Proc.newc c τ κ P
    rw [ih hθ]
  | @newf Γ Δ Pi φ τ P _ _ _ ih =>
    intro θ hθ
    show Proc.newf φ τ (P.subst θ) = Proc.newf φ τ P
    rw [ih hθ]
  | @ex Γ Δ Pi x τ P _ _ _ ih =>
    intro θ hθ
    show Proc.ex x τ (P.subst (θ.erase x)) = Proc.ex x τ P
    rw [ih (θ := θ.erase x) (Subst.erase_apart_ext hθ)]
  | @sendc Γ Δ Pi k t τ σs ws P hk _ ht _ _ _ _ _ ih =>
    intro θ hθ
    show Proc.act (.sendc (k.subst θ) (t.subst θ) ws) (P.subst θ) = Proc.act (.sendc k t ws) P
    have ek : k.subst θ = k := hk.elim (·.subst_id hθ) (·.subst_id hθ)
    rw [ek, ht.subst_id hθ, ih hθ]
  | @recvc Γ Δ Pi k x ys τ σs P hk _ _ _ _ _ _ _ _ ih =>
    intro θ hθ
    show Proc.recvc (k.subst θ) x ys (P.subst (θ.erase x)) = Proc.recvc k x ys P
    have ek : k.subst θ = k := hk.elim (·.subst_id hθ) (·.subst_id hθ)
    rw [ek, ih (θ := θ.erase x) (Subst.erase_apart_ext hθ)]
  | @on Γ Δ Pi k x ys τ σs P Q hk _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    intro θ hθ
    show Proc.on (k.subst θ) x ys (P.subst (θ.erase x)) (Q.subst θ) = Proc.on k x ys P Q
    have ek : k.subst θ = k := hk.elim (·.subst_id hθ) (·.subst_id hθ)
    rw [ek, ih₁ (θ := θ.erase x) (Subst.erase_apart_ext hθ), ih₂ hθ]
  | @group Γ Δ Pi w q sig es P _ _ ha _ _ _ _ _ ih =>
    intro θ hθ
    show Proc.act (.group w q (es.map (Actual.subst θ))) (P.subst θ) =
      Proc.act (.group w q es) P
    rw [ha.subst_id hθ, ih hθ]
  | @newce Γ Δ Pi c cp cm μ κ P _ _ _ _ _ _ _ ih =>
    intro θ hθ
    show Proc.newce c cp cm μ κ (P.subst θ) = Proc.newce c cp cm μ κ P
    rw [ih hθ]

end ProcId

/-! ### Capability substitutions that do not reach a process -/

theorem Cap.csubst_id {ρ : CapSubst} {w : Cap} (h : ∀ y, w = Cap.pvar y → ρ y = none) :
    w.csubst ρ = w := by
  cases w with
  | fut φ => rfl
  | pvar y =>
    have e : ρ y = none := h y rfl
    simp [Cap.csubst, e]

/-- `w` is left alone by `ρ`: as `Cap.csubst_id` needs it. -/
def Cap.pvar_mem_ok (ρ : CapSubst) (w : Cap) : Prop := ∀ y, w = Cap.pvar y → ρ y = none

theorem Actual.map_csubst_id {ρ : CapSubst} : ∀ {es : List Actual},
    (∀ y, Cap.pvar y ∈ Actual.caps es → ρ y = none) → es.map (Actual.csubst ρ) = es
  | [], _ => rfl
  | .tm t :: es, h => by
    have hes : es.map (Actual.csubst ρ) = es := Actual.map_csubst_id (es := es) h
    show Actual.tm t :: es.map (Actual.csubst ρ) = Actual.tm t :: es
    rw [hes]
  | .cap w :: es, h => by
    have hw : w.csubst ρ = w := by
      apply Cap.csubst_id
      intro y e
      apply h y
      show Cap.pvar y ∈ w :: Actual.caps es
      rw [e]
      exact List.mem_cons.mpr (Or.inl rfl)
    have hes : es.map (Actual.csubst ρ) = es :=
      Actual.map_csubst_id (es := es) (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))
    show Actual.cap (w.csubst ρ) :: es.map (Actual.csubst ρ) = Actual.cap w :: es
    rw [hw, hes]

theorem Action.csubst_id {ρ : CapSubst} {a : Action}
    (h : ∀ y, Cap.pvar y ∈ a.caps → ρ y = none) : a.csubst ρ = a := by
  cases a with
  | send k t => rfl
  | recv k x => rfl
  | unify t₁ t₂ => rfl
  | bind w t =>
    have hw : w.csubst ρ = w := by
      apply Cap.csubst_id
      intro y e
      apply h y
      show Cap.pvar y ∈ [w]
      rw [e]
      exact List.mem_cons.mpr (Or.inl rfl)
    show Action.bind (w.csubst ρ) t = Action.bind w t
    rw [hw]
  | wait k x => rfl
  | call q es =>
    have hes : es.map (Actual.csubst ρ) = es := Actual.map_csubst_id (es := es) h
    show Action.call q (es.map (Actual.csubst ρ)) = Action.call q es
    rw [hes]
  | spawn q es =>
    have hes : es.map (Actual.csubst ρ) = es := Actual.map_csubst_id (es := es) h
    show Action.spawn q (es.map (Actual.csubst ρ)) = Action.spawn q es
    rw [hes]
  | once p ū => rfl
  | all kd d t p ū => rfl
  | sendc k t ws =>
    have hws : ∀ l : List Cap, (∀ w, w ∈ l → Cap.pvar_mem_ok ρ w) → l.map (Cap.csubst ρ) = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons w l ih =>
        show w.csubst ρ :: l.map (Cap.csubst ρ) = w :: l
        rw [Cap.csubst_id (hl w List.mem_cons_self),
          ih (fun w' hw' => hl w' (List.mem_cons_of_mem _ hw'))]
    have hws := hws ws (fun w hw y e => h y (by rw [← e]; exact hw))
    show Action.sendc k t (ws.map (Cap.csubst ρ)) = Action.sendc k t ws
    rw [hws]
  | group w q es =>
    have hw : w.csubst ρ = w :=
      Cap.csubst_id (fun y e => h y (by rw [← e]; exact List.mem_cons_self))
    have hes : es.map (Actual.csubst ρ) = es :=
      Actual.map_csubst_id (es := es) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    show Action.group (w.csubst ρ) q (es.map (Actual.csubst ρ)) = Action.group w q es
    rw [hw, hes]

theorem Proc.csubst_id {ρ : CapSubst} : ∀ (P : Proc),
    (∀ y, Cap.pvar y ∈ P.fcaps → ρ y = none) → P.csubst ρ = P
  | .nil, _ => rfl
  | .act a P, h => by
    have ha : a.csubst ρ = a :=
      Action.csubst_id (fun y hy => h y (Proc.mem_fcaps_act.mpr (Or.inl hy)))
    have hP : P.csubst ρ = P :=
      Proc.csubst_id P (fun y hy => h y (Proc.mem_fcaps_act.mpr (Or.inr hy)))
    show Proc.act (a.csubst ρ) (P.csubst ρ) = Proc.act a P
    rw [ha, hP]
  | .ite p ū P Q, h => by
    have hP : P.csubst ρ = P :=
      Proc.csubst_id P (fun y hy => h y (Proc.mem_fcaps_ite.mpr (Or.inl hy)))
    have hQ : Q.csubst ρ = Q :=
      Proc.csubst_id Q (fun y hy => h y (Proc.mem_fcaps_ite.mpr (Or.inr hy)))
    show Proc.ite p ū (P.csubst ρ) (Q.csubst ρ) = Proc.ite p ū P Q
    rw [hP, hQ]
  | .par P Q, h => by
    have hP : P.csubst ρ = P :=
      Proc.csubst_id P (fun y hy => h y (Proc.mem_fcaps_par.mpr (Or.inl hy)))
    have hQ : Q.csubst ρ = Q :=
      Proc.csubst_id Q (fun y hy => h y (Proc.mem_fcaps_par.mpr (Or.inr hy)))
    show Proc.par (P.csubst ρ) (Q.csubst ρ) = Proc.par P Q
    rw [hP, hQ]
  | .newc c τ κ P, h => by
    have hP : P.csubst ρ = P := Proc.csubst_id P h
    show Proc.newc c τ κ (P.csubst ρ) = Proc.newc c τ κ P
    rw [hP]
  | .newf φ τ P, h => by
    have hP : P.csubst ρ = P :=
      Proc.csubst_id P (fun y hy =>
        h y (Proc.mem_fcaps_newf.mpr ⟨hy, (fun e => by cases e)⟩))
    show Proc.newf φ τ (P.csubst ρ) = Proc.newf φ τ P
    rw [hP]
  | .ex x τ P, h => by
    have hP : P.csubst ρ = P := Proc.csubst_id P h
    show Proc.ex x τ (P.csubst ρ) = Proc.ex x τ P
    rw [hP]
  | .recvc k x ys P, h => by
    have hP : P.csubst (ρ.eraseL ys) = P := Proc.csubst_id P (fun y hy => by
      by_cases hy' : y ∈ ys
      · simp [CapSubst.eraseL, hy']
      · have hm : Cap.pvar y ∈ (Proc.recvc k x ys P).fcaps :=
          List.mem_filter.mpr ⟨hy, by simpa using hy'⟩
        simp [CapSubst.eraseL, hy', h y hm])
    show Proc.recvc k x ys (P.csubst (ρ.eraseL ys)) = Proc.recvc k x ys P
    rw [hP]
  | .on k x ys P Q, h => by
    have hP : P.csubst (ρ.eraseL ys) = P := Proc.csubst_id P (fun y hy => by
      by_cases hy' : y ∈ ys
      · simp [CapSubst.eraseL, hy']
      · have hm : Cap.pvar y ∈ (Proc.on k x ys P Q).fcaps :=
          List.mem_append_left _ (List.mem_filter.mpr ⟨hy, by simpa using hy'⟩)
        simp [CapSubst.eraseL, hy', h y hm])
    have hQ : Q.csubst ρ = Q :=
      Proc.csubst_id Q (fun y hy => h y (List.mem_append_right _ hy))
    show Proc.on k x ys (P.csubst (ρ.eraseL ys)) (Q.csubst ρ) = Proc.on k x ys P Q
    rw [hP, hQ]
  | .newce c cp cm τ κ P, h => by
    have hP : P.csubst ρ = P := Proc.csubst_id P h
    show Proc.newce c cp cm τ κ (P.csubst ρ) = Proc.newce c cp cm τ κ P
    rw [hP]

/-- A typed process mentions only capabilities of its linear context
(Lemma 2(iii)): a capability substitution apart from `Π` does not change it. -/
theorem Typed.csubst_id {D : Decls} {O : VSet} {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {P : Proc}
    (h : Typed D O Γ Δ Pi P) {ρ : CapSubst}
    (hρ : ∀ y, ρ y ≠ none → Pi (.pvar y) = none) : P.csubst ρ = P := by
  apply Proc.csubst_id
  intro y hy
  by_cases hr : ρ y = none
  · exact hr
  · exact absurd (hρ y hr) ((lemma2_iii h (.pvar y)).mp hy)

/-! ### `▹` and the two substitutions -/

/-- `(B ▹ P)θ = Bθ ▹ P` when no part of `θ` reaches `P`. Under the binders of
`B` the substitution loses part of its domain, differently on each path;
hence the hypothesis about every `θ'` below `θ`. -/
theorem Proc.thread_subst (P : Proc) : ∀ (B : Proc) (θ : Subst),
    (∀ θ' : Subst, (∀ x, θ' x ≠ none → θ x ≠ none) → P.subst θ' = P) →
    (B ▹ P).subst θ = (B.subst θ) ▹ P
  | .nil, θ, h => h θ (fun _ hx => hx)
  | .act a B, θ, h => by
    show Proc.act (a.subst θ) ((B ▹ P).subst (θ.under a)) =
      Proc.act (a.subst θ) ((B.subst (θ.under a)) ▹ P)
    rw [Proc.thread_subst P B (θ.under a)
      (fun θ' hθ' => h θ' (fun x hx => Subst.under_dom_sub a (hθ' x hx)))]
  | .ite p ū B₁ B₂, θ, h => by
    show Proc.ite p (Term.substL θ ū) ((B₁ ▹ P).subst θ) ((B₂ ▹ P).subst θ) =
      Proc.ite p (Term.substL θ ū) ((B₁.subst θ) ▹ P) ((B₂.subst θ) ▹ P)
    rw [Proc.thread_subst P B₁ θ h, Proc.thread_subst P B₂ θ h]
  | .par _ _, _, _ => rfl
  | .newc c τ κ B, θ, h => by
    show Proc.newc c τ κ ((B ▹ P).subst θ) = Proc.newc c τ κ ((B.subst θ) ▹ P)
    rw [Proc.thread_subst P B θ h]
  | .newf φ τ B, θ, h => by
    show Proc.newf φ τ ((B ▹ P).subst θ) = Proc.newf φ τ ((B.subst θ) ▹ P)
    rw [Proc.thread_subst P B θ h]
  | .ex x τ B, θ, h => by
    show Proc.ex x τ ((B ▹ P).subst (θ.erase x)) =
      Proc.ex x τ ((B.subst (θ.erase x)) ▹ P)
    rw [Proc.thread_subst P B (θ.erase x)
      (fun θ' hθ' => h θ' (fun y hy => Subst.erase_dom_sub (hθ' y hy)))]
  | .recvc k x ys B, θ, h => by
    show Proc.recvc (k.subst θ) x ys ((B ▹ P).subst (θ.erase x)) =
      Proc.recvc (k.subst θ) x ys ((B.subst (θ.erase x)) ▹ P)
    rw [Proc.thread_subst P B (θ.erase x)
      (fun θ' hθ' => h θ' (fun y hy => Subst.erase_dom_sub (hθ' y hy)))]
  | .on k x ys B₁ B₂, θ, h => by
    show Proc.on (k.subst θ) x ys ((B₁ ▹ P).subst (θ.erase x)) ((B₂ ▹ P).subst θ) =
      Proc.on (k.subst θ) x ys ((B₁.subst (θ.erase x)) ▹ P) ((B₂.subst θ) ▹ P)
    rw [Proc.thread_subst P B₁ (θ.erase x)
      (fun θ' hθ' => h θ' (fun y hy => Subst.erase_dom_sub (hθ' y hy))),
      Proc.thread_subst P B₂ θ h]
  | .newce c cp cm τ κ B, θ, h => by
    show Proc.newce c cp cm τ κ ((B ▹ P).subst θ) = Proc.newce c cp cm τ κ ((B.subst θ) ▹ P)
    rw [Proc.thread_subst P B θ h]

/-- `ρ` is unchanged by erasing variables outside its domain. -/
theorem CapSubst.eraseL_of_none {ρ : CapSubst} {ys : List Var} (h : ∀ y, y ∈ ys → ρ y = none) :
    ρ.eraseL ys = ρ := by
  funext y
  by_cases hy : y ∈ ys
  · simp [CapSubst.eraseL, hy, h y hy]
  · simp [CapSubst.eraseL, hy]

/-- `(B ▹ P)ρ = Bρ ▹ P` when no part of `ρ` reaches `P`: under the promise binders
of a v0.13 receive in `B` the substitution loses part of its domain, hence the
hypothesis about every `ρ'` below `ρ` (as in `Proc.thread_subst`). -/
theorem Proc.thread_csubst (P : Proc) : ∀ (B : Proc) (ρ : CapSubst),
    (∀ ρ' : CapSubst, (∀ y, ρ' y ≠ none → ρ y ≠ none) → P.csubst ρ' = P) →
    (B ▹ P).csubst ρ = (B.csubst ρ) ▹ P
  | .nil, ρ, h => h ρ (fun _ hy => hy)
  | .act a B, ρ, h => by
    show Proc.act (a.csubst ρ) ((B ▹ P).csubst ρ) = Proc.act (a.csubst ρ) ((B.csubst ρ) ▹ P)
    rw [Proc.thread_csubst P B ρ h]
  | .ite p ū B₁ B₂, ρ, h => by
    show Proc.ite p ū ((B₁ ▹ P).csubst ρ) ((B₂ ▹ P).csubst ρ) =
      Proc.ite p ū ((B₁.csubst ρ) ▹ P) ((B₂.csubst ρ) ▹ P)
    rw [Proc.thread_csubst P B₁ ρ h, Proc.thread_csubst P B₂ ρ h]
  | .par _ _, _, _ => rfl
  | .newc c τ κ B, ρ, h => by
    show Proc.newc c τ κ ((B ▹ P).csubst ρ) = Proc.newc c τ κ ((B.csubst ρ) ▹ P)
    rw [Proc.thread_csubst P B ρ h]
  | .newf φ τ B, ρ, h => by
    show Proc.newf φ τ ((B ▹ P).csubst ρ) = Proc.newf φ τ ((B.csubst ρ) ▹ P)
    rw [Proc.thread_csubst P B ρ h]
  | .ex x τ B, ρ, h => by
    show Proc.ex x τ ((B ▹ P).csubst ρ) = Proc.ex x τ ((B.csubst ρ) ▹ P)
    rw [Proc.thread_csubst P B ρ h]
  | .recvc k x ys B, ρ, h => by
    have h' : ∀ ρ' : CapSubst, (∀ y, ρ' y ≠ none → (ρ.eraseL ys) y ≠ none) →
        P.csubst ρ' = P := fun ρ' hρ' => h ρ' (fun y hy => by
          have := hρ' y hy
          by_cases hm : y ∈ ys
          · simp [CapSubst.eraseL, hm] at this
          · simpa [CapSubst.eraseL, hm] using this)
    show Proc.recvc k x ys ((B ▹ P).csubst (ρ.eraseL ys)) =
      Proc.recvc k x ys ((B.csubst (ρ.eraseL ys)) ▹ P)
    rw [Proc.thread_csubst P B (ρ.eraseL ys) h']
  | .on k x ys B₁ B₂, ρ, h => by
    have h' : ∀ ρ' : CapSubst, (∀ y, ρ' y ≠ none → (ρ.eraseL ys) y ≠ none) →
        P.csubst ρ' = P := fun ρ' hρ' => h ρ' (fun y hy => by
          have := hρ' y hy
          by_cases hm : y ∈ ys
          · simp [CapSubst.eraseL, hm] at this
          · simpa [CapSubst.eraseL, hm] using this)
    show Proc.on k x ys ((B₁ ▹ P).csubst (ρ.eraseL ys)) ((B₂ ▹ P).csubst ρ) =
      Proc.on k x ys ((B₁.csubst (ρ.eraseL ys)) ▹ P) ((B₂.csubst ρ) ▹ P)
    rw [Proc.thread_csubst P B₁ (ρ.eraseL ys) h', Proc.thread_csubst P B₂ ρ h]
  | .newce c cp cm τ κ B, ρ, h => by
    show Proc.newce c cp cm τ κ ((B ▹ P).csubst ρ) = Proc.newce c cp cm τ κ ((B.csubst ρ) ▹ P)
    rw [Proc.thread_csubst P B ρ h]

/-! ### The parameter lists of a call

`sig`, `ȳ` and `ē` are three lists of one length. `paramCtx`, `paramObl` and
`paramProm` read `sig` against `ȳ`; `paramSubst` and `paramCSubst` read `ȳ`
against `ē`; (proc) reads `sig` against `ē` (`PArgs`, `pOuts`, `pCaps`). The
lemmas of this section align the three readings. -/

theorem length_tail_eq {α β : Type} {a : α} {l : List α} {b : β} {l' : List β}
    (h : (a :: l).length = (b :: l').length) : l.length = l'.length := by
  first
    | exact Nat.succ.inj h
    | simpa using h

theorem length_nil_cons {α β : Type} {b : β} {l' : List β}
    (h : ([] : List α).length = (b :: l').length) : False := by
  first
    | exact Nat.succ_ne_zero _ h.symm
    | exact absurd h (by simp)

theorem VSet.act_intro {O : VSet} {θ : Subst} {z : Var} (x : Var) (hx : O x)
    (hz : z ∈ (θ.app x).vars) : O.act θ z :=
  ⟨x, hx, hz⟩

/-- An obligation of a clause head is one of its parameters. -/
theorem paramObl_mem : ∀ (sig : List ParamTy) (ys : List Var) (x : Var),
    paramObl sig ys x → x ∈ ys
  | [], [], _, h => False.elim h
  | [], _ :: _, _, h => False.elim h
  | .val .out _ :: _, [], _, h => False.elim h
  | .val .inp _ :: _, [], _, h => False.elim h
  | .prom _ :: _, [], _, h => False.elim h
  | .val .out _ :: sig, y :: ys, x, h => by
    have h' : x = y ∨ paramObl sig ys x := h
    rcases h' with e | h''
    · exact List.mem_cons.mpr (Or.inl e)
    · exact List.mem_cons.mpr (Or.inr (paramObl_mem sig ys x h''))
  | .val .inp _ :: sig, _ :: ys, x, h =>
    List.mem_cons.mpr (Or.inr (paramObl_mem sig ys x h))
  | .prom _ :: sig, _ :: ys, x, h =>
    List.mem_cons.mpr (Or.inr (paramObl_mem sig ys x h))

/-- A capability of a clause head is one of its parameters, as a promise
variable. -/
theorem paramProm_mem : ∀ (sig : List ParamTy) (ys : List Var) (w : Cap) (τ : Ty),
    paramProm sig ys w = some τ → ∃ y, w = Cap.pvar y ∧ y ∈ ys
  | [], [], _, τ, h => by
    have h' : (none : Option Ty) = some τ := h
    cases h'
  | [], _ :: _, _, τ, h => by
    have h' : (none : Option Ty) = some τ := h
    cases h'
  | .val _ _ :: _, [], _, τ, h => by
    have h' : (none : Option Ty) = some τ := h
    cases h'
  | .prom _ :: _, [], _, τ, h => by
    have h' : (none : Option Ty) = some τ := h
    cases h'
  | .val _ _ :: sig, _ :: ys, w, τ, h => by
    obtain ⟨y', e, hmem⟩ := paramProm_mem sig ys w τ h
    exact ⟨y', e, List.mem_cons.mpr (Or.inr hmem)⟩
  | .prom τ₀ :: sig, y :: ys, w, τ, h => by
    have h' : ((paramProm sig ys).ins (.pvar y) τ₀) w = some τ := h
    by_cases hw : w = Cap.pvar y
    · exact ⟨y, hw, List.mem_cons.mpr (Or.inl rfl)⟩
    · rw [PCtx.ins_other _ hw] at h'
      obtain ⟨y', e, hmem⟩ := paramProm_mem sig ys w τ h'
      exact ⟨y', e, List.mem_cons.mpr (Or.inr hmem)⟩

/-- The domain of `[ȳ ↦ ē]` is among the parameters. -/
theorem paramSubst_mem : ∀ (ys : List Var) (es : List Actual) (x : Var),
    paramSubst ys es x ≠ none → x ∈ ys
  | [], [], _, h => absurd rfl h
  | [], _ :: _, _, h => absurd rfl h
  | _ :: _, [], _, h => absurd rfl h
  | y :: ys, .tm t :: es, x, h => by
    have h' : ((paramSubst ys es).upd y t) x ≠ none := h
    by_cases hxy : x = y
    · exact List.mem_cons.mpr (Or.inl hxy)
    · rw [Subst.upd_other _ hxy] at h'
      exact List.mem_cons.mpr (Or.inr (paramSubst_mem ys es x h'))
  | _ :: ys, .cap _ :: es, x, h =>
    List.mem_cons.mpr (Or.inr (paramSubst_mem ys es x h))

theorem paramCSubst_mem : ∀ (ys : List Var) (es : List Actual) (z : Var),
    paramCSubst ys es z ≠ none → z ∈ ys
  | [], [], _, h => absurd rfl h
  | [], _ :: _, _, h => absurd rfl h
  | _ :: _, [], _, h => absurd rfl h
  | _ :: ys, .tm _ :: es, z, h =>
    List.mem_cons.mpr (Or.inr (paramCSubst_mem ys es z h))
  | y :: ys, .cap w :: es, z, h => by
    have h' : (if z = y then some w else paramCSubst ys es z) ≠ none := h
    by_cases hzy : z = y
    · exact List.mem_cons.mpr (Or.inl hzy)
    · rw [ite_eq_right hzy] at h'
      exact List.mem_cons.mpr (Or.inr (paramCSubst_mem ys es z h'))

theorem csubst_cons_self (ys : List Var) (es : List Actual) (y : Var) (w : Cap) :
    (Cap.pvar y).csubst (paramCSubst (y :: ys) (.cap w :: es)) = w := by
  show ((if y = y then some w else paramCSubst ys es y) : Option Cap).getD (Cap.pvar y) = w
  simp

theorem csubst_cons_ne {ys : List Var} {es : List Actual} {y y' : Var} (w : Cap)
    (h : y' ≠ y) :
    (Cap.pvar y').csubst (paramCSubst (y :: ys) (.cap w :: es)) =
      (Cap.pvar y').csubst (paramCSubst ys es) := by
  show ((if y' = y then some w else paramCSubst ys es y') : Option Cap).getD (Cap.pvar y') =
    (paramCSubst ys es y').getD (Cap.pvar y')
  rw [ite_eq_right h]

section Params

variable {D : Decls} {Δ : NCtx} {Γ : Ctx}

/-- A value parameter is mapped to its actual, which has the type of the
parameter and is ground if the parameter is a `+` parameter. -/
theorem paramCtx_lookup {sig : List ParamTy} {es : List Actual} (ha : PArgs D Δ Γ sig es) :
    ∀ (ys : List Var) (x : Var) (τ : Ty) (m : Mode), paramCtx sig ys x = some (τ, m) →
      ∃ t, paramSubst ys es x = some t ∧ HasTy D Δ Γ t τ ∧ (m = Mode.g → Γ.gr t) := by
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
  | @val m₀ τ₀ sig t es ht hg _ ih =>
    intro ys x τ m h
    cases ys with
    | nil =>
      have h' : (none : Option (Ty × Mode)) = some (τ, m) := h
      cases h'
    | cons y ys =>
      have h' : ((paramCtx sig ys).ext y τ₀ (if m₀ = .inp then Mode.g else Mode.u)) x =
          some (τ, m) := h
      by_cases hxy : x = y
      · rw [hxy] at h'
        rw [Ctx.ext_same] at h'
        obtain ⟨e₁, e₂⟩ := Prod.mk.inj (Option.some.inj h')
        refine ⟨t, ?_, ?_, ?_⟩
        · show ((paramSubst ys es).upd y t) x = some t
          rw [hxy]
          exact Subst.upd_same _ _ _
        · rw [← e₁]
          exact ht
        · intro hm
          apply hg
          by_cases hm₀ : m₀ = .inp
          · exact hm₀
          · rw [ite_eq_right hm₀, hm] at e₂
            cases e₂
      · rw [Ctx.ext_other _ _ hxy] at h'
        obtain ⟨t', ht', hty, hgr⟩ := ih ys x τ m h'
        refine ⟨t', ?_, hty, hgr⟩
        show ((paramSubst ys es).upd y t) x = some t'
        rw [Subst.upd_other _ hxy]
        exact ht'
  | @prom τ₀ sig w es _ ih =>
    intro ys x τ m h
    cases ys with
    | nil =>
      have h' : (none : Option (Ty × Mode)) = some (τ, m) := h
      cases h'
    | cons y ys => exact ih ys x τ m h

theorem paramSubst_dom {sig : List ParamTy} {es : List Actual} (ha : PArgs D Δ Γ sig es) :
    ∀ (ys : List Var) (x : Var), paramSubst ys es x ≠ none → paramCtx sig ys x ≠ none := by
  induction ha with
  | nil =>
    intro ys x h
    cases ys with
    | nil => exact absurd rfl h
    | cons y ys => exact absurd rfl h
  | @val m₀ τ₀ sig t es _ _ _ ih =>
    intro ys x h
    cases ys with
    | nil => exact absurd rfl h
    | cons y ys =>
      have h' : ((paramSubst ys es).upd y t) x ≠ none := h
      show ((paramCtx sig ys).ext y τ₀ (if m₀ = .inp then Mode.g else Mode.u)) x ≠ none
      by_cases hxy : x = y
      · rw [hxy, Ctx.ext_same]
        exact Option.some_ne_none _
      · rw [Ctx.ext_other _ _ hxy]
        rw [Subst.upd_other _ hxy] at h'
        exact ih ys x h'
  | @prom τ₀ sig w es _ ih =>
    intro ys x h
    cases ys with
    | nil => exact absurd rfl h
    | cons y ys => exact ih ys x h

/-- `[ȳ ↦ ē]` is typed from the context of the clause head into the context
of the caller. -/
theorem paramSubst_typed {sig : List ParamTy} {es : List Actual} (ha : PArgs D Δ Γ sig es)
    (ys : List Var) : SubstTyped D Δ (paramCtx sig ys) (paramSubst ys es) Γ where
  dom := paramSubst_dom ha ys
  ty := fun x τ m h => by
    obtain ⟨t, ht, hty, _⟩ := paramCtx_lookup ha ys x τ m h
    rw [Subst.app_of_some ht]
    exact hty
  gr := fun x τ h => by
    obtain ⟨t, ht, _, hgr⟩ := paramCtx_lookup ha ys x τ Mode.g h
    rw [Subst.app_of_some ht]
    exact hgr rfl

/-- The variables of the `−` actuals are in the image of the obligation of
the clause head: `vars(out(ē)) ⊆ O[ȳ ↦ ē]`. -/
theorem pOuts_covered {sig : List ParamTy} {es : List Actual} (ha : PArgs D Δ Γ sig es) :
    ∀ (ys : List Var), ys.length = sig.length → ys.Nodup →
      ∀ z, z ∈ Term.varsL (pOuts sig es) → (paramObl sig ys).act (paramSubst ys es) z := by
  induction ha with
  | nil =>
    intro ys _ _ z hz
    have hz' : z ∈ ([] : List Var) := hz
    cases hz'
  | @val m₀ τ₀ sig t es _ _ _ ih =>
    intro ys hlen hnd z hz
    cases ys with
    | nil => exact (length_nil_cons hlen).elim
    | cons y ys =>
      have hlen' : ys.length = sig.length := length_tail_eq hlen
      have hnd' := List.nodup_cons.mp hnd
      cases m₀ with
      | out =>
        have hz' : z ∈ t.vars ++ Term.varsL (pOuts sig es) := hz
        rcases List.mem_append.mp hz' with h₁ | h₂
        · refine VSet.act_intro y ?_ ?_
          · show y = y ∨ paramObl sig ys y
            exact Or.inl rfl
          · show z ∈ (((paramSubst ys es).upd y t).app y).vars
            rw [Subst.app_upd_self]
            exact h₁
        · obtain ⟨x, hx, hzx⟩ := ih ys hlen' hnd'.2 z h₂
          have hxy : x ≠ y := by
            intro e
            have hmem : x ∈ ys := paramObl_mem sig ys x hx
            rw [e] at hmem
            exact hnd'.1 hmem
          refine VSet.act_intro x ?_ ?_
          · show x = y ∨ paramObl sig ys x
            exact Or.inr hx
          · show z ∈ (((paramSubst ys es).upd y t).app x).vars
            rw [Subst.app_upd_ne t hxy]
            exact hzx
      | inp =>
        have hz' : z ∈ Term.varsL (pOuts sig es) := hz
        obtain ⟨x, hx, hzx⟩ := ih ys hlen' hnd'.2 z hz'
        have hxy : x ≠ y := by
          intro e
          have hmem : x ∈ ys := paramObl_mem sig ys x hx
          rw [e] at hmem
          exact hnd'.1 hmem
        refine VSet.act_intro x ?_ ?_
        · show paramObl sig ys x
          exact hx
        · show z ∈ (((paramSubst ys es).upd y t).app x).vars
          rw [Subst.app_upd_ne t hxy]
          exact hzx
  | @prom τ₀ sig w es _ ih =>
    intro ys hlen hnd z hz
    cases ys with
    | nil => exact (length_nil_cons hlen).elim
    | cons y ys => exact ih ys (length_tail_eq hlen) (List.nodup_cons.mp hnd).2 z hz

/-- The image of a promise parameter is its actual, in `Π_args` with the
payload type of the parameter. -/
theorem paramProm_image {sig : List ParamTy} {es : List Actual} (ha : PArgs D Δ Γ sig es) :
    ∀ (ys : List Var), ys.Nodup → ∀ (v : Cap) (τ : Ty), paramProm sig ys v = some τ →
      (v.csubst (paramCSubst ys es), τ) ∈ pCaps sig es := by
  induction ha with
  | nil =>
    intro ys _ v τ h
    cases ys with
    | nil =>
      have h' : (none : Option Ty) = some τ := h
      cases h'
    | cons y ys =>
      have h' : (none : Option Ty) = some τ := h
      cases h'
  | @val m₀ τ₀ sig t es _ _ _ ih =>
    intro ys hnd v τ h
    cases ys with
    | nil =>
      have h' : (none : Option Ty) = some τ := h
      cases h'
    | cons y ys => exact ih ys (List.nodup_cons.mp hnd).2 v τ h
  | @prom τ₀ sig w es _ ih =>
    intro ys hnd v τ h
    cases ys with
    | nil =>
      have h' : (none : Option Ty) = some τ := h
      cases h'
    | cons y ys =>
      have hnd' := List.nodup_cons.mp hnd
      have h' : ((paramProm sig ys).ins (.pvar y) τ₀) v = some τ := h
      show (v.csubst (paramCSubst (y :: ys) (.cap w :: es)), τ) ∈ (w, τ₀) :: pCaps sig es
      by_cases hv : v = Cap.pvar y
      · rw [hv] at h'
        rw [PCtx.ins_same] at h'
        have e : τ₀ = τ := Option.some.inj h'
        rw [hv, csubst_cons_self, e]
        exact List.mem_cons.mpr (Or.inl rfl)
      · rw [PCtx.ins_other _ hv] at h'
        obtain ⟨y', e, hmem⟩ := paramProm_mem sig ys v τ h'
        have hne : y' ≠ y := by
          intro e'
          rw [e'] at hmem
          exact hnd'.1 hmem
        have hin : (v.csubst (paramCSubst ys es), τ) ∈ pCaps sig es := ih ys hnd'.2 v τ h'
        rw [e, csubst_cons_ne w hne, ← e]
        exact List.mem_cons.mpr (Or.inr hin)

/-- Every capability of `Π_args` is the image of a promise parameter. -/
theorem pCaps_preimage {sig : List ParamTy} {es : List Actual} (ha : PArgs D Δ Γ sig es) :
    ∀ (ys : List Var), ys.length = sig.length → ys.Nodup → ∀ (w' : Cap) (τ : Ty),
      (w', τ) ∈ pCaps sig es →
      ∃ v, v.csubst (paramCSubst ys es) = w' ∧ paramProm sig ys v = some τ := by
  induction ha with
  | nil =>
    intro ys _ _ w' τ h
    have h' : (w', τ) ∈ ([] : List (Cap × Ty)) := h
    cases h'
  | @val m₀ τ₀ sig t es _ _ _ ih =>
    intro ys hlen hnd w' τ h
    cases ys with
    | nil => exact (length_nil_cons hlen).elim
    | cons y ys => exact ih ys (length_tail_eq hlen) (List.nodup_cons.mp hnd).2 w' τ h
  | @prom τ₀ sig w es _ ih =>
    intro ys hlen hnd w' τ h
    cases ys with
    | nil => exact (length_nil_cons hlen).elim
    | cons y ys =>
      have hnd' := List.nodup_cons.mp hnd
      have h' : (w', τ) ∈ (w, τ₀) :: pCaps sig es := h
      rcases List.mem_cons.mp h' with e | hmem
      · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
        refine ⟨Cap.pvar y, ?_, ?_⟩
        · rw [csubst_cons_self, e₁]
        · show ((paramProm sig ys).ins (.pvar y) τ₀) (.pvar y) = some τ
          rw [PCtx.ins_same, e₂]
      · obtain ⟨v, hv, hp⟩ := ih ys (length_tail_eq hlen) hnd'.2 w' τ hmem
        obtain ⟨y', e, hy'⟩ := paramProm_mem sig ys v τ hp
        have hne : y' ≠ y := by
          intro e'
          rw [e'] at hy'
          exact hnd'.1 hy'
        have hvne : v ≠ Cap.pvar y := by
          intro e'
          rw [e] at e'
          exact hne (Cap.pvar.inj e')
        refine ⟨v, ?_, ?_⟩
        · rw [e, csubst_cons_ne w hne, ← e]
          exact hv
        · show ((paramProm sig ys).ins (.pvar y) τ₀) v = some τ
          rw [PCtx.ins_other _ hvne]
          exact hp

/-- `[ȳ ↦ w̄]` is injective on the whole linear context of the clause head:
this is the linearity of the actuals, `(pCaps sig ē).map fst` without
duplicates, a premise of (proc). -/
theorem paramCSubst_inj {sig : List ParamTy} {es : List Actual} (ha : PArgs D Δ Γ sig es) :
    ∀ (ys : List Var), ys.Nodup → ((pCaps sig es).map Prod.fst).Nodup →
      (paramCSubst ys es).InjOn (paramProm sig ys) := by
  induction ha with
  | nil =>
    intro ys _ _ w₁ w₂ h₁ _ _
    cases ys with
    | nil => exact absurd rfl h₁
    | cons y ys => exact absurd rfl h₁
  | @val m₀ τ₀ sig t es _ _ _ ih =>
    intro ys hnd hcn
    cases ys with
    | nil =>
      intro w₁ w₂ h₁ _ _
      exact absurd rfl h₁
    | cons y ys => exact ih ys (List.nodup_cons.mp hnd).2 hcn
  | @prom τ₀ sig w es hrest ih =>
    intro ys hnd hcn
    cases ys with
    | nil =>
      intro w₁ w₂ h₁ _ _
      exact absurd rfl h₁
    | cons y ys =>
      have hnd' := List.nodup_cons.mp hnd
      have hcn₀ : (w :: (pCaps sig es).map Prod.fst).Nodup := hcn
      have hcn' := List.nodup_cons.mp hcn₀
      have ih' : (paramCSubst ys es).InjOn (paramProm sig ys) := ih ys hnd'.2 hcn'.2
      have key : ∀ v, v ≠ Cap.pvar y →
          ((paramProm sig ys).ins (.pvar y) τ₀) v ≠ none →
          paramProm sig ys v ≠ none ∧
            v.csubst (paramCSubst (y :: ys) (.cap w :: es)) = v.csubst (paramCSubst ys es) ∧
            v.csubst (paramCSubst ys es) ≠ w := by
        intro v hv hne
        rw [PCtx.ins_other _ hv] at hne
        refine ⟨hne, ?_⟩
        cases hp : paramProm sig ys v with
        | none => exact absurd hp hne
        | some τ =>
          obtain ⟨y', e, hy'⟩ := paramProm_mem sig ys v τ hp
          have hyy : y' ≠ y := by
            intro e'
            rw [e'] at hy'
            exact hnd'.1 hy'
          have hcs : v.csubst (paramCSubst (y :: ys) (.cap w :: es)) =
              v.csubst (paramCSubst ys es) := by
            rw [e]
            exact csubst_cons_ne w hyy
          refine ⟨hcs, ?_⟩
          intro ew
          have hin : (v.csubst (paramCSubst ys es), τ) ∈ pCaps sig es :=
            paramProm_image hrest ys hnd'.2 v τ hp
          rw [ew] at hin
          exact hcn'.1 (List.mem_map.mpr ⟨(w, τ), hin, rfl⟩)
      intro w₁ w₂ h₁ h₂ e
      by_cases e₁ : w₁ = Cap.pvar y
      · by_cases e₂ : w₂ = Cap.pvar y
        · rw [e₁, e₂]
        · obtain ⟨_, hcs, hw⟩ := key w₂ e₂ h₂
          rw [e₁, csubst_cons_self, hcs] at e
          exact absurd e.symm hw
      · obtain ⟨hp₁, hcs₁, hw₁⟩ := key w₁ e₁ h₁
        by_cases e₂ : w₂ = Cap.pvar y
        · rw [e₂, csubst_cons_self, hcs₁] at e
          exact absurd e hw₁
        · obtain ⟨hp₂, hcs₂, _⟩ := key w₂ e₂ h₂
          rw [hcs₁, hcs₂] at e
          exact ih' w₁ w₂ hp₁ hp₂ e

end Params

/-! ### `Π_args` as a part of `Π` -/

/-- The part of `Π` on the capabilities `ws`: `Π_args` of (proc), when `ws`
are the capabilities handed to the call. -/
def PCtx.restrictL (Pi : PCtx) (ws : List Cap) : PCtx := fun v => if v ∈ ws then Pi v else none

namespace PCtx

theorem restrictL_of_mem {Pi : PCtx} {ws : List Cap} {v : Cap} (h : v ∈ ws) :
    Pi.restrictL ws v = Pi v := by
  simp [PCtx.restrictL, h]

theorem restrictL_of_not_mem {Pi : PCtx} {ws : List Cap} {v : Cap} (h : v ∉ ws) :
    Pi.restrictL ws v = none := by
  simp [PCtx.restrictL, h]

theorem restrictL_eq_none {Pi : PCtx} {ws : List Cap} {v : Cap} (h : Pi v = none) :
    Pi.restrictL ws v = none := by
  by_cases hv : v ∈ ws
  · rw [restrictL_of_mem hv]
    exact h
  · exact restrictL_of_not_mem hv

/-- `Π = Π_args, (Π ∖ Π_args)`. -/
theorem split_restrictL (Pi : PCtx) (ws : List Cap) :
    Pi.Split (Pi.restrictL ws) (Pi.eraseL ws) := by
  intro v
  by_cases hv : v ∈ ws
  · exact Or.inr ⟨eraseL_of_mem hv, restrictL_of_mem hv⟩
  · exact Or.inl ⟨restrictL_of_not_mem hv, eraseL_of_not_mem hv⟩

end PCtx

/-- `Π_args` is the image of the linear context of the clause head under
`[ȳ ↦ w̄]`. -/
theorem paramProm_isImage {D : Decls} {Δ : NCtx} {Γ : Ctx} {sig : List ParamTy}
    {es : List Actual} (ha : PArgs D Δ Γ sig es) {ys : List Var} {Pi : PCtx}
    (hlen : ys.length = sig.length) (hnd : ys.Nodup)
    (hcaps : ∀ w τ, (w, τ) ∈ pCaps sig es → Pi w = some τ) :
    PCtx.IsImage (paramCSubst ys es) (paramProm sig ys)
      (Pi.restrictL ((pCaps sig es).map Prod.fst)) where
  fwd := by
    intro v τ hv
    have hin : (v.csubst (paramCSubst ys es), τ) ∈ pCaps sig es :=
      paramProm_image ha ys hnd v τ hv
    have hmem : v.csubst (paramCSubst ys es) ∈ (pCaps sig es).map Prod.fst :=
      List.mem_map.mpr ⟨(v.csubst (paramCSubst ys es), τ), hin, rfl⟩
    rw [PCtx.restrictL_of_mem hmem]
    exact hcaps _ _ hin
  bwd := by
    intro w' τ hw'
    by_cases hmem : w' ∈ (pCaps sig es).map Prod.fst
    · rw [PCtx.restrictL_of_mem hmem] at hw'
      obtain ⟨p, hp, hpw⟩ := List.mem_map.mp hmem
      have hp' : Pi p.1 = some p.2 := hcaps p.1 p.2 hp
      have hpw' : p.1 = w' := hpw
      rw [hpw', hw'] at hp'
      have eτ : τ = p.2 := Option.some.inj hp'
      have hin : (w', τ) ∈ pCaps sig es := by
        rw [eτ, ← hpw']
        exact hp
      exact pCaps_preimage ha ys hlen hnd w' τ hin
    · rw [PCtx.restrictL_of_not_mem hmem] at hw'
      cases hw'

/-! ### Lemma 4(iv) -/

/-- `Δ` is a world (§2.1): it extends the typing `Δ₀` of the environment
channels. Finiteness of `Δ` is not needed here. -/
def World (D : Decls) (Δ : NCtx) : Prop := D.ext.Le Δ

/-- **Lemma 4(iv) (Procedure expansion).** Let `Δ` be a world and `O`
arbitrary. If `O;Γ;Δ;Π ⊢ q(ē) . P`, then `O;Γ;Δ;Π ⊢ (B ▹ P)[ȳ ↦ ē]`, under
the same `O`, `Γ` and `Δ`.

`q(ȳ) :- B` is the clause variant that R-PROC chooses, well-typed as a clause
(`ProcClauseOk`). "Fresh variant" is the three hypotheses `hys`, `hbv`, `hbn`:
the parameters are apart from the caller's `Γ` and `pv(Π)`; the value binders
of `B` are apart from `Γ`, from `pv(Π)` and from the binders of `P`; the
`ν`-bound names of `B` are apart from `Δ`, from `Π` and from the `ν`-bound
names of `P`.

The proof is the one of the specification: the body is weakened to the world
(Lemma 4(ii)), instantiated on its value parameters (`Typed.subst_gen`,
Lemma 3 for all parameters at once) and on its promise parameters
(Lemma 2(i)), and composed with `P` (Lemma 2(ii)); `P` is typed at each exit
by Lemma 4(ii), because the obligation of the head, instantiated, is
`vars(out(ē))` and is ground there. -/
theorem lemma4_iv {D : Decls} {O : VSet} {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {q : Ref}
    {sig : List ParamTy} {ys : List Var} {B P : Proc} {es : List Actual}
    (hworld : World D Δ) (hsig : D.HasProcSig q sig)
    (hclause : ProcClauseOk D sig ys B)
    (hys : ∀ y, y ∈ ys → Γ y = none ∧ Pi (.pvar y) = none)
    (hbv : ∀ x, x ∈ B.bv → Γ x = none ∧ Pi (.pvar x) = none ∧ x ∉ P.bv)
    (hbn : ∀ c, c ∈ B.bn → Δ c = none ∧ Pi (.fut c) = none ∧ c ∉ P.bn)
    (h : Typed D O Γ Δ Pi (.act (.call q es) P)) :
    Typed D O Γ Δ Pi (expand ys B es P) := by
  cases h with
  | call hs ha hnd hcaps hP =>
    have e' := Decls.HasProcSig.unique hs hsig
    rw [e'] at ha hnd hcaps hP
    have hΔ : D.ext.Le Δ := hworld
    -- the body, under the world `Δ`
    have hB₁ : Typed D (paramObl sig ys) (paramCtx sig ys) Δ (paramProm sig ys) B :=
      hclause.typed.weaken (Ctx.Le.refl _) hΔ hclause.typed.bv_fresh
        (fun c hc => (hbn c hc).1)
    -- its value parameters instantiated
    have hB₂ : Typed D ((paramObl sig ys).act (paramSubst ys es)) Γ Δ (paramProm sig ys)
        (B.subst (paramSubst ys es)) :=
      hB₁.subst_gen (paramSubst_typed ha ys) (fun x hx => (hbv x hx).1)
    have hbvθ : ∀ x, x ∈ (B.subst (paramSubst ys es)).bv → x ∈ B.bv := by
      intro x hx
      rw [Proc.bv_subst] at hx
      exact hx
    have hbnθ : ∀ c, c ∈ (B.subst (paramSubst ys es)).bn → c ∈ B.bn := by
      intro c hc
      rw [Proc.bn_subst] at hc
      exact hc
    -- its promise parameters instantiated
    have hB₃ : Typed D ((paramObl sig ys).act (paramSubst ys es)) Γ Δ
        (Pi.restrictL ((pCaps sig es).map Prod.fst))
        ((B.subst (paramSubst ys es)).csubst (paramCSubst ys es)) :=
      hB₂.csubst_gen (paramCSubst_inj ha ys hclause.linear hnd)
        (paramProm_isImage ha hclause.arity hclause.linear hcaps)
        (fun x hx => PCtx.restrictL_eq_none (hbv x (hbvθ x hx)).2.1)
        (fun c hc => PCtx.restrictL_eq_none (hbn c (hbnθ c hc)).2.1)
    -- composed with the continuation
    have hcomp : Typed D O Γ Δ Pi
        (((B.subst (paramSubst ys es)).csubst (paramCSubst ys es)) ▹ P) := by
      refine lemma2_ii_reach hB₃ ?_ (PCtx.split_restrictL Pi _) ?_ ?_ ?_
      · exact Proc.seq_csubst _ _ (Proc.seq_subst _ _ hclause.seq)
      · intro x hx
        rw [Proc.bv_csubst, Proc.bv_subst] at hx
        exact PCtx.eraseL_eq_none (hbv x hx).2.1
      · intro c hc
        rw [Proc.bn_csubst, Proc.bn_subst] at hc
        exact PCtx.eraseL_eq_none (hbn c hc).2.1
      · intro Γl Δl hr hg
        have hle : (Γ.mark (Term.varsL (pOuts sig es))).Le Γl := by
          intro x τ m hx
          obtain ⟨m₀, h₀, hm⟩ := Ctx.mark_eq_some.mp hx
          obtain ⟨m₁, h₁, hg₁⟩ := hr.le x τ m₀ h₀
          refine ⟨m₁, h₁, ?_⟩
          intro em
          by_cases hxo : x ∈ Term.varsL (pOuts sig es)
          · have hgx : Γl.isG x = true :=
              hg x (pOuts_covered ha ys hclause.arity hclause.linear x hxo)
            obtain ⟨τ', hτ'⟩ := Ctx.isG_iff.mp hgx
            rw [h₁] at hτ'
            exact (Prod.mk.inj (Option.some.inj hτ')).2
          · rw [ite_eq_right hxo] at hm
            exact hg₁ (hm.symm.trans em)
        have hbvP : ∀ x, x ∈ P.bv → Γl x = none := by
          intro x hx
          by_cases hne : Γl x = none
          · exact hne
          · rcases hr.dom x hne with h₁ | h₁
            · exact absurd (Ctx.mark_eq_none.mp (hP.bv_fresh x hx)) h₁
            · rw [Proc.bv_csubst, Proc.bv_subst] at h₁
              exact absurd hx (hbv x h₁).2.2
        have hbnP : ∀ c, c ∈ P.bn → Δl c = none := by
          intro c hc
          by_cases hne : Δl c = none
          · exact hne
          · rcases hr.ndom c hne with h₁ | h₁
            · exact absurd (hP.bn_fresh c hc) h₁
            · rw [Proc.bn_csubst, Proc.bn_subst] at h₁
              exact absurd hc (hbn c h₁).2.2
        exact hP.weaken hle hr.nle hbvP hbnP
    -- `(B ▹ P)[ȳ ↦ ē]` is that process: the substitutions do not reach `P`
    have hθP : ∀ θ' : Subst, (∀ x, θ' x ≠ none → paramSubst ys es x ≠ none) →
        P.subst θ' = P := by
      intro θ' hθ'
      apply hP.subst_id
      intro x hx
      by_cases hθx : θ' x = none
      · exact hθx
      · exact absurd
          (Ctx.mark_eq_none.mpr (hys x (paramSubst_mem ys es x (hθ' x hθx))).1) hx
    have hρP : ∀ ρ' : CapSubst, (∀ y, ρ' y ≠ none → paramCSubst ys es y ≠ none) →
        P.csubst ρ' = P := by
      intro ρ' hρ'
      apply hP.csubst_id
      intro y hy
      exact PCtx.eraseL_eq_none (hys y (paramCSubst_mem ys es y (hρ' y hy))).2
    have e : expand ys B es P =
        ((B.subst (paramSubst ys es)).csubst (paramCSubst ys es)) ▹ P := by
      show ((B ▹ P).subst (paramSubst ys es)).csubst (paramCSubst ys es) =
        ((B.subst (paramSubst ys es)).csubst (paramCSubst ys es)) ▹ P
      rw [Proc.thread_subst P B (paramSubst ys es) hθP, Proc.thread_csubst P _ _ hρP]
    rw [e]
    exact hcomp

end StreamLog
