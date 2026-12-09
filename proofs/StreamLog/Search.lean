/-
StreamLog v0.8, §4.2: Lemma 5 (branch invariant for pure search), parts
(a) to (e2), and the part of Lemma 6(b) that does not depend on Lemma 6(a).

The four cases of the proof of (b) are stated once for the typing part `WM`
of "well-moded", so that the plain branches of (a) to (d) and the branches
with history of (e) use the same argument.

Standing hypotheses that appear as premises: `P.Ok` (the clauses are
well-typed and well-moded) and `MguTyped` ((A3) for most general unifiers).
`MguTyped` is proved (`mguTyped`, in `Unify`); the primed statements
(`lemma5_b'`, …, `lemma5_e1'`) are the ones with it discharged.
-/
import StreamLog.PureAux
import StreamLog.Unify

namespace StreamLog

section Cases

variable {D : Decls} {Δ : NCtx} {ts : List Term} {τs : List Ty}

/-- At an answer the obligation is empty, so the tuple is variable-free. -/
theorem WM.nil_closed (h : WM D Δ ts τs .nil) : ∀ x, x ∉ Term.varsL ts := by
  obtain ⟨O, Γ, hU, hG, _, hO⟩ := h
  intro x hx
  cases hG with
  | nil ho => exact hU.not_isG x (ho x (hO x hx))

/-- At an answer the tuple is typed in the empty context. -/
theorem WM.nil_typed (h : WM D Δ ts τs .nil) : TyL D Δ Ctx.empty ts τs := by
  have hc := h.nil_closed
  obtain ⟨O, Γ, _, _, hts, _⟩ := h
  exact hts.of_no_vars hc Ctx.empty

/-- *Equation* (S-UNIFY): (p-unify) and the substitution lemma give
`Oη;Γη;Δ ⊢ₚ Gη`, and `vars(rη) ⊆ Oη`. -/
theorem WM.unify (hmgu : MguTyped D) {t₁ t₂ : Term} {G : Goal} {η : Subst}
    (h : WM D Δ ts τs (.unify t₁ t₂ G)) (hη : IsMgu η [t₁] [t₂]) :
    WM D Δ (Term.substL η ts) τs (G.subst η) := by
  obtain ⟨O, Γ, hU, hG, hts, hO⟩ := h
  cases hG with
  | @unify _ _ _ _ τ _ h₁ h₂ hG' =>
    have hadm : Admissible D Δ Γ η :=
      hη.admissible hmgu (TyL.cons h₁ .nil) (TyL.cons h₂ .nil)
    have hadm' : Admissible D Δ (Γ.markEq t₁ t₂) η := hadm.markEq t₁ t₂
    refine ⟨O.act η, (Γ.markEq t₁ t₂).act η, U2 hU hη.unif_single, lemma1_pure hadm' hG',
      (hts.weaken (Ctx.le_markEq Γ t₁ t₂)).subst hadm'.substTyped, ?_⟩
    intro x hx
    obtain ⟨y, hy, hxy⟩ := (Term.mem_varsL_substL ts).mp hx
    exact ⟨y, hO y hy, hxy⟩

/-- *`∃`* (S-EXISTS): (p-exists) adds the fresh variable to `O` and to `Γ` at
its declared type. The statement keeps what both the plain branch and the
branch with history need. -/
theorem WM.ex_core {x : Var} {τ : Ty} {G : Goal} {x' : Var}
    (h : WM D Δ ts τs (.ex x τ G)) (h₁ : x' ∉ Term.varsL ts) (h₂ : x' ≠ x)
    (h₃ : x' ∉ G.vars) :
    ∃ (O : VSet) (Γ : Ctx), Γ.AllU ∧
      PTyped D Δ O Γ (G.subst (Subst.single x (.var x'))) ∧ TyL D Δ Γ ts τs ∧
      HasTy D Δ Γ (.var x') τ ∧ O x' ∧ ∀ y, y ∈ Term.varsL ts → O y := by
  obtain ⟨O, Γ, hU, hG, hts, hO⟩ := h
  -- restrict the context to the variables of the branch
  let ks : List Var := Term.varsL ts ++ (Goal.ex x τ G).vars
  have hGr : PTyped D Δ (fun y => y ∈ Term.varsL ts) (Γ.restrictL ks) (.ex x τ G) :=
    (hG.anti_obl (O' := fun y => y ∈ Term.varsL ts) hO).restrictL
      (fun y hy => List.mem_append.mpr (Or.inr hy))
      (fun y hy => List.mem_append.mpr (Or.inl hy))
  have htsr : TyL D Δ (Γ.restrictL ks) ts τs :=
    hts.restrictL (fun y hy => List.mem_append.mpr (Or.inl hy))
  have hx'ks : x' ∉ ks := by
    intro hmem
    rcases List.mem_append.mp hmem with hm | hm
    · exact h₁ hm
    · rcases Goal.mem_vars_ex.mp hm with hm | hm
      · exact h₂ hm
      · exact h₃ hm
  have hx'Γ : Γ.restrictL ks x' = none := Ctx.restrictL_of_not_mem hx'ks
  cases hGr with
  | ex hx hG' =>
    have hle : (Γ.restrictL ks).Le ((Γ.restrictL ks).ext x' τ .u) := Ctx.le_ext hx'Γ τ .u
    have hvar : HasTy D Δ ((Γ.restrictL ks).ext x' τ .u) (.var x') τ :=
      .var (Ctx.ext_same _ _ _ _)
    have hθ : SubstTyped D Δ ((Γ.restrictL ks).ext x τ .u) (Subst.single x (.var x'))
        ((Γ.restrictL ks).ext x' τ .u) :=
      SubstTyped.single hle hvar (fun e => by cases e)
    have hbv : ∀ y, y ∈ G.bv → ((Γ.restrictL ks).ext x' τ .u) y = none := by
      intro y hy
      have hyx' : y ≠ x' := fun e => h₃ (by rw [← e]; exact Goal.mem_vars_of_mem_bv hy)
      rw [Ctx.ext_other _ _ hyx']
      exact (Ctx.ext_eq_none (hG'.bv_fresh y hy)).1
    refine ⟨_, (Γ.restrictL ks).ext x' τ .u, (hU.restrictL).ext x' τ, hG'.subst_gen hθ hbv,
      htsr.weaken hle, hvar, ?_, ?_⟩
    · refine ⟨x, Or.inr rfl, ?_⟩
      rw [Subst.app_of_some (Subst.single_same x (.var x'))]
      exact List.mem_singleton.mpr rfl
    · intro y hy
      have hyx : y ≠ x := fun e => htsr.vars_dom y hy (by rw [e]; exact hx)
      refine ⟨y, Or.inl hy, ?_⟩
      rw [Subst.app_of_none (Subst.single_other _ hyx)]
      exact List.mem_singleton.mpr rfl

theorem WM.ex {x : Var} {τ : Ty} {G : Goal} {x' : Var}
    (h : WM D Δ ts τs (.ex x τ G)) (h₁ : x' ∉ Term.varsL ts) (h₂ : x' ≠ x)
    (h₃ : x' ∉ G.vars) : WM D Δ ts τs (G.subst (Subst.single x (.var x'))) := by
  obtain ⟨O, Γ, hU, hG, hts, _, _, hO⟩ := h.ex_core h₁ h₂ h₃
  exact ⟨O, Γ, hU, hG, hts, hO⟩

/-- *`member(u, V)`*: by its mode the second argument is a value, hence a set
value; each new goal `(u = vⱼ) . G` is typed by (p-unify) with the ground
side `vⱼ`, which marks the variables of `u` ground as (p-call) did. -/
theorem WM.member {u : Term} {vs : List Term} {G : Goal}
    (h : WM D Δ ts τs (.call .member [u, .setv vs] G)) :
    ∀ v, v ∈ vs → WM D Δ ts τs (.unify u v G) := by
  obtain ⟨O, Γ, hU, hG, hts, hO⟩ := h
  intro v hv
  cases hG with
  | call hq hG' =>
    obtain ⟨sig, hs, ha, e⟩ := hq
    obtain ⟨τ, rfl⟩ := hs
    cases ha with
    | cons hu _ ha' =>
      cases ha' with
      | cons hV _ ha'' =>
        cases ha''
        cases hV with
        | set hvs =>
          have hvτ : HasTy D Δ Ctx.empty v τ := hvs v hv
          have hvc : v.vars = [] := hvτ.closed
          have hgv : Γ.gr v := by
            intro x hx
            rw [hvc] at hx
            cases hx
          have e' : Γ.markEq u v = Γ.mark (Term.varsL [u]) := by
            rw [Ctx.markEq_of_ground (Or.inr hgv), hvc]
            rfl
          refine ⟨O, Γ, hU, .unify hu (hvτ.of_closed Γ) ?_, hts, hO⟩
          rw [e']
          rw [e] at hG'
          exact hG'

/-- S-MEMBER is never stuck: the set argument of a selected `member` call is
a set value. -/
theorem WM.member_shape {ū : List Term} {G : Goal} (h : WM D Δ ts τs (.call .member ū G)) :
    ∃ u vs, ū = [u, .setv vs] := by
  obtain ⟨O, Γ, hU, hG, _, _⟩ := h
  cases hG with
  | call hq hG' =>
    obtain ⟨sig, hs, ha, e⟩ := hq
    obtain ⟨τ, rfl⟩ := hs
    cases ha with
    | @cons _ _ _ u _ hu _ ha' =>
      cases ha' with
      | @cons _ _ _ V _ hV hgV ha'' =>
        cases ha''
        have hVc : ∀ x, x ∉ V.vars := by
          intro x hx
          exact hU.not_isG x (hgV rfl x hx)
        obtain ⟨vs, e, _⟩ := lemma9_set (hV.of_no_vars hVc Ctx.empty)
        exact ⟨u, vs, by rw [e]⟩

/-- A call at the head of the goal of a well-moded branch is a realized query. -/
theorem WM.call_realized {p : PredSym} {ū : List Term} {G : Goal}
    (h : WM D Δ ts τs (.call p ū G)) : Realized D Δ p ū := by
  obtain ⟨O, Γ, hU, hG, _, _⟩ := h
  cases hG with
  | call hq _ => exact ⟨Γ, _, hU, hq⟩

end Cases

/-- *Call of a declared predicate* (S-CALL): each clause is well-moded by the
standing hypotheses, so by parameter instantiation and pure composition
(Lemma 2ₚ(p)) `(Gᵢ ▹ G)[ȳᵢ ↦ ū']` is typed with the obligation of the
continuation; the body's own obligation is discharged at its exits, which is
where the continuation's assumption `Γ ⊕ g(out(ū'))` is met. -/
theorem WM.call {P : Program} (hP : P.Ok) {Δ : NCtx} {ts : List Term} {τs : List Ty}
    {p : Sym} {ū : List Term} {G : Goal} {cs : List (List Var × Goal)} {c : List Var × Goal}
    (h : WM P.D Δ ts τs (.call (.user p) ū G)) (hcs : P.predVariants p cs) (hc : c ∈ cs)
    (hfr : ∀ z, z ∈ c.1 ++ c.2.vars → z ∉ Term.varsL ts ∧ z ∉ Term.varsL ū ∧ z ∉ G.vars) :
    WM P.D Δ ts τs ((c.2 ▹ₚ G).subst (Subst.zip c.1 ū)) := by
  obtain ⟨O, Γ, hU, hG, hts, hO⟩ := h
  -- restrict the context to the variables of the branch
  let ks : List Var := Term.varsL ts ++ (Goal.call (.user p) ū G).vars
  have hGr : PTyped P.D Δ (fun y => y ∈ Term.varsL ts) (Γ.restrictL ks)
      (.call (.user p) ū G) :=
    (hG.anti_obl (O' := fun y => y ∈ Term.varsL ts) hO).restrictL
      (fun y hy => List.mem_append.mpr (Or.inr hy))
      (fun y hy => List.mem_append.mpr (Or.inl hy))
  have htsr : TyL P.D Δ (Γ.restrictL ks) ts τs :=
    hts.restrictL (fun y hy => List.mem_append.mpr (Or.inl hy))
  -- the variables of the variant are outside the restricted context
  have hfrΓ : ∀ z, z ∈ c.1 ++ c.2.vars → Γ.restrictL ks z = none := by
    intro z hz
    refine Ctx.restrictL_of_not_mem (fun hmem => ?_)
    obtain ⟨f₁, f₂, f₃⟩ := hfr z hz
    rcases List.mem_append.mp hmem with hm | hm
    · exact f₁ hm
    · rcases Goal.mem_vars_call.mp hm with hm | hm
      · exact f₂ hm
      · exact f₃ hm
  have hbvG : ∀ y, y ∈ G.bv → Γ.restrictL ks y = none := fun y hy =>
    hGr.bv_fresh y (Goal.mem_bv_call hy)
  cases hGr with
  | call hq hG' =>
    obtain ⟨sig, hs, ha, e⟩ := hq
    have hs' : P.D.predSig p = some sig := hs
    obtain ⟨sig', hsig', hall⟩ := hP.pureOk p cs hcs
    have esig : sig' = sig := Option.some.inj (hsig'.symm.trans hs')
    rw [esig] at hall
    have hok : PureClauseOk P.D sig c.1 c.2 := hall c hc
    -- the body of the clause, instantiated
    have hB : PTyped P.D Δ (qparamObl sig c.1) (qparamCtx sig c.1) c.2 :=
      hok.typed.weaken (fun n σ hn => by rw [NCtx.empty_apply] at hn; cases hn)
        (Ctx.Le.refl _) hok.typed.bv_fresh
    have hθ : SubstTyped P.D Δ (qparamCtx sig c.1) (Subst.zip c.1 ū) (Γ.restrictL ks) :=
      qzip_typed ha c.1
    have hBθ : PTyped P.D Δ ((qparamObl sig c.1).act (Subst.zip c.1 ū)) (Γ.restrictL ks)
        (c.2.subst (Subst.zip c.1 ū)) :=
      hB.subst_gen hθ (fun y hy =>
        hfrΓ y (List.mem_append.mpr (Or.inr (Goal.mem_vars_of_mem_bv hy))))
    -- composition with the continuation
    have hcomp : PTyped P.D Δ (fun y => y ∈ Term.varsL ts) (Γ.restrictL ks)
        ((c.2.subst (Subst.zip c.1 ū)) ▹ₚ G) := by
      refine lemma2p_p_strong hBθ (fun Γl hl hg => ?_)
      have hnd : (c.2.subst (Subst.zip c.1 ū)).bv.Nodup := hBθ.bv_nodup
      obtain ⟨hle, hdom⟩ := hl.le_dom hnd hBθ.bv_fresh
      have hle₁ : ((Γ.restrictL ks).mark (Term.varsL (qOuts sig ū))).Le Γl :=
        hle.mark_left (fun y hy _ => hg y (qOuts_covered ha c.1 hok.arity hok.linear y hy))
      rw [e] at hG'
      refine hG'.weaken (NCtx.Le.refl Δ) hle₁ (fun y hy => ?_)
      cases hΓl : Γl y with
      | none => rfl
      | some v =>
        exfalso
        rcases hdom y (by rw [hΓl]; exact Option.some_ne_none v) with h₁ | h₂
        · exact h₁ (hbvG y hy)
        · rw [Goal.bv_subst] at h₂
          exact (hfr y (List.mem_append.mpr (Or.inr (Goal.mem_vars_of_mem_bv h₂)))).2.2
            (Goal.mem_vars_of_mem_bv hy)
    have ethread : (c.2 ▹ₚ G).subst (Subst.zip c.1 ū) = (c.2.subst (Subst.zip c.1 ū)) ▹ₚ G := by
      refine Goal.thread_subst G c.2 (Subst.zip c.1 ū) (fun θ' hθ' => ?_)
      refine Goal.subst_eq_self G θ' (fun y hy => ?_)
      cases hθy : θ' y with
      | none => rfl
      | some v =>
        exfalso
        have hmem : y ∈ c.1 :=
          Subst.zip_dom c.1 ū y (hθ' y (by rw [hθy]; exact Option.some_ne_none v))
        exact (hfr y (List.mem_append.mpr (Or.inl hmem))).2.2 hy
    rw [ethread]
    exact ⟨_, Γ.restrictL ks, hU.restrictL, hcomp, htsr, fun y hy => hy⟩

/-! ### Lemma 5 (a) to (d) -/

section Lemma5

variable {P : Program} {Δ : NCtx} {ū : List Term} {τs : List Ty}

/-- **Lemma 5(a) (root).** The root branch `⟨tup(ū), p(ū) . 0⟩` of a realized
query is well-moded, with `O = vars(ū)`. -/
theorem lemma5_a {D : Decls} {p : PredSym} (hr : Realized D Δ p ū) :
    ∃ sig, HasPredSig D p sig ∧ WellModed D Δ ū (sig.map Prod.snd) (rootBranch p ū) := by
  obtain ⟨Γ, Γ₁, hU, hq⟩ := hr
  have hg := hq.vars_ground
  obtain ⟨sig, hs, ha, e⟩ := hq
  exact ⟨sig, hs, ⟨fun x => x ∈ Term.varsL ū, Γ, hU, .call ⟨sig, hs, ha, e⟩ (.nil hg),
    TyL.of_qargs ha, fun _ hx => hx⟩, Subst.empty, (Term.substL_empty ū).symm⟩

/-- **Lemma 5(b) (preservation).** Every branch that an S-rule puts in the
place of a well-moded branch is well-moded, for every choice of mgu
representative and of fresh names; the rest of the stack is untouched. -/
theorem lemma5_b (hP : P.Ok) (hmgu : MguTyped P.D) {b : Branch} {Ξ Ξ' : Stack}
    (hb : WellModed P.D Δ ū τs b) (hstep : SStep P (b :: Ξ) Ξ') :
    ∃ bs : List Branch, Ξ' = bs ++ Ξ ∧ ∀ b', b' ∈ bs → WellModed P.D Δ ū τs b' := by
  obtain ⟨hwm, σ, hσ⟩ := hb
  cases hstep with
  | @unify r t₁ t₂ G _ η hη =>
    refine ⟨[(Term.substL η r, G.subst η)], rfl, fun b' hb' => ?_⟩
    rw [List.mem_singleton.mp hb']
    refine ⟨WM.unify hmgu hwm hη, σ.comp η, ?_⟩
    have hσ' : r = Term.substL σ ū := hσ
    show Term.substL η r = Term.substL (σ.comp η) ū
    rw [hσ', Term.substL_comp]
  | fail _ => exact ⟨[], rfl, fun b' hb' => by cases hb'⟩
  | @ex r x τ G _ x' h₁ h₂ h₃ =>
    refine ⟨[(r, G.subst (Subst.single x (.var x')))], rfl, fun b' hb' => ?_⟩
    rw [List.mem_singleton.mp hb']
    exact ⟨WM.ex hwm h₁ h₂ h₃, σ, hσ⟩
  | @call r p ū' G _ cs hcs hfr =>
    refine ⟨cs.map (fun c => (r, (c.2 ▹ₚ G).subst (Subst.zip c.1 ū'))), rfl, fun b' hb' => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb'
    refine ⟨WM.call hP hwm hcs hc (fun z hz => ?_), σ, hσ⟩
    have hz' := hfr c hc z hz
    refine ⟨fun hm => hz' ?_, fun hm => hz' ?_, fun hm => hz' ?_⟩
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hm)))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hm)))
    · exact List.mem_append.mpr (Or.inr hm)
  | @member r u vs G _ =>
    refine ⟨vs.map (fun v => (r, Goal.unify u v G)), rfl, fun b' hb' => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb'
    exact ⟨WM.member hwm v hv, σ, hσ⟩

/-- Lemma 5(b) for a whole stack. -/
theorem lemma5_b_stack (hP : P.Ok) (hmgu : MguTyped P.D) {Ξ Ξ' : Stack}
    (hΞ : ∀ b, b ∈ Ξ → WellModed P.D Δ ū τs b) (hstep : SStep P Ξ Ξ') :
    ∀ b, b ∈ Ξ' → WellModed P.D Δ ū τs b := by
  cases Ξ with
  | nil => cases hstep
  | cons b₀ Ξ₀ =>
    obtain ⟨bs, e, hbs⟩ := lemma5_b hP hmgu (hΞ b₀ (List.mem_cons.mpr (Or.inl rfl))) hstep
    intro b hb
    rw [e] at hb
    rcases List.mem_append.mp hb with h | h
    · exact hbs b h
    · exact hΞ b (List.mem_cons.mpr (Or.inr h))

/-- **Lemma 5(c) (nodes).** Every node of the search tree of a well-moded
root is well-moded, by induction on the length of its path. No stack and no
traversal order is involved. -/
theorem lemma5_c (hP : P.Ok) (hmgu : MguTyped P.D) {b₀ b : Branch} {π : List Nat}
    (hroot : WellModed P.D Δ ū τs b₀) (hn : Node P b₀ π b) : WellModed P.D Δ ū τs b := by
  induction hn with
  | root => exact hroot
  | @child π b i b' _ hc ih =>
    obtain ⟨Ξ', hs, hi⟩ := hc
    obtain ⟨bs, e, hbs⟩ := lemma5_b hP hmgu ih hs
    have hmem : b' ∈ Ξ' := List.mem_of_getElem? hi
    rw [e] at hmem
    rcases List.mem_append.mp hmem with h | h
    · exact hbs b' h
    · cases h

/-- **Lemma 5(d) (finite iterator prefixes).** Every entry of every stack
reached by a finite sequence of search moves is well-moded. -/
theorem lemma5_d (hP : P.Ok) (hmgu : MguTyped P.D) {Ξ₀ Ξ : Stack}
    (h₀ : ∀ b, b ∈ Ξ₀ → WellModed P.D Δ ū τs b) (hm : Star (Move P) Ξ₀ Ξ) :
    ∀ b, b ∈ Ξ → WellModed P.D Δ ū τs b := by
  induction hm with
  | refl => exact h₀
  | tail _ hmove ih =>
    cases hmove with
    | step hs => exact lemma5_b_stack hP hmgu ih hs
    | pop => exact fun b hb => ih b (List.mem_cons.mpr (Or.inr hb))

/-- Lemma 5(d), for an answer among the entries: `r` is ground and typed. -/
theorem lemma5_d_answer {D : Decls} {r : List Term} (h : WellModed D Δ ū τs (r, .nil)) :
    (∀ x, x ∉ Term.varsL r) ∧ TyL D Δ Ctx.empty r τs :=
  ⟨h.1.nil_closed, h.1.nil_typed⟩

/-- Lemma 5(d), for the answer substitution: `η_r` maps every variable of
`ū` to a variable-free term. -/
theorem lemma5_d_subst {r : List Term} {η : Subst} (hr : ∀ x, x ∉ Term.varsL r)
    (hη : IsMgu η ū r) : ∀ x, x ∈ Term.varsL ū → ∀ z, z ∉ (η.app x).vars := by
  intro x hx z hz
  have hmem : z ∈ Term.varsL (Term.substL η ū) := (Term.mem_varsL_substL ū).mpr ⟨x, hx, hz⟩
  rw [hη.unif] at hmem
  obtain ⟨y, hy, _⟩ := (Term.mem_varsL_substL r).mp hmem
  exact hr y hy

/-- The invariant of the reference traversal that the consumers of §3.5 use:
every entry of the stack is well-moded, and every yielded substitution is the
answer substitution of a ground, well-typed instance of `tup(ū)`. -/
theorem Trav.inv (hP : P.Ok) (hmgu : MguTyped P.D) {p : PredSym}
    (hroot : WellModed P.D Δ ū τs (rootBranch p ū)) {c : IterCfg} (h : Trav P p ū c) :
    (∀ b, b ∈ c.1 → WellModed P.D Δ ū τs b) ∧
      ∀ η, η ∈ c.2 → ∃ r, IsMgu η ū r ∧ (∀ x, x ∉ Term.varsL r) ∧
        TyL P.D Δ Ctx.empty r τs := by
  induction h with
  | refl =>
    refine ⟨fun b hb => ?_, fun η hη => by cases hη⟩
    rw [List.mem_singleton.mp hb]
    exact hroot
  | tail _ hstep ih =>
    cases hstep with
    | step hs => exact ⟨lemma5_b_stack hP hmgu ih.1 hs, ih.2⟩
    | @yield r Ξ Y η hη =>
      have hans := lemma5_d_answer (ih.1 (r, .nil) (List.mem_cons.mpr (Or.inl rfl)))
      refine ⟨fun b hb => ih.1 b (List.mem_cons.mpr (Or.inr hb)), fun η' hη' => ?_⟩
      rcases List.mem_append.mp hη' with h | h
      · exact ih.2 η' h
      · rw [List.mem_singleton.mp h]
        exact ⟨r, hη, hans.1, hans.2⟩

/-- Lemma 5(c) and (d) for a realized query, from the root of (a). -/
theorem lemma5_trav (hP : P.Ok) (hmgu : MguTyped P.D) {p : PredSym}
    (hr : Realized P.D Δ p ū) {c : IterCfg} (h : Trav P p ū c) :
    ∃ sig, HasPredSig P.D p sig ∧
      (∀ b, b ∈ c.1 → WellModed P.D Δ ū (sig.map Prod.snd) b) ∧
      ∀ η, η ∈ c.2 → ∃ r, IsMgu η ū r ∧ (∀ x, x ∉ Term.varsL r) ∧
        TyL P.D Δ Ctx.empty r (sig.map Prod.snd) := by
  obtain ⟨sig, hs, hroot⟩ := lemma5_a hr
  exact ⟨sig, hs, Trav.inv hP hmgu hroot h⟩

/-! #### Lemma 5 (b) to (d) without the hypothesis `MguTyped`

`MguTyped` is proved (`mguTyped`, in `Unify`). The statements above keep it as
a premise; these are the same statements with it discharged. -/

theorem lemma5_b' (hP : P.Ok) {b : Branch} {Ξ Ξ' : Stack}
    (hb : WellModed P.D Δ ū τs b) (hstep : SStep P (b :: Ξ) Ξ') :
    ∃ bs : List Branch, Ξ' = bs ++ Ξ ∧ ∀ b', b' ∈ bs → WellModed P.D Δ ū τs b' :=
  lemma5_b hP (mguTyped P.D) hb hstep

theorem lemma5_b_stack' (hP : P.Ok) {Ξ Ξ' : Stack}
    (hΞ : ∀ b, b ∈ Ξ → WellModed P.D Δ ū τs b) (hstep : SStep P Ξ Ξ') :
    ∀ b, b ∈ Ξ' → WellModed P.D Δ ū τs b :=
  lemma5_b_stack hP (mguTyped P.D) hΞ hstep

theorem lemma5_c' (hP : P.Ok) {b₀ b : Branch} {π : List Nat}
    (hroot : WellModed P.D Δ ū τs b₀) (hn : Node P b₀ π b) : WellModed P.D Δ ū τs b :=
  lemma5_c hP (mguTyped P.D) hroot hn

theorem lemma5_d' (hP : P.Ok) {Ξ₀ Ξ : Stack}
    (h₀ : ∀ b, b ∈ Ξ₀ → WellModed P.D Δ ū τs b) (hm : Star (Move P) Ξ₀ Ξ) :
    ∀ b, b ∈ Ξ → WellModed P.D Δ ū τs b :=
  lemma5_d hP (mguTyped P.D) h₀ hm

theorem Trav.inv' (hP : P.Ok) {p : PredSym}
    (hroot : WellModed P.D Δ ū τs (rootBranch p ū)) {c : IterCfg} (h : Trav P p ū c) :
    (∀ b, b ∈ c.1 → WellModed P.D Δ ū τs b) ∧
      ∀ η, η ∈ c.2 → ∃ r, IsMgu η ū r ∧ (∀ x, x ∉ Term.varsL r) ∧
        TyL P.D Δ Ctx.empty r τs :=
  Trav.inv hP (mguTyped P.D) hroot h

theorem lemma5_trav' (hP : P.Ok) {p : PredSym}
    (hr : Realized P.D Δ p ū) {c : IterCfg} (h : Trav P p ū c) :
    ∃ sig, HasPredSig P.D p sig ∧
      (∀ b, b ∈ c.1 → WellModed P.D Δ ū (sig.map Prod.snd) b) ∧
      ∀ η, η ∈ c.2 → ∃ r, IsMgu η ū r ∧ (∀ x, x ∉ Term.varsL r) ∧
        TyL P.D Δ Ctx.empty r (sig.map Prod.snd) :=
  lemma5_trav hP (mguTyped P.D) hr h

end Lemma5

/-! ### Lemma 5(e): path witnesses -/

section History

variable {P : Program} {Δ : NCtx} {τs : List Ty}

theorem substH_fst (η : Subst) (h : List (Term × Ty)) :
    (substH η h).map Prod.fst = Term.substL η (h.map Prod.fst) := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    show e.1.subst η :: (substH η h).map Prod.fst =
      e.1.subst η :: Term.substL η (h.map Prod.fst)
    rw [ih]

theorem substH_snd (η : Subst) (h : List (Term × Ty)) :
    (substH η h).map Prod.snd = h.map Prod.snd := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    show e.2 :: (substH η h).map Prod.snd = e.2 :: h.map Prod.snd
    rw [ih]

theorem Term.substL_append (η : Subst) (ts us : List Term) :
    Term.substL η (ts ++ us) = Term.substL η ts ++ Term.substL η us := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    show t.subst η :: Term.substL η (ts ++ us) = t.subst η :: (Term.substL η ts ++ Term.substL η us)
    rw [ih]

/-- **Lemma 5(e1), the step.** The invariant of a branch with history is kept
by every step along a path: S-EXISTS adds `x'` to `h`, to `O` and to `Γ` at
its declared type; S-UNIFY turns `O` into `Oη`, which contains `vars(hη)`,
and keeps the entries typed; S-CALL and S-MEMBER keep `O` and `h`. -/
theorem lemma5_e1_step (hP : P.Ok) (hmgu : MguTyped P.D) {b b' : HBranch}
    (hb : WellModedH P.D Δ τs b) (hc : HChild P b b') : WellModedH P.D Δ τs b' := by
  cases hc with
  | @unify r h t₁ t₂ G η hη =>
    have hwm : WM P.D Δ (r ++ h.map Prod.fst) (τs ++ h.map Prod.snd) (.unify t₁ t₂ G) := hb
    have h' := WM.unify hmgu hwm hη
    show WM P.D Δ (Term.substL η r ++ (substH η h).map Prod.fst)
      (τs ++ (substH η h).map Prod.snd) (G.subst η)
    rw [substH_fst, substH_snd, ← Term.substL_append]
    exact h'
  | @ex r h x τ G x' h₁ h₂ h₃ h₄ =>
    have hwm : WM P.D Δ (r ++ h.map Prod.fst) (τs ++ h.map Prod.snd) (.ex x τ G) := hb
    have hfr : x' ∉ Term.varsL (r ++ h.map Prod.fst) := fun hm =>
      (Term.mem_varsL_append.mp hm).elim h₁ h₂
    obtain ⟨O, Γ, hU, hG, hts, hvar, hOx', hO⟩ := hwm.ex_core hfr h₃ h₄
    show WM P.D Δ (r ++ (h ++ [(Term.var x', τ)]).map Prod.fst)
      (τs ++ (h ++ [(Term.var x', τ)]).map Prod.snd) (G.subst (Subst.single x (.var x')))
    rw [List.map_append, List.map_append, ← List.append_assoc, ← List.append_assoc]
    refine ⟨O, Γ, hU, hG, hts.append (.cons hvar .nil), fun y hy => ?_⟩
    rcases Term.mem_varsL_append.mp hy with hy | hy
    · exact hO y hy
    · have hy' : y ∈ [x'] ++ ([] : List Var) := hy
      rcases List.mem_append.mp hy' with hy' | hy'
      · rw [List.mem_singleton.mp hy']
        exact hOx'
      · cases hy'
  | @call r h p ū G cs c hcs hfr hc =>
    have hwm : WM P.D Δ (r ++ h.map Prod.fst) (τs ++ h.map Prod.snd)
        (.call (.user p) ū G) := hb
    show WM P.D Δ (r ++ h.map Prod.fst) (τs ++ h.map Prod.snd)
      ((c.2 ▹ₚ G).subst (Subst.zip c.1 ū))
    refine WM.call hP hwm hcs hc (fun z hz => ?_)
    have hz' := hfr c hc z hz
    refine ⟨fun hm => hz' ?_, fun hm => hz' ?_, fun hm => hz' ?_⟩
    · rcases Term.mem_varsL_append.mp hm with hm | hm
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
          (Or.inl (List.mem_append.mpr (Or.inl hm)))))
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
          (Or.inl (List.mem_append.mpr (Or.inr hm)))))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hm)))
    · exact List.mem_append.mpr (Or.inr hm)
  | @member r h u vs G v hv =>
    have hwm : WM P.D Δ (r ++ h.map Prod.fst) (τs ++ h.map Prod.snd)
        (.call .member [u, .setv vs] G) := hb
    exact WM.member hwm v hv

/-- **Lemma 5(e1) (invariant).** The node at the end of any finite path has a
history with `O;Γ;Δ ⊢ₚ G`, `vars(r) ∪ vars(h) ⊆ O`, and every entry of `h`
typed under `Γ;Δ` at the declared type of its variable. -/
theorem lemma5_e1 (hP : P.Ok) (hmgu : MguTyped P.D) {b₀ b : HBranch}
    (hroot : WellModedH P.D Δ τs b₀) (hpath : Star (HChild P) b₀ b) :
    WellModedH P.D Δ τs b := by
  induction hpath with
  | refl => exact hroot
  | tail _ hc ih => exact lemma5_e1_step hP hmgu ih hc

/-- `lemma5_e1_step` without the hypothesis `MguTyped` (proved: `mguTyped`). -/
theorem lemma5_e1_step' (hP : P.Ok) {b b' : HBranch}
    (hb : WellModedH P.D Δ τs b) (hc : HChild P b b') : WellModedH P.D Δ τs b' :=
  lemma5_e1_step hP (mguTyped P.D) hb hc

/-- `lemma5_e1` without the hypothesis `MguTyped` (proved: `mguTyped`). -/
theorem lemma5_e1' (hP : P.Ok) {b₀ b : HBranch}
    (hroot : WellModedH P.D Δ τs b₀) (hpath : Star (HChild P) b₀ b) :
    WellModedH P.D Δ τs b :=
  lemma5_e1 hP (mguTyped P.D) hroot hpath

/-- Lemma 5(e1) at the root: `h = vars(ū)`, each variable at its type. -/
theorem lemma5_e1_root {D : Decls} {p : PredSym} {ū : List Term} {Γ Γ₁ : Ctx} (hU : Γ.AllU)
    (hq : Query D Δ Γ p ū Γ₁) (h₀ : List (Var × Ty))
    (hh : ∀ e, e ∈ h₀ → e.1 ∈ Term.varsL ū ∧ Γ.HasType e.1 e.2) :
    ∃ sig, HasPredSig D p sig ∧
      WellModedH D Δ (sig.map Prod.snd)
        (ū, h₀.map (fun e => (Term.var e.1, e.2)), .call p ū .nil) := by
  have hg := hq.vars_ground
  obtain ⟨sig, hs, ha, e⟩ := hq
  refine ⟨sig, hs, fun x => x ∈ Term.varsL ū, Γ, hU, .call ⟨sig, hs, ha, e⟩ (.nil hg), ?_, ?_⟩
  · refine (TyL.of_qargs ha).append ?_
    clear hg e ha hs
    induction h₀ with
    | nil => exact .nil
    | cons e₀ h₀ ih =>
      obtain ⟨_, m, hm⟩ := hh e₀ (List.mem_cons.mpr (Or.inl rfl))
      exact .cons (.var hm) (ih (fun e he => hh e (List.mem_cons.mpr (Or.inr he))))
  · intro x hx
    rcases Term.mem_varsL_append.mp hx with hx | hx
    · exact hx
    · obtain ⟨t, ht, hxt⟩ := Term.mem_varsL.mp hx
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp ht
      obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp he₀
      have hx' : x ∈ [e₁.1] := hxt
      rw [List.mem_singleton.mp hx']
      exact (hh e₁ he₁).1

/-- **Lemma 5(e2) (grounding at a success leaf).** If the path ends in a
success leaf `⟨r ; h ; 0⟩`, then `O = ∅`: `r` and `h` are variable-free, and
every introduction on the path has received a value of its own type. -/
theorem lemma5_e2 {D : Decls} {r : List Term} {h : List (Term × Ty)}
    (hb : WellModedH D Δ τs (r, h, .nil)) :
    (∀ x, x ∉ Term.varsL r) ∧ (∀ x, x ∉ Term.varsL (h.map Prod.fst)) ∧
      TyL D Δ Ctx.empty (r ++ h.map Prod.fst) (τs ++ h.map Prod.snd) := by
  have hwm : WM D Δ (r ++ h.map Prod.fst) (τs ++ h.map Prod.snd) .nil := hb
  have hc := hwm.nil_closed
  exact ⟨fun x hx => hc x (Term.mem_varsL_append.mpr (Or.inl hx)),
    fun x hx => hc x (Term.mem_varsL_append.mpr (Or.inr hx)), hwm.nil_typed⟩

end History

/-! ### Lemma 6(b): answers -/

/-- **Lemma 6(b), the answer substitution.** At an answer the first component
`r` is ground, and the answer substitution `η_r = mgu(tup(ū), r)` is then
determined uniquely: two representatives are equal as substitutions. -/
theorem lemma6_b_answer {ū r : List Term} {η₁ η₂ : Subst} (hr : ∀ x, x ∉ Term.varsL r)
    (h₁ : IsMgu η₁ ū r) (h₂ : IsMgu η₂ ū r) : η₁ = η₂ := by
  funext x
  by_cases hx : x ∈ Term.varsL ū
  · -- both images are variable-free and each unifier is an instance of the other
    have c₁ := lemma5_d_subst hr h₁ x hx
    have c₂ := lemma5_d_subst hr h₂ x hx
    have e : (η₁.app x).subst η₂ = η₂.app x := h₁.mg η₂ h₂.unif x
    rw [Term.subst_eq_self (fun z hz => absurd hz (c₁ z))] at e
    cases hη₁ : η₁ x with
    | none =>
      exfalso
      rw [Subst.app_of_none hη₁] at c₁
      exact c₁ x (List.mem_singleton.mpr rfl)
    | some t₁ =>
      cases hη₂ : η₂ x with
      | none =>
        exfalso
        rw [Subst.app_of_none hη₂] at c₂
        exact c₂ x (List.mem_singleton.mpr rfl)
      | some t₂ =>
        rw [Subst.app_of_some hη₁, Subst.app_of_some hη₂] at e
        rw [e]
  · have n₁ : η₁ x = none := by
      cases hη : η₁ x with
      | none => rfl
      | some t =>
        exfalso
        rcases h₁.dom x (by rw [hη]; exact Option.some_ne_none t) with h | h
        · exact hx h
        · exact hr x h
    have n₂ : η₂ x = none := by
      cases hη : η₂ x with
      | none => rfl
      | some t =>
        exfalso
        rcases h₂.dom x (by rw [hη]; exact Option.some_ne_none t) with h | h
        · exact hx h
        · exact hr x h
    rw [n₁, n₂]

/-- **Lemma 6(b), `≐` on answers.** A renaming, and indeed any substitution,
is the identity on a ground first component. -/
theorem lemma6_b_ground {r : List Term} (hr : ∀ x, x ∉ Term.varsL r) (π : Subst) :
    Term.substL π r = r :=
  Term.substL_eq_self (fun x hx => absurd hx (hr x))

end StreamLog
