/-
StreamLog v0.13, §4.3: Corollary 1.1 (ground outputs on normal return) for v0.13, for tracked
executions.

The proof is that of `Corollary11`: the invariant of the sketch, `CInv`, holds after every step
of the calling task (`TGood13.own`) and survives the steps of the others (`TGood13.other`, by
Theorem 1 of v0.13). The new cases:

* a receive of a message with capabilities (`CInv.recvCaps`): the value step of v0.12, then the
  capability substitution (`Typed.csubst_gen'` with `recv_image`). The received futures are not
  in the body's promise context already: what the body owns, the task owns
  (`CInv.owned_by_task`), and the message was their only owner;
* a send with capabilities, a group (`CInv.sendV`, `CInv.group`): capabilities leave;
* a channel with ends (`CInv.newce`): the world gains three names;
* the end of a stream read by `on`: the else branch, typed under the same contexts;
* settling: the world, the promise contexts and the tasks stay (`settle_wt`).

Hypotheses: those of Theorem 1 of v0.13, `P.Ok` and `P.OutcomesTyped`, and the entry
configuration of the corollary. The entry state is well-typed (§4.1).
-/
import StreamLog.RegressionC11v13
import StreamLog.Preservation13

namespace StreamLog

/-! ### The invariant for the forms of v0.13 -/

/-- `▹` keeps the free capabilities of the body. -/
theorem Proc.fcaps_sub_thread (Q : Proc) (w : Cap) :
    ∀ (B : Proc), w ∈ B.fcaps → w ∈ (B ▹ Q).fcaps
  | .nil, h => absurd h List.not_mem_nil
  | .act a B, h => by
    have h' : w ∈ a.caps ++ B.fcaps := h
    show w ∈ a.caps ++ (B ▹ Q).fcaps
    rcases List.mem_append.mp h' with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (Proc.fcaps_sub_thread Q w B h)
  | .ite _ _ B₁ B₂, h => by
    have h' : w ∈ B₁.fcaps ++ B₂.fcaps := h
    show w ∈ (B₁ ▹ Q).fcaps ++ (B₂ ▹ Q).fcaps
    rcases List.mem_append.mp h' with h | h
    · exact List.mem_append_left _ (Proc.fcaps_sub_thread Q w B₁ h)
    · exact List.mem_append_right _ (Proc.fcaps_sub_thread Q w B₂ h)
  | .par _ _, h => h
  | .newc _ _ _ B, h => Proc.fcaps_sub_thread Q w B h
  | .newf φ _ B, h => by
    have h' : w ∈ B.fcaps.filter (fun w => w ≠ .fut φ) := h
    show w ∈ (B ▹ Q).fcaps.filter (fun w => w ≠ .fut φ)
    rw [List.mem_filter] at h' ⊢
    exact ⟨Proc.fcaps_sub_thread Q w B h'.1, h'.2⟩
  | .ex _ _ B, h => Proc.fcaps_sub_thread Q w B h
  | .recvc _ _ ys B, h => by
    have h' : w ∈ B.fcaps.filter (fun w => w ∉ ys.map Cap.pvar) := h
    show w ∈ (B ▹ Q).fcaps.filter (fun w => w ∉ ys.map Cap.pvar)
    rw [List.mem_filter] at h' ⊢
    exact ⟨Proc.fcaps_sub_thread Q w B h'.1, h'.2⟩
  | .on _ _ ys B₁ B₂, h => by
    have h' : w ∈ B₁.fcaps.filter (fun w => w ∉ ys.map Cap.pvar) ++ B₂.fcaps := h
    show w ∈ (B₁ ▹ Q).fcaps.filter (fun w => w ∉ ys.map Cap.pvar) ++ (B₂ ▹ Q).fcaps
    rcases List.mem_append.mp h' with h | h
    · refine List.mem_append_left _ ?_
      rw [List.mem_filter] at h ⊢
      exact ⟨Proc.fcaps_sub_thread Q w B₁ h.1, h.2⟩
    · exact List.mem_append_right _ (Proc.fcaps_sub_thread Q w B₂ h)
  | .newce _ _ _ _ _ B, h => Proc.fcaps_sub_thread Q w B h

section Views

variable {D : Decls} {O : VSet} {Δ : NCtx} {Γ : Ctx} {Pi : PCtx}

/-- The binder of a typed receive form is not in the context. -/
theorem Typed.recvView_fresh {Q₀ Q : Proc} {k : Term} {x : Var} {ys : List Var}
    (h : Typed D O Γ Δ Pi Q₀) (hv : Q₀.recvView = some (k, x, ys, Q)) : Γ x = none := by
  cases Q₀ with
  | act a Q' =>
    cases a with
    | recv k' x' =>
      simp only [Proc.recvView, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hv
      cases h with
      | recv _ _ hx _ _ _ => exact hx
    | _ => simp [Proc.recvView] at hv
  | recvc k' x' ys' Q' =>
    simp only [Proc.recvView, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hv
    cases h with
    | recvc _ _ hx _ _ _ _ _ _ => exact hx
  | _ => simp [Proc.recvView] at hv

theorem Typed.on_fresh {k : Term} {x : Var} {ys : List Var} {Q₁ Q₂ : Proc}
    (h : Typed D O Γ Δ Pi (.on k x ys Q₁ Q₂)) : Γ x = none := by
  cases h with
  | on _ _ hx _ _ _ _ _ _ _ => exact hx

end Views

section CInv13

variable {P : Program} {xs : List Var} {τs : List Ty} {outs : List Term} {Δ : NCtx}
  {Pi : PCtx} {r : List Term}

/-- What the body owns, the task owns: the futures in the body's promise context are in that
of the represented process. -/
theorem CInv.owned_by_task {B Q : Proc} (h : CInv P.D xs τs outs Δ Pi r B) {Γ : Ctx}
    {Pi' : PCtx} (ht : Typed P.D VSet.empty Γ Δ Pi' (B ▹ Q)) {w : Cap} (hw : Pi w ≠ none) :
    Pi' w ≠ none := by
  obtain ⟨_, _, hty, _⟩ := h
  exact (lemma2_iii ht w).mp (Proc.fcaps_sub_thread Q w B ((lemma2_iii hty w).mpr hw))

/-- (R-SEND), (R-OUT): the capabilities leave with the message. -/
theorem CInv.sendV {k t : Term} {ws : List Cap} {B₀ B : Proc}
    (h : CInv P.D xs τs outs Δ Pi r B₀) (hv : B₀.sendView = some (k, t, ws, B)) :
    CInv P.D xs τs outs Δ (Pi.eraseL ws) r B := by
  obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := h
  obtain ⟨_, _, _, _, _, _, _, hQ⟩ := hty.sendView_inv hv
  refine ⟨Γ, hU, hQ, hr, fun y => ?_, fun c hc => hfut c (PCtx.eraseL_ne_none hc)⟩
  unfold PCtx.eraseL
  split <;> simp [hpv]

/-- (R-GROUP): the capability of the group and those of the call leave. -/
theorem CInv.group {w : Cap} {q : Ref} {es : List Actual} {B : Proc}
    (h : CInv P.D xs τs outs Δ Pi r (.act (.group w q es) B)) :
    ∃ ws : List Cap, CInv P.D xs τs outs Δ (Pi.eraseL ws) r B := by
  obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := h
  cases hty with
  | group _ _ _ _ _ _ _ hQ =>
    refine ⟨_, Γ, hU, hQ, hr, fun y => ?_, fun c hc => hfut c (PCtx.eraseL_ne_none hc)⟩
    unfold PCtx.eraseL
    split <;> simp [hpv]

/-- (R-NEWC) with ends: the world gains the channel and its ends. -/
theorem CInv.newce {c cp cm : Name} {τ : Ty} {κ : Nat} {B : Proc}
    (h : CInv P.D xs τs outs Δ Pi r (.newce c cp cm τ κ B)) :
    Δ.Le (chanWorld Δ c τ (some (cp, cm))) ∧
      CInv P.D xs τs outs (chanWorld Δ c τ (some (cp, cm))) Pi r B := by
  obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := h
  cases hty with
  | newce hc hcp hcm d₁ d₂ d₃ hQ =>
    have hle := (chanWorld_facts (μ := τ) (e := some (cp, cm)) hc
      (fun _ _ e => by cases e; exact ⟨hcp, hcm, d₁, d₂, d₃⟩)).1
    refine ⟨hle, Γ, hU, hQ,
      hr.mono (fun t τ ht => ht.weaken_names (fun n σ hn => hle n σ hn)), hpv, fun d hd hn => ?_⟩
    obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.mp (hfut d hd)
    rw [hle d σ hσ] at hn
    cases hn

/-- (R-RECV), (R-ON-RECV): the value for the binder, which the tuple does not have, and the
capabilities for the promise binders; their futures are new to the body. -/
theorem CInv.recvCaps (hxs : ∀ x, x ∈ Term.varsL outs → x ∈ xs) (hlen : xs.length = r.length)
    {Γ : Ctx} (hU : Γ.AllU) {x : Var} {ys : List Var} {τ : Ty} {σs : List Ty} {B : Proc}
    {m : Msg} (hx : Γ x = none)
    (hQ : Typed P.D (Obl xs outs r) (Γ.ext x τ .g) Δ (Pi.insL ((ys.map Cap.pvar).zip σs)) B)
    (hr : TyL P.D Δ Γ r τs) (hpv : ∀ y, Pi (.pvar y) = none)
    (hfut : ∀ c, Pi (.fut c) ≠ none → Δ c ≠ none) (hv : HasTy P.D Δ Ctx.empty m.v τ)
    (hnd : ys.Nodup) (hys : ys.length = σs.length) (hcnd : m.caps.Nodup)
    (hcl : m.caps.length = σs.length)
    (hz : ∀ φ σ, (φ, σ) ∈ m.caps.zip σs → Δ φ = some (.fut σ))
    (hnew : ∀ φ, φ ∈ m.caps → Pi (.fut φ) = none) :
    CInv P.D xs τs outs Δ (Pi.insL ((m.caps.map Cap.fut).zip σs))
      (Term.substL (Subst.single x m.v) r) (recvCont x ys m B) := by
  have hxr : x ∉ Term.varsL r := fun hm => hr.vars_dom x hm hx
  have e : Term.substL (Subst.single x m.v) r = r := Term.substL_eq_self (fun z hz => by
    have hzx : z ≠ x := fun e => hxr (e ▸ hz)
    simp [Subst.single, hzx])
  rw [e]
  have hdom : ∀ c, Pi.insL ((m.caps.map Cap.fut).zip σs) (.fut c) ≠ none → Δ c ≠ none := by
    intro c hc
    obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.mp hc
    rcases PCtx.insL_some hσ with h' | h'
    · obtain ⟨φ, e', hz'⟩ := mem_zip_map_fut h'
      cases e'
      rw [hz _ _ hz']; exact Option.some_ne_none _
    · exact hfut c (by rw [h']; exact Option.some_ne_none _)
  have h₁ := lemma1_value hQ hv
  obtain ⟨himg, hinj, hrng⟩ := recv_image ys m.caps σs Pi hys hcl hnd hcnd
    (fun y _ => hpv y) hnew
  have h₂ := h₁.csubst_gen' hinj himg
    (fun x' _ u _ e => by obtain ⟨φ, e', _⟩ := hrng u _ e; cases e')
    (fun φ hφ => by
      cases hq : Pi.insL ((m.caps.map Cap.fut).zip σs) (.fut φ) with
      | none => rfl
      | some σ => exact absurd (h₁.bn_fresh φ hφ) (hdom φ (by rw [hq]; exact Option.some_ne_none _)))
  refine ⟨Γ, hU, h₂.congr_obl (fun z => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩), hr, fun y => ?_, hdom⟩
  · exact fun ez => hxr (ez ▸ Obl.sub_vars hxs hlen h)
  · cases hq : Pi.insL ((m.caps.map Cap.fut).zip σs) (.pvar y) with
    | none => rfl
    | some σ =>
      rcases PCtx.insL_some hq with h' | h'
      · obtain ⟨φ, e', _⟩ := mem_zip_map_fut h'
        cases e'
      · rw [hpv y] at h'; cases h'

end CInv13

/-! ### Entry and return -/

/-- The invariant at the entry: the call `⟨x̄ ; q(ē) . 0⟩`, with the capabilities of the call. -/
theorem CInv.entry {P : Program} {Δ : NCtx} {q : Ref} {es : List Actual} {Pc : Proc}
    {xs : List Var} {τs : List Ty} {Γ : Ctx} {Pi : PCtx} (hU : Γ.AllU)
    (hty : Typed P.D VSet.empty Γ Δ Pi (.act (.call q es) Pc))
    (hdom : ∀ x, Γ x ≠ none ↔ x ∈ xs) (hxτ : TyL P.D Δ Γ (xs.map Term.var) τs)
    (hpv : ∀ y, Pi (.pvar y) = none) (hfut : ∀ c, Pi (.fut c) ≠ none → Δ c ≠ none)
    {sig : List ParamTy} (hsig : P.D.HasProcSig q sig) :
    (∀ x, x ∈ Term.varsL (pOuts sig es) → x ∈ xs) ∧
      ∃ Pi₀, CInv P.D xs τs (pOuts sig es) Δ Pi₀ (xs.map Term.var) (.act (.call q es) .nil) := by
  cases hty with
  | @call _ _ _ _ sig' _ _ hs ha hnd hcaps _ =>
    have e := Decls.HasProcSig.unique hs hsig
    subst e
    have hxs : ∀ x, x ∈ Term.varsL (pOuts sig' es) → x ∈ xs := fun x hx =>
      (hdom x).mp (ha.vars_dom x (pOuts_vars_sub sig' es x hx))
    refine ⟨hxs, Pi.restrictL ((pCaps sig' es).map Prod.fst), Γ, hU, ?_, hxτ, fun y => ?_,
      fun c hc => ?_⟩
    · have hid := Subst.zip_vars_idLike xs
      refine .call hs ha hnd (fun w τ hw' => ?_) (.nil (fun x hx => ?_) (fun w => ?_))
      · rw [PCtx.restrictL_of_mem (List.mem_map.mpr ⟨(w, τ), hw', rfl⟩)]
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
      · by_cases hw : w ∈ (pCaps sig' es).map Prod.fst
        · exact PCtx.eraseL_of_mem hw
        · rw [PCtx.eraseL_of_not_mem hw]
          exact PCtx.restrictL_of_not_mem hw
    · by_cases hw : Cap.pvar y ∈ (pCaps sig' es).map Prod.fst
      · rw [PCtx.restrictL_of_mem hw]; exact hpv y
      · exact PCtx.restrictL_of_not_mem hw
    · by_cases hw : Cap.fut c ∈ (pCaps sig' es).map Prod.fst
      · rw [PCtx.restrictL_of_mem hw] at hc; exact hfut c hc
      · exact absurd (PCtx.restrictL_of_not_mem hw) hc

/-- The invariant at the return, `⟨r̄ ; 0⟩`: the output actuals are values and `[x̄ ↦ r̄]`
realizes the post-call context. -/
theorem CInv.returned {D : Decls} {Δ Δ' : NCtx} (hle : Δ.Le Δ') {xs : List Var} {τs : List Ty}
    {outs : List Term} {Γ : Ctx} {Pi : PCtx} {r : List Term} (hU : Γ.AllU)
    (hdom : ∀ x, Γ x ≠ none ↔ x ∈ xs) (hxτ : TyL D Δ Γ (xs.map Term.var) τs)
    (hinv : CInv D xs τs outs Δ' Pi r .nil) :
    (∀ u, u ∈ outs → (u.subst (Subst.zip xs r)).vars = [] ∧
        ∀ τ, HasTy D Δ Γ u τ → HasTy D Δ' Ctx.empty (u.subst (Subst.zip xs r)) τ) ∧
      ∃ Γ' : Ctx, Realizes D Δ' PCtx.empty (Subst.zip xs r) (Γ.mark (Term.varsL outs)) Γ' := by
  have hlenτ : xs.length = τs.length := by simpa using hxτ.length
  obtain ⟨Γ', hU', htyₙ, hr, _, _⟩ := hinv
  have hlenₙ : xs.length = r.length := by rw [hlenτ, hr.length]
  have hObl : ∀ z, ¬ Obl xs outs r z := by
    cases htyₙ with
    | nil hO _ =>
      intro z hz
      have h₁ := hO z hz
      rw [hU'.isG_false z] at h₁
      cases h₁
  have hlook : ∀ x, x ∈ xs → ∃ t, Subst.zip xs r x = some t ∧ (Subst.zip xs r).app x = t :=
    fun x hx => by
      obtain ⟨t, ht⟩ := Subst.zip_isSome xs r hx hlenₙ
      exact ⟨t, ht, by simp [Subst.app, ht]⟩
  have hclosed : ∀ x, x ∈ Term.varsL outs → ∀ z, z ∉ ((Subst.zip xs r).app x).vars :=
    fun x hx z hz => hObl z ⟨x, hx, hz⟩
  have htyped : ∀ x τ m, Γ x = some (τ, m) → HasTy D Δ' Γ' ((Subst.zip xs r).app x) τ := by
    intro x τ m hx
    obtain ⟨t, ht, e⟩ := hlook x ((hdom x).mp (by rw [hx]; exact Option.some_ne_none _))
    rw [e]
    exact Subst.zip_typed hr hxτ ht hx
  refine ⟨fun u hu => ⟨?_, fun τ hτ => ?_⟩, Γ', ?_⟩
  · refine List.eq_nil_iff_forall_not_mem.mpr (fun z hz => ?_)
    obtain ⟨y, hy, hz⟩ := (Term.mem_vars_subst u).mp hz
    exact hObl z ⟨y, Term.mem_varsL.mpr ⟨u, hu, hy⟩, hz⟩
  · have h₁ : HasTy D Δ' Γ' (u.subst (Subst.zip xs r)) τ :=
      (hτ.weaken_names (fun n σ hn => hle n σ hn)).subst_ctx
        (fun z _ τ' m hz => htyped z τ' m hz)
    refine h₁.of_no_vars (fun z hz => ?_) Ctx.empty
    obtain ⟨y, hy, hz⟩ := (Term.mem_vars_subst u).mp hz
    exact hObl z ⟨y, Term.mem_varsL.mpr ⟨u, hu, hy⟩, hz⟩
  · refine ⟨fun x => ?_, hU', fun _ _ => rfl, fun x τ hx => ?_, fun x τ hx => ?_⟩
    · constructor
      · intro hθ
        have hxs' : x ∈ xs := by
          cases hz : Subst.zip xs r x with
          | none => exact absurd hz hθ
          | some t => exact Subst.zip_mem_left xs r hz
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
        by_cases hxo : x ∈ Term.varsL outs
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
        by_cases hxo : x ∈ Term.varsL outs
        · simp only [hxo, ite_true] at hx
          have e : Mode.g = Mode.u := (Prod.mk.inj (Option.some.inj hx)).2
          cases e
        · simp only [hxo, ite_false] at hx
          have e : τ₀ = τ := (Prod.mk.inj (Option.some.inj hx)).1
          rw [← e]
          exact htyped x τ₀ m₀ hΓ

/-! ### The invariant along an execution -/

/-- The induction invariant: `Δ ⊢ S` (v0.13), task `i` stands at the represented process, and
the invariant of the sketch holds under the same world, which extends the entry world. -/
def TGood13 (P : Program) (i : Ident) (xs : List Var) (τs : List Ty) (outs : List Term)
    (Pc : Proc) (Δ₀ : NCtx) (S : State13) (r : List Term) (B : Proc) : Prop :=
  ∃ (Δ : NCtx) (Pis : Ident → PCtx) (Pi : PCtx) (s : Status), Δ₀.Le Δ ∧ WTW13 P Δ S Pis ∧
    S.T i = some ⟨rep xs Pc r B, s⟩ ∧ CInv P.D xs τs outs Δ Pi r B

section Exec

variable {P : Program} {i : Ident} {xs : List Var} {τs : List Ty} {outs : List Term}
  {Pc : Proc}

theorem CInv.weaken_task13 {Δ Δ' : NCtx} {Pi : PCtx} {r : List Term} {B : Proc}
    (h : CInv P.D xs τs outs Δ Pi r B) (hle : Δ.Le Δ') {S : State13} {Pi' : PCtx} {s : Status}
    (ht : TaskTyped13 P Δ' S Pi' ⟨rep xs Pc r B, s⟩) : CInv P.D xs τs outs Δ' Pi r B :=
  h.weaken hle (fun c hc => ht.bn_fresh c (Proc.bn_sub_thread _ c B hc))

/-- A step of another task keeps the invariant. -/
theorem TGood13.other (hP : P.Ok) (hout : P.OutcomesTyped) {S S' : State13} {r : List Term}
    {B : Proc} {Δ₀ : NCtx} (h : TGood13 P i xs τs outs Pc Δ₀ S r B) {ℓ : Label13} {j : Ident}
    (hs : TStep13 P S ℓ j S') (hj : j ≠ i) : TGood13 P i xs τs outs Pc Δ₀ S' r B := by
  obtain ⟨Δ, Pis, Pi, s, hle₀, hw, hi, hinv⟩ := h
  have hi' := hs.other_unchanged hi hj
  obtain ⟨S'', hr, rfl⟩ := hs
  obtain ⟨Δ', Pis', hle, hw'⟩ := rule13_preserves hP hw.toWTW13U hr
  have hw'' := settle_wt hout hw'
  exact ⟨Δ', Pis', Pi, s, fun n σ hn => hle n σ (hle₀ n σ hn), hw'', hi',
    hinv.weaken_task13 hle (hw''.tasks i _ hi')⟩

/-- A rule of the task to a represented process, with the invariant of its body: Theorem 1
gives the world of the new state. -/
theorem TGood13.of_rule (hP : P.Ok) (hout : P.OutcomesTyped) {Δ₀ Δ : NCtx} (h₀ : Δ₀.Le Δ)
    {S S'' : State13} {Pis : Ident → PCtx} (hw : WTW13U P Δ S Pis) {ℓ : Label13}
    {r : List Term} {B : Proc} {s' : Status} {Pi : PCtx} (hr : Rule13 P S ℓ i S'')
    (hi : S''.T i = some ⟨rep xs Pc r B, s'⟩) (hc : CInv P.D xs τs outs Δ Pi r B) :
    TGood13 P i xs τs outs Pc Δ₀ (settle S'') r B := by
  obtain ⟨Δ', Pis', hle, hw'⟩ := rule13_preserves hP hw hr
  have hw'' := settle_wt hout hw'
  exact ⟨Δ', Pis', Pi, s', fun n σ hn => hle n σ (h₀ n σ hn), hw'', hi,
    hc.weaken_task13 hle (hw''.tasks i _ hi)⟩

/-- **A step of the tracked task keeps the invariant**, rule by rule. -/
theorem TGood13.own (hP : P.Ok) (hout : P.OutcomesTyped)
    (hxs : ∀ x, x ∈ Term.varsL outs → x ∈ xs) (hlenτ : xs.length = τs.length)
    {S S' : State13} {r r' : List Term} {B B' : Proc} {ℓ : Label13} {Δ₀ : NCtx}
    (h : TGood13 P i xs τs outs Pc Δ₀ S r B) (ho : OwnStep13 P i xs Pc S r B ℓ S' r' B') :
    TGood13 P i xs τs outs Pc Δ₀ S' r' B' := by
  obtain ⟨Δ, Pis, Pi, s₀, hle₀, hw, _, hinv⟩ := h
  have hlen : xs.length = r.length := by
    obtain ⟨_, _, _, hr, _⟩ := hinv
    rw [hlenτ, hr.length]
  obtain ⟨S'', ho, rfl⟩ := ho
  have hrule := ho.rule
  cases ho with
  | @spawn q es _ j hi hd hj =>
    obtain ⟨ws, hinv'⟩ := CInv.spawn hinv
    have hij : i ≠ j := fun e => by rw [← e, hi] at hj; cases hj
    exact TGood13.of_rule hP hout hle₀ hw.toWTW13U hrule (s' := .run)
      (by simp [setAt, hij]) hinv'
  | @group φ q es _ j g hi hd hj hG =>
    obtain ⟨ws, hinv'⟩ := CInv.group hinv
    have hij : i ≠ j := fun e => by rw [← e, hi] at hj; cases hj
    exact TGood13.of_rule hP hout hle₀ hw.toWTW13U hrule (s' := .run)
      (by simp [setAt, hij]) hinv'
  | wakeDoomed hi hs hd =>
    exact TGood13.of_rule hP hout hle₀ hw.toWTW13U hrule (s' := .run) (setAt_same _ _ _) hinv
  | @«local» _ s _ θ zs ns Φ' M' _ s' hi hd hb hl hconv =>
    have htask := hw.tasks i _ hi
    -- the state of a rule that gives a task whose invariant holds in the same world
    have go : ∀ {Pi' : PCtx}, CInv P.D xs τs outs Δ Pi' (Term.substL θ r) B' →
        TGood13 P i xs τs outs Pc Δ₀ (settle { S with
          Φ := Φ', M := M',
          T := setAt S.T i (some ⟨rep xs Pc (Term.substL θ r) B', s'⟩) }) (Term.substL θ r) B' :=
      fun hc => TGood13.of_rule hP hout hle₀ hw.toWTW13U hrule (setAt_same _ _ _) hc
    -- a message at a receive position: its futures are new to the body
    have hnew : ∀ {m : Msg}, (∀ φ, φ ∈ m.caps → MsgOwns S φ) →
        ∀ φ, φ ∈ m.caps → Pi (.fut φ) = none := by
      intro m hown φ hφ
      cases hp : Pi (.fut φ) with
      | none => rfl
      | some σ =>
        obtain ⟨Γ, _, hty⟩ := htask.proc
        exact absurd (hown φ hφ) (hw.tm i φ
          (hinv.owned_by_task hty (by rw [hp]; exact Option.some_ne_none _)))
    cases hb with
    | @newc c τ κ _ hun hoth =>
      obtain ⟨hc, hinv'⟩ := CInv.newc hinv
      obtain ⟨Γ, hU, hty⟩ := htask.proc
      have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.newc c τ κ (rep xs Pc r B')) := hty
      cases hty' with
      | newc _ hQ =>
        rw [Term.substL_empty]
        exact ⟨_, Pis, Pi, .run, fun n σ hn => NCtx.le_ext hc _ n σ (hle₀ n σ hn),
          settle_wt hout (hw.toWTW13U.new_chan hi hun hoth (e := none) trivial τ κ
            (TaskTyped13.run' ⟨Γ, hU, hQ⟩)), setAt_same _ _ _, hinv'⟩
    | @newce c cp cm τ κ _ hun hunp hunm d₁ d₂ d₃ hoth hothp hothm =>
      obtain ⟨hle, hinv'⟩ := CInv.newce hinv
      obtain ⟨Γ, hU, hty⟩ := htask.proc
      have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.newce c cp cm τ κ (rep xs Pc r B')) := hty
      cases hty' with
      | newce _ _ _ _ _ _ hQ =>
        rw [Term.substL_empty]
        exact ⟨_, Pis, Pi, .run, fun n σ hn => hle n σ (hle₀ n σ hn),
          settle_wt hout (hw.toWTW13U.new_chan hi hun hoth (e := some (cp, cm))
            ⟨hunp, hunm, d₁, d₂, d₃, hothp, hothm⟩ τ κ (TaskTyped13.run' ⟨Γ, hU, hQ⟩)),
          setAt_same _ _ _, hinv'⟩
    | @newf φ τ _ hun hoth =>
      obtain ⟨hφ, hinv'⟩ := CInv.newf hinv
      obtain ⟨Γ, hU, hty⟩ := htask.proc
      have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.newf φ τ (rep xs Pc r B')) := hty
      cases hty' with
      | newf _ _ hQ =>
        rw [Term.substL_empty]
        exact ⟨_, _, _, .run, fun n σ hn => NCtx.le_ext hφ _ n σ (hle₀ n σ hn),
          settle_wt hout (hw.toWTW13U.new_fut hi hun hoth τ (TaskTyped13.run' ⟨Γ, hU, hQ⟩)),
          setAt_same _ _ _, hinv'⟩
    | @ex x τ B₁ x' h₁ h₂ =>
      exact go (CInv.ex hxs hlen hinv h₁ h₂ (hconv x' (List.mem_singleton.mpr rfl)))
    | unify hθ => exact go (CInv.unify hxs hlen hinv hθ)
    | send hv _ _ _ _ _ _ => exact go (by rw [Term.substL_empty]; exact CInv.sendV hinv hv)
    | sendBlk _ _ _ _ _ => exact go (by rw [Term.substL_empty]; exact hinv)
    | out hv _ _ => exact go (by rw [Term.substL_empty]; exact CInv.sendV hinv hv)
    | @recv _ B₁ k c x ys mb m q hv hc hpos hq =>
      obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := hinv
      obtain ⟨τ, σs, hk, hτm, hnd, hys, hQ⟩ := hty.recvView_inv hv
      obtain ⟨hvm, hcnd, hcl, hz, hown⟩ := hw.toWTW13U.first_msg hc hpos hq hτm hk
      exact go (CInv.recvCaps hxs hlen hU (hty.recvView_fresh hv) hQ hr hpv hfut hvm hnd hys
        hcnd hcl hz (hnew hown))
    | recvEmpty _ _ _ _ _ => exact go (by rw [Term.substL_empty]; exact hinv)
    | @inp _ B₁ c x v τ' hv he hvt =>
      obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := hinv
      obtain ⟨τ, σs, hk, _, _, hys, hQ⟩ := hty.recvView_inv hv
      obtain ⟨rfl, rfl⟩ := ext_input_type (hw.agree c _ he) rfl hys hk
      have hv' : HasTy P.D Δ Ctx.empty v τ :=
        hvt.weaken_names (fun n σ hn => by rw [NCtx.empty_apply] at hn; cases hn)
      exact go (CInv.value hxs hlen hU (hty.recvView_fresh hv) hQ hr hpv hfut hv')
    | @onRecv k c x ys B₁ B₂ mb m q hc hpos hq =>
      obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := hinv
      obtain ⟨τ, σs, hk, hτm, hnd, hys, hQ, _⟩ := hty.on_inv
      obtain ⟨hvm, hcnd, hcl, hz, hown⟩ := hw.toWTW13U.first_msg hc hpos hq hτm hk
      exact go (CInv.recvCaps hxs hlen hU hty.on_fresh hQ hr hpv hfut hvm hnd hys
        hcnd hcl hz (hnew hown))
    | onEmpty _ _ _ _ => exact go (by rw [Term.substL_empty]; exact hinv)
    | onEnd _ _ _ _ _ =>
      obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := hinv
      obtain ⟨_, _, _, _, _, _, _, hQ₂⟩ := hty.on_inv
      exact go (by rw [Term.substL_empty]; exact ⟨Γ, hU, hQ₂, hr, hpv, hfut⟩)
    | @onIn c x B₁ B₂ v τ' he hvt =>
      obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := hinv
      obtain ⟨τ, σs, hk, _, _, hys, hQ, _⟩ := hty.on_inv
      obtain ⟨rfl, rfl⟩ := ext_input_type (hw.agree c _ he) rfl hys hk
      have hv' : HasTy P.D Δ Ctx.empty v τ :=
        hvt.weaken_names (fun n σ hn => by rw [NCtx.empty_apply] at hn; cases hn)
      exact go (CInv.value hxs hlen hU hty.on_fresh hQ hr hpv hfut hv')
    | bind _ _ => exact go (by rw [Term.substL_empty]; exact CInv.bind hinv)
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
          exact go (CInv.value hxs hlen hU hx hQ hr hpv hfut hv)
    | waitSusp _ => exact go (by rw [Term.substL_empty]; exact hinv)
    | wakeF _ _ => exact go (by rw [Term.substL_empty]; exact hinv)
    | wakeC _ _ => exact go (by rw [Term.substL_empty]; exact hinv)
    | wakeB _ _ => exact go (by rw [Term.substL_empty]; exact hinv)
    | proc hv hfr hbn =>
      exact go (by
        rw [Term.substL_empty]
        exact CInv.proc hP hw.agree hxs hlen hinv hv hfr hconv
          (fun c hc => ⟨(hw.toWTW13U.unalloc (hbn c hc).1).1, (hbn c hc).2⟩))
    | query _ => exact go (by rw [Term.substL_empty]; exact hinv)
    | search _ _ => exact go (by rw [Term.substL_empty]; exact hinv)
    | @onceYes p ū B₁ rA Ξ A θ hθ =>
      obtain ⟨p', ū', ot, Y, hqf, htrav, _⟩ := htask.inv _ _ rfl
      cases hqf
      obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := hinv
      cases hty with
      | once hq hQ => exact go (CInv.answer hP hxs hlen hU hq htrav hθ hQ hr hpv hfut)
    | @ifYes p ū B₁ B₂ rA Ξ A θ hθ =>
      obtain ⟨p', ū', ot, Y, hqf, htrav, _⟩ := htask.inv _ _ rfl
      cases hqf
      obtain ⟨Γ, hU, hty, hr, hpv, hfut⟩ := hinv
      cases hty with
      | ite hq hQ₁ _ => exact go (CInv.answer hP hxs hlen hU hq htrav hθ hQ₁ hr hpv hfut)
    | ifNo => exact go (by rw [Term.substL_empty]; exact CInv.ifNo hinv)
    | allAns _ => exact go (by rw [Term.substL_empty]; exact hinv)
    | @allDone d tm p ū B₁ A s θ hs hθ =>
      obtain ⟨p', ū', ot, Y, hqf, htrav, hm⟩ := htask.inv _ _ rfl
      cases hqf
      exact go (CInv.allDone hP hxs hlen hinv htrav hm hs hθ)
    | bulkAll _ hs hθ => exact go (CInv.bulkAll hP hxs hlen hinv hs hθ)

/-- Along a tracked execution prefix the invariant holds. -/
theorem TExec13.good (hP : P.Ok) (hout : P.OutcomesTyped)
    (hxs : ∀ x, x ∈ Term.varsL outs → x ∈ xs) (hlenτ : xs.length = τs.length)
    {S S' : State13} {r r' : List Term} {B B' : Proc} {Δ₀ : NCtx}
    (h : TExec13 P i xs Pc S r B S' r' B') (hg : TGood13 P i xs τs outs Pc Δ₀ S r B) :
    TGood13 P i xs τs outs Pc Δ₀ S' r' B' := by
  induction h with
  | refl => exact hg
  | other hs hj _ ih => exact ih (hg.other hP hout hs hj)
  | own ho _ ih => exact ih (hg.own hP hout hxs hlenτ ho)

end Exec

/-! ### The corollary -/

/-- What Corollary 1.1 concludes for the final state `Sₙ` and the return map `[x̄ ↦ r̄ₙ]`:

* `Sₙ` is well-typed under a world `Δ'` that extends `Δ`, and the task stands at `P[x̄ ↦ r̄ₙ]`;
* every output actual `u ∈ out(ē)` gives a variable-free `uθ`, of the type `u` has, under `Δ'`;
* `θ = [x̄ ↦ r̄ₙ]` realizes the post-call context `Γ ⊕ g(out(ē))` under `Δ'`. -/
def Returned13 (P : Program) (Δ : NCtx) (Γ : Ctx) (i : Ident) (xs : List Var) (Pc : Proc)
    (outs : List Term) (Sₙ : State13) (rₙ : List Term) : Prop :=
  ∃ Δ' : NCtx, Δ.Le Δ' ∧ WT13 P Δ' Sₙ ∧
    (∃ s, Sₙ.T i = some ⟨Pc.subst (Subst.zip xs rₙ), s⟩) ∧
    (∀ u, u ∈ outs → (u.subst (Subst.zip xs rₙ)).vars = [] ∧
      ∀ τ, HasTy P.D Δ Γ u τ → HasTy P.D Δ' Ctx.empty (u.subst (Subst.zip xs rₙ)) τ) ∧
    ∃ Γ' : Ctx, Realizes P.D Δ' PCtx.empty (Subst.zip xs rₙ) (Γ.mark (Term.varsL outs)) Γ'

/-- Corollary 1.1 of v0.13 for every execution along which the invariant holds (`hpres`):
tracked ones (`corollary1_1_13`) and those of `Lifting13`. -/
theorem corollary1_1_13_of {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx}
    (hw : WTW13 P Δ S Pis) {i : Ident} {q : Ref} {es : List Actual} {Pc : Proc}
    {xs : List Var} {τs : List Ty} {Γ : Ctx} (hU : Γ.AllU)
    (hi : S.T i = some ⟨.act (.call q es) Pc, .run⟩)
    (hty : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.call q es) Pc))
    (hdom : ∀ x, Γ x ≠ none ↔ x ∈ xs) (hxτ : TyL P.D Δ Γ (xs.map Term.var) τs)
    {sig : List ParamTy} (hsig : P.D.HasProcSig q sig)
    {Sₙ : State13} {rₙ : List Term}
    (hpres : (∀ x, x ∈ Term.varsL (pOuts sig es) → x ∈ xs) →
      TGood13 P i xs τs (pOuts sig es) Pc Δ S (xs.map Term.var) (.act (.call q es) .nil) →
      TGood13 P i xs τs (pOuts sig es) Pc Δ Sₙ rₙ .nil) :
    Returned13 P Δ Γ i xs Pc (pOuts sig es) Sₙ rₙ := by
  obtain ⟨hxs, Pi₀, hinv₀⟩ := CInv.entry hU hty hdom hxτ (hw.pvar i)
    (fun c hc => by
      obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.mp hc
      rw [(hw.taskOwn i c τ hτ).2]
      exact Option.some_ne_none _) hsig
  have hi₀ : S.T i = some ⟨rep xs Pc (xs.map Term.var) (.act (.call q es) .nil), .run⟩ := by
    show S.T i = some ⟨.act (.call q es) (Pc.subst (Subst.zip xs (xs.map Term.var))), .run⟩
    rw [Proc.subst_idLike Pc (Subst.zip_vars_idLike xs)]
    exact hi
  obtain ⟨Δ', Pis', Pi, s, hle, hw', hiₙ, hinv⟩ :=
    hpres hxs ⟨Δ, Pis, Pi₀, .run, NCtx.Le.refl Δ, hw, hi₀, hinv₀⟩
  obtain ⟨h₁, h₂⟩ := CInv.returned hle hU hdom hxτ hinv
  exact ⟨Δ', hle, ⟨Pis', hw'⟩, ⟨s, hiₙ⟩, h₁, h₂⟩

/-- **Corollary 1.1 (Ground outputs on normal return), v0.13.** The entry configuration
`Δ ⊢ S` has task `i` in status `run` with process `q(ē) . P`, typed under an all-`ᵘ` context `Γ`
whose domain the entry variables `x̄ : τ̄` enumerate. For every tracked execution prefix from
`⟨x̄ ; q(ē) . 0⟩` that returns, at `⟨r̄ₙ ; 0⟩`, with any steps of other tasks interleaved and
every step followed by settling, `Returned13` holds: the outputs are ground and typed in the
world of the final state. The task may be in a group. No maximality is assumed. -/
theorem corollary1_1_13 {P : Program} (hP : P.Ok) (hout : P.OutcomesTyped) {Δ : NCtx}
    {S : State13} {Pis : Ident → PCtx} (hw : WTW13 P Δ S Pis) {i : Ident} {q : Ref}
    {es : List Actual} {Pc : Proc} {xs : List Var} {τs : List Ty} {Γ : Ctx} (hU : Γ.AllU)
    (hi : S.T i = some ⟨.act (.call q es) Pc, .run⟩)
    (hty : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.call q es) Pc))
    (hdom : ∀ x, Γ x ≠ none ↔ x ∈ xs) (hxτ : TyL P.D Δ Γ (xs.map Term.var) τs)
    {sig : List ParamTy} (hsig : P.D.HasProcSig q sig)
    {Sₙ : State13} {rₙ : List Term}
    (hexec : TExec13 P i xs Pc S (xs.map Term.var) (.act (.call q es) .nil) Sₙ rₙ .nil) :
    Returned13 P Δ Γ i xs Pc (pOuts sig es) Sₙ rₙ :=
  have hlenτ : xs.length = τs.length := by simpa using hxτ.length
  corollary1_1_13_of hw hU hi hty hdom hxτ hsig
    (fun hxs hg => hexec.good hP hout hxs hlenτ hg)

end StreamLog
