/-
StreamLog v0.10.1, §4.3: Theorem 1 (subject reduction).

If `Δ ⊢ S` and `S —ℓ→ S'`, then either `S' = ⊥` (and `ℓ` is `✓` or `δ`), or
`Δ' ⊢ S'` for some `Δ' ⊇ Δ`. Case analysis on the rule: the rules that
rewrite one task (`lstep_preserves`), then R-END, R-PAR, R-SPAWN and R-ERROR
(`tstep_preserves`), then the two halting rules.

Standing hypotheses that appear as premises: `P.Ok` and `MguTyped`.
`MguTyped` is proved (`mguTyped`, in `Unify`); `theorem1'`,
`theorem1_identified'`, `theorem1_star'` (and `lstep_preserves'`,
`tstep_preserves'`) are the statements with it discharged.
-/
import StreamLog.PresAux

namespace StreamLog

/-! ### Statuses -/

section Status

variable {P : Program} {Δ : NCtx} {M : MBoxes} {Pi : PCtx}

theorem StatusCoh.blk_intro {c : Name} {u : Term} {Q : Proc} (h : M c ≠ none) :
    StatusCoh M (.act (.send (.name c) u) Q) (.blk c) := by
  show (∃ t Q', Proc.act (.send (.name c) u) Q = .act (.send (.name c) t) Q') ∧ M c ≠ none
  exact ⟨⟨u, Q, rfl⟩, h⟩

theorem StatusCoh.waitc_intro {c : Name} {x : Var} {Q : Proc} (h : M c ≠ none) :
    StatusCoh M (.act (.recv (.name c) x) Q) (.waitc c) := by
  show (∃ y Q', Proc.act (.recv (.name c) x) Q = .act (.recv (.name c) y) Q') ∧ M c ≠ none
  exact ⟨⟨x, Q, rfl⟩, h⟩

theorem StatusCoh.waitf_intro {φ : Name} {x : Var} {Q : Proc} :
    StatusCoh M (.act (.wait (.name φ) x) Q) (.waitf φ) := by
  show ∃ y Q', Proc.act (.wait (.name φ) x) Q = .act (.wait (.name φ) y) Q'
  exact ⟨x, Q, rfl⟩

/-- A suspended task: the process is unchanged and the head matches. -/
theorem TaskTyped.susp {Q : Proc} {s : Status}
    (hproc : ∃ Γ : Ctx, Γ.AllU ∧ Typed P.D VSet.empty Γ Δ Pi Q) (hcoh : StatusCoh M Q s)
    (hs : ∀ Ξ A, s ≠ .srch Ξ A) : TaskTyped P Δ M Pi ⟨Q, s⟩ :=
  ⟨hproc, hcoh, fun Ξ A e => absurd e (hs Ξ A)⟩

/-- A searching task: the process is unchanged and the status is a prefix of
the traversal of its query. -/
theorem TaskTyped.srch {Q : Proc} {Ξ : Stack} {A : List Term}
    (hproc : ∃ Γ : Ctx, Γ.AllU ∧ Typed P.D VSet.empty Γ Δ Pi Q) (hinv : SearchInv P Q Ξ A) :
    TaskTyped P Δ M Pi ⟨Q, .srch Ξ A⟩ := by
  refine ⟨hproc, ?_, fun Ξ' A' e => ?_⟩
  · obtain ⟨p, ū, ot, _, hq, _⟩ := hinv
    show ∃ p ū ot, QForm Q p ū ot
    exact ⟨p, ū, ot, hq⟩
  · have e' : Status.srch Ξ A = Status.srch Ξ' A' := e
    cases e'
    exact hinv

end Status

/-! ### The rules that rewrite one task -/

/-- Theorem 1 for the rules of §3.3 and §3.5 that rewrite one task: R-NEWC,
R-NEWF, R-EXISTS, R-UNIFY, R-SEND, R-SEND-BLK, R-OUT, R-RECV, R-RECV-EMPTY,
R-IN, R-BIND, R-WAIT-READY, R-WAIT-SUSP, R-WAKE (three forms), R-PROC,
R-QUERY, R-SEARCH, R-ONCE-YES, R-IF-YES, R-IF-NO, R-ALL-ANS, R-ALL-DONE,
R-GPU-ALL and R-TAB-ALL. -/
theorem lstep_preserves {P : Program} (hP : P.Ok) (hmgu : MguTyped P.D) {Δ : NCtx}
    {Φ : FStore} {M : MBoxes} {T : Tasks} {Pis : Ident → PCtx} (h : WTW P Δ ⟨Φ, M, T⟩ Pis)
    {i : Ident} {t : Task} (hi : T i = some t) {ℓ : Label} {Φ' : FStore} {M' : MBoxes}
    {t' : Task}
    (hl : LStep P (fun c => ∃ j tj, j ≠ i ∧ T j = some tj ∧ c ∈ tj.proc.bn) Φ M t ℓ Φ' M' t') :
    ∃ Δ', Δ.Le Δ' ∧ WT P Δ' ⟨Φ', M', setAt T i (some t')⟩ := by
  have htt := h.tasks i t hi
  have hne : T i ≠ none := by
    rw [hi]
    exact Option.some_ne_none t
  obtain ⟨Γ, hU, hty⟩ := htt.proc
  have hpv : ∀ y, Pis i (.pvar y) = none := h.pvar_none i
  -- a step that changes only the task
  have hsame : ∀ t'' : Task, TaskTyped P Δ M (Pis i) t'' →
      ∃ Δ', Δ.Le Δ' ∧ WT P Δ' ⟨Φ, M, setAt T i (some t'')⟩ := fun t'' ht'' =>
    ⟨Δ, NCtx.Le.refl Δ, Pis, h.update_task hne (some t'')
      (fun t₀ e => by rw [← Option.some.inj e]; exact ht'') (fun e => by cases e)⟩
  cases hl with
  | @newc c τ κ Q hun hoth =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.newc c τ κ Q) := hty
    cases hty' with
    | newc hc hQ =>
      exact ⟨Δ.ext c (.ch τ), NCtx.le_ext hc (.ch τ), Pis,
        h.new_chan hne hun hoth τ κ (TaskTyped.run ⟨Γ, hU, hQ⟩)⟩
  | @newf φ τ Q hun hoth =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.newf φ τ Q) := hty
    cases hty' with
    | newf hφ hpi hQ =>
      exact ⟨Δ.ext φ (.fut τ), NCtx.le_ext hφ (.fut τ), _,
        h.new_fut hne hun hoth τ (TaskTyped.run ⟨Γ, hU, hQ⟩)⟩
  | @ex x τ Q x' h₁ h₂ =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.ex x τ Q) := hty
    exact hsame _ (TaskTyped.run (typed_ex_step hU hty' h₁ h₂))
  | @unify t₁ t₂ Q θ hθ =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.unify t₁ t₂) Q) := hty
    exact hsame _ (TaskTyped.run (typed_unify_step hmgu hU hty' hθ))
  | @send c u Q q κ hc hlen hu0 =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.send (.name c) u) Q) := hty
    cases hty' with
    | send hk _ hu _ hQ =>
      cases hk with
      | chan hΔc =>
        obtain ⟨τ₀, hΔ₀, _, hold⟩ := h.mbox c q κ hc
        have hlen' : (q ++ [u]).length ≤ κ := by
          have e : (q ++ [u]).length = q.length + 1 := by simp
          rw [e]
          exact Nat.succ_le_of_lt hlen
        refine ⟨Δ, NCtx.Le.refl Δ, Pis,
          h.update_mbox hne hc hlen' ?_ (TaskTyped.run ⟨Γ, hU, hQ⟩)⟩
        intro τ' hΔ' v hv
        have e₀ := Ty.ch.inj (Option.some.inj (hΔ₀.symm.trans hΔ'))
        have e₁ := Ty.ch.inj (Option.some.inj (hΔc.symm.trans hΔ'))
        rcases List.mem_append.mp hv with hv | hv
        · rw [← e₀]
          exact hold v hv
        · rw [List.mem_singleton.mp hv, ← e₁]
          exact hu.of_no_vars (fun x hx => by rw [hu0] at hx; cases hx) Ctx.empty
  | @sendBlk c u Q q κ hc hlen =>
    exact hsame _ (TaskTyped.susp ⟨Γ, hU, hty⟩
      (StatusCoh.blk_intro (by rw [hc]; exact Option.some_ne_none _))
      (fun Ξ A e => by cases e))
  | @out c u Q hext hu0 =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.send (.name c) u) Q) := hty
    cases hty' with
    | send _ _ _ _ hQ => exact hsame _ (TaskTyped.run ⟨Γ, hU, hQ⟩)
  | @recv c x Q v q κ hc =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.recv (.name c) x) Q) := hty
    cases hty' with
    | recv hk _ hx hpx _ hQ =>
      cases hk with
      | chan hΔc =>
        obtain ⟨τ₀, hΔ₀, hlen, hold⟩ := h.mbox c (v :: q) κ hc
        have e₀ := Ty.ch.inj (Option.some.inj (hΔ₀.symm.trans hΔc))
        have hv := hold v (List.mem_cons.mpr (Or.inl rfl))
        rw [e₀] at hv
        refine ⟨Δ, NCtx.Le.refl Δ, Pis, h.update_mbox hne hc (Nat.le_of_succ_le hlen) ?_
          (TaskTyped.run ⟨Γ, hU, typed_value_step hQ hv⟩)⟩
        intro τ' hΔ' w hw
        have e₁ := Ty.ch.inj (Option.some.inj (hΔ₀.symm.trans hΔ'))
        rw [← e₁]
        exact hold w (List.mem_cons.mpr (Or.inr hw))
  | @recvEmpty c x Q κ hc =>
    exact hsame _ (TaskTyped.susp ⟨Γ, hU, hty⟩
      (StatusCoh.waitc_intro (by rw [hc]; exact Option.some_ne_none _))
      (fun Ξ A e => by cases e))
  | @inp c x Q v τ hext hv =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.recv (.name c) x) Q) := hty
    cases hty' with
    | recv hk _ hx hpx _ hQ =>
      cases hk with
      | chan hΔc =>
        have e₀ := Ty.ch.inj (Option.some.inj ((h.agree c _ hext).symm.trans hΔc))
        have hv' : HasTy P.D Δ Ctx.empty v τ :=
          hv.weaken_names (fun n σ hn => by rw [NCtx.empty_apply] at hn; cases hn)
        rw [e₀] at hv'
        exact hsame _ (TaskTyped.run ⟨Γ, hU, typed_value_step hQ hv'⟩)
  | @bind φ u Q hΦ hu0 =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.bind (.fut φ) u) Q) := hty
    cases hty' with
    | bind hw hu _ hQ =>
      exact ⟨Δ, NCtx.Le.refl Δ, _, h.bind_fut hne hw
        (hu.of_no_vars (fun x hx => by rw [hu0] at hx; cases hx) Ctx.empty)
        (TaskTyped.run ⟨Γ, hU, hQ⟩)⟩
  | @waitReady φ x Q v hΦ =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.wait (.name φ) x) Q) := hty
    cases hty' with
    | wait hk _ hx hpx hQ =>
      cases hk with
      | fut hΔφ =>
        obtain ⟨τ₀, hΔ₀, hval⟩ := h.store φ (.val v) hΦ
        have e₀ := Ty.fut.inj (Option.some.inj (hΔ₀.symm.trans hΔφ))
        have hv := hval v rfl
        rw [e₀] at hv
        exact hsame _ (TaskTyped.run ⟨Γ, hU, typed_value_step hQ hv⟩)
  | @waitSusp φ x Q hΦ =>
    exact hsame _ (TaskTyped.susp ⟨Γ, hU, hty⟩ StatusCoh.waitf_intro (fun Ξ A e => by cases e))
  | @wakeF Q φ f hΦ hf => exact hsame _ (TaskTyped.run ⟨Γ, hU, hty⟩)
  | @wakeC Q c q κ hc hq => exact hsame _ (TaskTyped.run ⟨Γ, hU, hty⟩)
  | @wakeB Q c q κ hc hq => exact hsame _ (TaskTyped.run ⟨Γ, hU, hty⟩)
  | @proc q es Q ys B hv hfr hbn =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.call q es) Q) := hty
    exact hsame _ (TaskTyped.run (typed_proc_step hP h.world hU hty' hv hfr hpv
      (fun c hc => ⟨h.unalloc_none (hbn c hc).1, h.unalloc_pi (hbn c hc).1 i, (hbn c hc).2⟩)))
  | @query H p ū ot hq =>
    refine hsame _ (TaskTyped.srch ⟨Γ, hU, hty⟩ ⟨p, ū, ot, [], hq, Star.refl, ?_⟩)
    cases ot with
    | none => exact ⟨rfl, rfl⟩
    | some tm =>
      show ∀ v, v ∈ ([] : List Term) ↔ ∃ η, η ∈ ([] : List Subst) ∧ v = tm.subst η
      intro v
      constructor
      · intro hv
        cases hv
      · rintro ⟨η, hη, _⟩
        cases hη
  | @search H p ū ot Ξ Ξ' A hq hs =>
    obtain ⟨p', ū', ot', Y, hq', htrav, hA⟩ := htt.inv Ξ A rfl
    exact hsame _ (TaskTyped.srch ⟨Γ, hU, hty⟩
      ⟨p', ū', ot', Y, hq', Star.tail htrav (DStep.step hs), hA⟩)
  | @onceYes p ū Q r Ξ A θ hθ =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.once p ū) Q) := hty
    obtain ⟨p', ū', ot', Y, hq', htrav, _⟩ := htt.inv ((r, .nil) :: Ξ) A rfl
    have hq'' : QForm (.act (.once p ū) Q) p' ū' ot' := hq'
    cases hq'' with
    | once =>
      cases hty' with
      | once hq hQ =>
        exact hsame _ (TaskTyped.run (typed_answer_step hP hmgu hU hq htrav hθ hQ))
  | @ifYes p ū Q₁ Q₂ r Ξ A θ hθ =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.ite p ū Q₁ Q₂) := hty
    obtain ⟨p', ū', ot', Y, hq', htrav, _⟩ := htt.inv ((r, .nil) :: Ξ) A rfl
    have hq'' : QForm (.ite p ū Q₁ Q₂) p' ū' ot' := hq'
    cases hq'' with
    | ite =>
      cases hty' with
      | ite hq hQ₁ _ =>
        exact hsame _ (TaskTyped.run (typed_answer_step hP hmgu hU hq htrav hθ hQ₁))
  | @ifNo p ū Q₁ Q₂ A =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.ite p ū Q₁ Q₂) := hty
    cases hty' with
    | ite _ _ hQ₂ => exact hsame _ (TaskTyped.run ⟨Γ, hU, hQ₂⟩)
  | @allAns d tm p ū Q r Ξ A η hη =>
    obtain ⟨p', ū', ot', Y, hq', htrav, hA⟩ := htt.inv ((r, .nil) :: Ξ) A rfl
    have hq'' : QForm (.act (.all .dfs d tm p ū) Q) p' ū' ot' := hq'
    cases hq'' with
    | all =>
      have hA' : ∀ v, v ∈ A ↔ ∃ η', η' ∈ Y ∧ v = tm.subst η' := hA
      refine hsame _ (TaskTyped.srch ⟨Γ, hU, hty⟩
        ⟨_, _, some tm, Y ++ [η], QForm.all, Star.tail htrav (DStep.yield hη), ?_⟩)
      show ∀ v, v ∈ A ++ [tm.subst η] ↔ ∃ η', η' ∈ Y ++ [η] ∧ v = tm.subst η'
      intro v
      constructor
      · intro hv
        rcases List.mem_append.mp hv with hv | hv
        · obtain ⟨η', a₁, a₂⟩ := (hA' v).mp hv
          exact ⟨η', List.mem_append.mpr (Or.inl a₁), a₂⟩
        · exact ⟨η, List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)),
            List.mem_singleton.mp hv⟩
      · rintro ⟨η', a₁, a₂⟩
        rcases List.mem_append.mp a₁ with a₁ | a₁
        · exact List.mem_append.mpr (Or.inl ((hA' v).mpr ⟨η', a₁, a₂⟩))
        · rw [List.mem_singleton.mp a₁] at a₂
          exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr a₂))
  | @allDone d tm p ū Q A s θ hs hθ =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.all .dfs d tm p ū) Q) := hty
    obtain ⟨p', ū', ot', Y, hq', htrav, hA⟩ := htt.inv [] A rfl
    have hq'' : QForm (.act (.all .dfs d tm p ū) Q) p' ū' ot' := hq'
    cases hq'' with
    | all =>
      have hA' : ∀ v, v ∈ A ↔ ∃ η', η' ∈ Y ∧ v = tm.subst η' := hA
      exact hsame _ (TaskTyped.run (typed_all_done hP hmgu hU hty' htrav hA' hs hθ))
  | @bulkAll kd d tm p ū Q s θ hkd hs hθ =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.all kd d tm (.user p) ū) Q) := hty
    exact hsame _ (TaskTyped.run (typed_bulk_all hP hmgu hU hty' hs hθ))

/-! ### The transitions of a state -/

/-- Theorem 1 for the transitions performed by a task: the rules above,
R-END, R-PAR, R-SPAWN and R-ERROR. -/
theorem tstep_preserves {P : Program} (hP : P.Ok) (hmgu : MguTyped P.D) {Δ : NCtx}
    {S : State} {Pis : Ident → PCtx} (h : WTW P Δ S Pis) {ℓ : Label} {i : Ident} {S' : State}
    (hstep : TStep P S ℓ i S') : ∃ Δ', Δ.Le Δ' ∧ WT P Δ' S' := by
  obtain ⟨Φ, M, T⟩ := S
  cases hstep with
  | @«local» i t ℓ Φ' M' t' hi hl => exact lstep_preserves hP hmgu h hi hl
  | @done i hi =>
    have hi' : T i = some ⟨.nil, .run⟩ := hi
    obtain ⟨Γ, hU, hty⟩ := (h.tasks i _ hi').proc
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) .nil := hty
    cases hty' with
    | nil _ hpi =>
      exact ⟨Δ, NCtx.Le.refl Δ, Pis, h.update_task (by rw [hi']; exact Option.some_ne_none _)
        none (fun t' e => by cases e) (fun _ => hpi)⟩
  | @par i j k Q₁ Q₂ hi hj hk hjk =>
    have hi' : T i = some ⟨.par Q₁ Q₂, .run⟩ := hi
    have hj₀ : T j = none := hj
    have hk₀ : T k = none := hk
    have hne : T i ≠ none := by
      rw [hi']
      exact Option.some_ne_none _
    have htt := h.tasks i _ hi'
    obtain ⟨Γ, hU, hty⟩ := htt.proc
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.par Q₁ Q₂) := hty
    cases hty' with
    | @par _ _ _ Pi₁ Pi₂ _ _ hs h₁ h₂ =>
      -- the task moves from `i` to `j` with all its capabilities
      have hs₁ : (Pis i).Split PCtx.empty (Pis i) := fun w => Or.inl ⟨rfl, rfl⟩
      have w₁ := h.split_task hne hj₀ hs₁ none (fun t₁ e => by cases e) (fun _ w => rfl) htt
      -- and is divided between `j` and `k`
      have hj' : setAt (setAt T i none) j (some ⟨.par Q₁ Q₂, .run⟩) j ≠ none := by
        rw [setAt_same]
        exact Option.some_ne_none _
      have hk' : setAt (setAt T i none) j (some ⟨.par Q₁ Q₂, .run⟩) k = none := by
        rw [setAt_other _ _ (fun e => hjk e.symm)]
        by_cases hki : k = i
        · rw [hki, setAt_same]
        · rw [setAt_other _ _ hki]
          exact hk₀
      have hs₂ : (updPi (updPi Pis i PCtx.empty) j (Pis i) j).Split Pi₁ Pi₂ := by
        rw [updPi_same]
        exact hs
      have w₂ := w₁.split_task hj' hk' hs₂ (some ⟨Q₁, .run⟩)
        (fun t₁ e => by rw [← Option.some.inj e]; exact TaskTyped.run ⟨Γ, hU, h₁⟩)
        (fun e => by cases e) (TaskTyped.run ⟨Γ, hU, h₂⟩)
      rw [setAt_setAt] at w₂
      exact ⟨Δ, NCtx.Le.refl Δ, _, w₂⟩
  | @spawn i j q es Q hi hj =>
    have hi' : T i = some ⟨.act (.spawn q es) Q, .run⟩ := hi
    have hj₀ : T j = none := hj
    have hne : T i ≠ none := by
      rw [hi']
      exact Option.some_ne_none _
    obtain ⟨Γ, hU, hty⟩ := (h.tasks i _ hi').proc
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.spawn q es) Q) := hty
    cases hty' with
    | @spawn _ _ _ _ sig _ _ hs hall ha hnd hcaps hQ =>
      have hsplit := (PCtx.split_restrictL (Pis i) ((pCaps sig es).map Prod.fst)).symm
      have hnew : Typed P.D VSet.empty Γ Δ ((Pis i).restrictL ((pCaps sig es).map Prod.fst))
          (.act (.call q es) .nil) := by
        refine .call hs ha hnd (fun w τ hw => ?_)
          (.nil (fun x hx => False.elim hx) (fun w => ?_))
        · rw [PCtx.restrictL_of_mem (List.mem_map.mpr ⟨(w, τ), hw, rfl⟩)]
          exact hcaps w τ hw
        · by_cases hw : w ∈ (pCaps sig es).map Prod.fst
          · exact PCtx.eraseL_of_mem hw
          · rw [PCtx.eraseL_of_not_mem hw]
            exact PCtx.restrictL_of_not_mem hw
      exact ⟨Δ, NCtx.Le.refl Δ, _, h.split_task hne hj₀ hsplit (some ⟨Q, .run⟩)
        (fun t₁ e => by rw [← Option.some.inj e]; exact TaskTyped.run ⟨Γ, hU, hQ⟩)
        (fun e => by cases e) (TaskTyped.run ⟨Γ, hU, hnew⟩)⟩
  | @error i t e hi hr =>
    have hi' : T i = some t := hi
    exact ⟨Δ, NCtx.Le.refl Δ, _, h.remove_poison hi' e⟩

/-- **Theorem 1 (Subject reduction).** If `Δ ⊢ S` and `S —ℓ→ S'`, then either
`S' = ⊥` (and `ℓ` is `✓` or `δ`), or `Δ' ⊢ S'` for some `Δ' ⊇ Δ`. -/
theorem theorem1 {P : Program} (hP : P.Ok) (hmgu : MguTyped P.D) {Δ : NCtx} {S : State}
    {ℓ : Label} {o : Option State} (hwt : WT P Δ S) (hstep : Step P S ℓ o) :
    (o = none ∧ (ℓ = .ok ∨ ℓ = .dead)) ∨
      ∃ S' Δ', o = some S' ∧ Δ.Le Δ' ∧ WT P Δ' S' := by
  obtain ⟨Pis, h⟩ := hwt
  cases hstep with
  | task ht =>
    obtain ⟨Δ', hle, hwt'⟩ := tstep_preserves hP hmgu h ht
    exact Or.inr ⟨_, Δ', rfl, hle, hwt'⟩
  | haltOk _ => exact Or.inl ⟨rfl, Or.inl rfl⟩
  | haltDead _ _ => exact Or.inl ⟨rfl, Or.inr rfl⟩

/-- Theorem 1 for identified configurations (§3.1): the step of the state is
a step of a task, the state stays well-typed, and the set of used identities
still contains every task. -/
theorem theorem1_identified {P : Program} (hP : P.Ok) (hmgu : MguTyped P.D) {Δ : NCtx}
    {C C' : IConfig} {ℓ : Label} {i : Ident} (hwt : WT P Δ C.S) (hstep : IStep P C ℓ i C') :
    ∃ Δ', Δ.Le Δ' ∧ WT P Δ' C'.S ∧ (C.Ok → C'.Ok) := by
  cases hstep with
  | mk ht _ =>
    obtain ⟨Pis, h⟩ := hwt
    obtain ⟨Δ', hle, hwt'⟩ := tstep_preserves hP hmgu h ht
    exact ⟨Δ', hle, hwt', fun _ j hj => Or.inr hj⟩

/-- Theorem 1 along a finite execution: every state reached from a
well-typed state by steps that do not halt is well-typed under a world that
extends the first one. -/
theorem theorem1_star {P : Program} (hP : P.Ok) (hmgu : MguTyped P.D) {Δ : NCtx} {S S' : State}
    (hwt : WT P Δ S) (hexec : Star (fun S₁ S₂ => ∃ ℓ, Step P S₁ ℓ (some S₂)) S S') :
    ∃ Δ', Δ.Le Δ' ∧ WT P Δ' S' := by
  induction hexec with
  | refl => exact ⟨Δ, NCtx.Le.refl Δ, hwt⟩
  | tail _ hstep ih =>
    obtain ⟨Δ₁, hle₁, hwt₁⟩ := ih
    obtain ⟨ℓ, hs⟩ := hstep
    rcases theorem1 hP hmgu hwt₁ hs with ⟨e, _⟩ | ⟨S₂, Δ₂, e, hle₂, hwt₂⟩
    · cases e
    · rw [Option.some.inj e]
      exact ⟨Δ₂, fun n σ hn => hle₂ n σ (hle₁ n σ hn), hwt₂⟩

/-! ### Theorem 1 without the hypothesis `MguTyped`

`MguTyped` is proved (`mguTyped`, in `Unify`). The statements above keep it as
a premise; these are the same statements with it discharged, so Theorem 1
rests on the standing hypothesis `P.Ok` alone. -/

theorem lstep_preserves' {P : Program} (hP : P.Ok) {Δ : NCtx}
    {Φ : FStore} {M : MBoxes} {T : Tasks} {Pis : Ident → PCtx} (h : WTW P Δ ⟨Φ, M, T⟩ Pis)
    {i : Ident} {t : Task} (hi : T i = some t) {ℓ : Label} {Φ' : FStore} {M' : MBoxes}
    {t' : Task}
    (hl : LStep P (fun c => ∃ j tj, j ≠ i ∧ T j = some tj ∧ c ∈ tj.proc.bn) Φ M t ℓ Φ' M' t') :
    ∃ Δ', Δ.Le Δ' ∧ WT P Δ' ⟨Φ', M', setAt T i (some t')⟩ :=
  lstep_preserves hP (mguTyped P.D) h hi hl

theorem tstep_preserves' {P : Program} (hP : P.Ok) {Δ : NCtx}
    {S : State} {Pis : Ident → PCtx} (h : WTW P Δ S Pis) {ℓ : Label} {i : Ident} {S' : State}
    (hstep : TStep P S ℓ i S') : ∃ Δ', Δ.Le Δ' ∧ WT P Δ' S' :=
  tstep_preserves hP (mguTyped P.D) h hstep

/-- **Theorem 1 (Subject reduction)**, under the standing hypothesis `P.Ok`
only. -/
theorem theorem1' {P : Program} (hP : P.Ok) {Δ : NCtx} {S : State}
    {ℓ : Label} {o : Option State} (hwt : WT P Δ S) (hstep : Step P S ℓ o) :
    (o = none ∧ (ℓ = .ok ∨ ℓ = .dead)) ∨
      ∃ S' Δ', o = some S' ∧ Δ.Le Δ' ∧ WT P Δ' S' :=
  theorem1 hP (mguTyped P.D) hwt hstep

theorem theorem1_identified' {P : Program} (hP : P.Ok) {Δ : NCtx}
    {C C' : IConfig} {ℓ : Label} {i : Ident} (hwt : WT P Δ C.S) (hstep : IStep P C ℓ i C') :
    ∃ Δ', Δ.Le Δ' ∧ WT P Δ' C'.S ∧ (C.Ok → C'.Ok) :=
  theorem1_identified hP (mguTyped P.D) hwt hstep

theorem theorem1_star' {P : Program} (hP : P.Ok) {Δ : NCtx} {S S' : State}
    (hwt : WT P Δ S) (hexec : Star (fun S₁ S₂ => ∃ ℓ, Step P S₁ ℓ (some S₂)) S S') :
    ∃ Δ', Δ.Le Δ' ∧ WT P Δ' S' :=
  theorem1_star hP (mguTyped P.D) hwt hexec

/-- `Δ₀ ⊢ ⟨∅, ∅, {⟨P₀, run⟩}⟩` holds for a well-typed main process, with
`Π = ∅` (§4.1). -/
theorem initial_wt {P : Program} {P₀ : Proc}
    (hmain : Typed P.D VSet.empty Ctx.empty P.D.ext PCtx.empty P₀) (i₀ : Ident) :
    WT P P.D.ext ⟨fun _ => none, fun _ => none, setAt (fun _ => none) i₀ (some ⟨P₀, .run⟩)⟩ := by
  refine ⟨fun _ => PCtx.empty, ?_⟩
  constructor
  · exact ⟨[], fun n hn => absurd rfl hn⟩
  · exact ⟨[], fun n hn => absurd rfl hn⟩
  · refine ⟨[i₀], fun n hn => ?_⟩
    by_cases hni : n = i₀
    · exact List.mem_singleton.mpr hni
    · have hn' : setAt (fun _ => (none : Option Task)) i₀ (some ⟨P₀, .run⟩) n ≠ none := hn
      rw [setAt_other _ _ hni] at hn'
      exact absurd rfl hn'
  · intro n
    constructor
    · exact fun hn => Or.inr (Or.inr hn)
    · intro hn
      rcases hn with hn | hn | hn
      · exact absurd rfl hn
      · exact absurd rfl hn
      · exact hn
  · exact fun n hn => absurd rfl hn
  · exact fun n σ hn => hn
  · intro φ f hφ
    cases hφ
  · intro c q κ hc
    cases hc
  · intro n t hn
    have hn' : setAt (fun _ => (none : Option Task)) i₀ (some ⟨P₀, .run⟩) n = some t := hn
    by_cases hni : n = i₀
    · rw [hni, setAt_same] at hn'
      rw [← Option.some.inj hn']
      exact TaskTyped.run ⟨Ctx.empty, fun x τ m hx => (by cases hx), hmain⟩
    · rw [setAt_other _ _ hni] at hn'
      cases hn'
  · exact fun n hn w => rfl
  · exact fun n₁ n₂ w _ _ => rfl
  · intro w τ
    constructor
    · rintro ⟨n, hn⟩
      cases hn
    · rintro ⟨φ, _, hΦ, _⟩
      cases hΦ

end StreamLog
