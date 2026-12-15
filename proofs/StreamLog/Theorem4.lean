/-
StreamLog v0.11, §4.3: **Theorem 4(a) (@gpu transparency)**.

R-TAB-ALL / R-TAB-FAIL and R-GPU-ALL / R-GPU-FAIL have identical premises and
conclusions: the development states them as one rule each (`LStep.bulkAll`,
`Raises.bulkFail`) for every keyword other than `dfs`. So a task at
`d = @gpu all(t : p(ū))` and the same task at `d = tabled all(t : p(ū))` have the same
transitions, with the same label, store, mailboxes and successor (`theorem4_a_step`), and
raise the same errors (`theorem4_a_raises`); no other rule applies to either
(`LStep.bulk_inv`, `Raises.bulk_inv`). As the specification says, this holds by
construction and validates no backend: that an engine computes `ext(p)` is the backend
obligation of §3.6, tested, not proved. The other tasks of a state do not depend on the
keyword, so the two states have the same transitions up to the keyword: two states that
differ only in the keyword of one task (`Swap`) have the same transitions, with the same
label and actor, leading to the same state after that task's bulk step and to two states
that again differ only in the keyword after any other step (`theorem4_a_tstep`); they halt
alike (`theorem4_a_halt`); so `Swap ∪ Id` is a strong bisimulation of the labelled
transitions (`theorem4_a_bisim`).
-/
import StreamLog.Dynamic

namespace StreamLog

variable {P : Program}

/-- A task at a bulk query in status `run` makes no step but R-TAB-ALL / R-GPU-ALL. -/
theorem LStep.bulk_inv {others : Name → Prop} {Φ Φ' : FStore} {M M' : MBoxes} {kd : AllKind}
    {d t : Term} {p : PredSym} {ū : List Term} {Q : Proc} {l : Label} {t' : Task}
    (hk : kd ≠ .dfs) (h : LStep P others Φ M ⟨.act (.all kd d t p ū) Q, .run⟩ l Φ' M' t') :
    ∃ q s θ, p = .user q ∧ SetOf P (BulkAns P t q.sym ū) s ∧ IsMgu θ [d] [s] ∧
      l = .tau ∧ Φ' = Φ ∧ M' = M ∧ t' = ⟨Q.subst θ, .run⟩ := by
  cases h with
  | bulkAll _ hs hθ => exact ⟨_, _, _, rfl, hs, hθ, rfl, rfl, rfl, rfl⟩
  | query hq =>
    cases hq
    exact absurd rfl hk

/-- A task at a bulk query in status `run` raises no error but R-TAB-FAIL / R-GPU-FAIL. -/
theorem Raises.bulk_inv {Φ : FStore} {kd : AllKind} {d t : Term} {p : PredSym}
    {ū : List Term} {Q : Proc} {e : Err}
    (h : Raises P Φ ⟨.act (.all kd d t p ū) Q, .run⟩ e) :
    ∃ q s, p = .user q ∧ kd ≠ .dfs ∧ SetOf P (BulkAns P t q.sym ū) s ∧
      ¬ Unifiable [d] [s] ∧ e = .fail := by
  cases h with
  | bulkFail hk hs hu => exact ⟨_, _, rfl, hk, hs, hu, rfl⟩

/-- **Theorem 4(a), the steps.** A task at `@gpu all` and the same task at `tabled all`
have the same transitions. -/
theorem theorem4_a_step {others : Name → Prop} {Φ Φ' : FStore} {M M' : MBoxes}
    {d t : Term} {p : PredSym} {ū : List Term} {Q : Proc} {l : Label} {t' : Task} :
    LStep P others Φ M ⟨.act (.all .gpu d t p ū) Q, .run⟩ l Φ' M' t' ↔
      LStep P others Φ M ⟨.act (.all .tabled d t p ū) Q, .run⟩ l Φ' M' t' := by
  constructor
  · intro h
    obtain ⟨q, s, θ, rfl, hs, hθ, rfl, rfl, rfl, rfl⟩ := LStep.bulk_inv (by decide) h
    exact .bulkAll (by decide) hs hθ
  · intro h
    obtain ⟨q, s, θ, rfl, hs, hθ, rfl, rfl, rfl, rfl⟩ := LStep.bulk_inv (by decide) h
    exact .bulkAll (by decide) hs hθ

/-- **Theorem 4(a), the errors.** A task at `@gpu all` and the same task at `tabled all`
raise the same errors. -/
theorem theorem4_a_raises {Φ : FStore} {d t : Term} {p : PredSym} {ū : List Term} {Q : Proc}
    {e : Err} :
    Raises P Φ ⟨.act (.all .gpu d t p ū) Q, .run⟩ e ↔
      Raises P Φ ⟨.act (.all .tabled d t p ū) Q, .run⟩ e := by
  constructor
  · intro h
    obtain ⟨q, s, rfl, _, hs, hu, rfl⟩ := Raises.bulk_inv h
    exact .bulkFail (by decide) hs hu
  · intro h
    obtain ⟨q, s, rfl, _, hs, hu, rfl⟩ := Raises.bulk_inv h
    exact .bulkFail (by decide) hs hu

/-! ### Theorem 4(a) over states -/

/-- `S'` is `S` with the keyword of the bulk query of task `i` changed from `kd` to `kd'`;
everything else is the same. -/
def Swap (i : Ident) (kd kd' : AllKind) (S S' : State) : Prop :=
  ∃ d t p ū Q, S'.Φ = S.Φ ∧ S'.M = S.M ∧
    S.T i = some ⟨.act (.all kd d t p ū) Q, .run⟩ ∧
    S'.T i = some ⟨.act (.all kd' d t p ū) Q, .run⟩ ∧ ∀ j, j ≠ i → S'.T j = S.T j

theorem Swap.symm {i : Ident} {kd kd' : AllKind} {S S' : State} (h : Swap i kd kd' S S') :
    Swap i kd' kd S' S := by
  obtain ⟨d, t, p, ū, Q, hΦ, hM, hi, hi', hj⟩ := h
  exact ⟨d, t, p, ū, Q, hΦ.symm, hM.symm, hi', hi, fun j hne => (hj j hne).symm⟩

theorem setAt_eq_of_agree {T T' : Tasks} {i : Ident} (h : ∀ j, j ≠ i → T' j = T j)
    (o : Option Task) : setAt T' i o = setAt T i o := by
  funext k
  unfold setAt
  by_cases hk : k = i
  · simp [hk]
  · simp [hk, h k hk]

theorem setAt_agree {T T' : Tasks} {i : Ident} (h : ∀ j, j ≠ i → T' j = T j) (a : Ident)
    (o : Option Task) : ∀ j, j ≠ i → setAt T' a o j = setAt T a o j := by
  intro j hj
  unfold setAt
  by_cases hja : j = a
  · simp [hja]
  · simp [hja, h j hj]

theorem setAt_ne_apply {T : Tasks} {i a : Ident} (h : a ≠ i) (o : Option Task) :
    setAt T a o i = T i := by
  unfold setAt
  simp [Ne.symm h]

/-- The other tasks see the same binders in both states: the binders of the task at the bulk
query are those of its continuation, whatever the keyword. -/
theorem Swap.others {i a : Ident} {kd kd' : AllKind} {S S' : State} (h : Swap i kd kd' S S') :
    (fun c => ∃ j tj, j ≠ a ∧ S'.T j = some tj ∧ c ∈ tj.proc.bn) =
      (fun c => ∃ j tj, j ≠ a ∧ S.T j = some tj ∧ c ∈ tj.proc.bn) := by
  obtain ⟨d, t, p, ū, Q, _, _, hi, hi', hj⟩ := h
  funext c
  apply propext
  constructor
  · rintro ⟨j, tj, hja, hTj, hc⟩
    by_cases hji : j = i
    · subst hji
      rw [hi'] at hTj
      cases hTj
      exact ⟨j, _, hja, hi, hc⟩
    · exact ⟨j, tj, hja, by rw [← hj j hji]; exact hTj, hc⟩
  · rintro ⟨j, tj, hja, hTj, hc⟩
    by_cases hji : j = i
    · subst hji
      rw [hi] at hTj
      cases hTj
      exact ⟨j, _, hja, hi', hc⟩
    · exact ⟨j, tj, hja, by rw [hj j hji]; exact hTj, hc⟩

/-- **Theorem 4(a) over states.** If `S'` is `S` with the keyword of task `i` changed between
`tabled all` and `@gpu all`, every transition of `S` is a transition of `S'` with the same
label and actor: the bulk step of task `i` leads to the same state, any other step to two
states that again differ only in that keyword. -/
theorem theorem4_a_tstep {kd kd' : AllKind} (hk : kd ≠ .dfs) (hk' : kd' ≠ .dfs) {i : Ident}
    {S S' : State} (hS : Swap i kd kd' S S') {ℓ : Label} {a : Ident} {S₁ : State}
    (hs : TStep P S ℓ a S₁) :
    ∃ S₁', TStep P S' ℓ a S₁' ∧ (S₁' = S₁ ∨ Swap i kd kd' S₁ S₁') := by
  have hoth := Swap.others (a := a) hS
  obtain ⟨d, t, p, ū, Q, hΦ, hM, hi, hi', hj⟩ := hS
  by_cases hai : a = i
  · subst hai
    cases hs with
    | «local» ht hl =>
      rw [hi] at ht
      cases ht
      obtain ⟨q, s, θ, rfl, hset, hθ, rfl, rfl, rfl, rfl⟩ := LStep.bulk_inv hk hl
      refine ⟨_, TStep.local hi' (.bulkAll hk' hset hθ), Or.inl ?_⟩
      rw [hΦ, hM, setAt_eq_of_agree hj]
    | done ht => rw [hi] at ht; cases ht
    | par ht _ _ _ => rw [hi] at ht; cases ht
    | spawn ht _ => rw [hi] at ht; cases ht
    | error ht hr =>
      rw [hi] at ht
      cases ht
      obtain ⟨q, s, rfl, _, hset, hu, rfl⟩ := Raises.bulk_inv hr
      refine ⟨_, TStep.error hi' (.bulkFail hk' hset hu), Or.inl ?_⟩
      rw [hΦ, hM, setAt_eq_of_agree hj]
      rfl
  · have hTa : S'.T a = S.T a := hj a hai
    have hne : ∀ j, S.T j = none → j ≠ i := fun j hj' e => by
      subst e
      rw [hi] at hj'
      cases hj'
    cases hs with
    | «local» ht hl =>
      refine ⟨_, TStep.local (hTa ▸ ht) (by rw [hoth, hΦ, hM]; exact hl),
        Or.inr ⟨d, t, p, ū, Q, rfl, rfl, ?_, ?_, setAt_agree hj a _⟩⟩
      · show setAt S.T a _ i = _
        rw [setAt_ne_apply hai]
        exact hi
      · show setAt S'.T a _ i = _
        rw [setAt_ne_apply hai]
        exact hi'
    | done ht =>
      refine ⟨_, TStep.done (hTa ▸ ht), Or.inr ⟨d, t, p, ū, Q, hΦ, hM, ?_, ?_, setAt_agree hj a _⟩⟩
      · show setAt S.T a _ i = _
        rw [setAt_ne_apply hai]
        exact hi
      · show setAt S'.T a _ i = _
        rw [setAt_ne_apply hai]
        exact hi'
    | par ht hj₁ hk₁ hjk =>
      rename_i j₁ k₁ Q₁ Q₂
      have h₁ : j₁ ≠ i := hne j₁ hj₁
      have h₂ : k₁ ≠ i := hne k₁ hk₁
      refine ⟨_, TStep.par (hTa ▸ ht) (by rw [hj j₁ h₁]; exact hj₁) (by rw [hj k₁ h₂]; exact hk₁) hjk,
        Or.inr ⟨d, t, p, ū, Q, hΦ, hM, ?_, ?_, ?_⟩⟩
      · show setAt (setAt (setAt S.T a none) j₁ _) k₁ _ i = _
        rw [setAt_ne_apply h₂, setAt_ne_apply h₁, setAt_ne_apply hai]
        exact hi
      · show setAt (setAt (setAt S'.T a none) j₁ _) k₁ _ i = _
        rw [setAt_ne_apply h₂, setAt_ne_apply h₁, setAt_ne_apply hai]
        exact hi'
      · exact setAt_agree (setAt_agree (setAt_agree hj a _) j₁ _) k₁ _
    | spawn ht hj₁ =>
      rename_i j₁ _ _ _
      have h₁ : j₁ ≠ i := hne j₁ hj₁
      refine ⟨_, TStep.spawn (hTa ▸ ht) (by rw [hj j₁ h₁]; exact hj₁),
        Or.inr ⟨d, t, p, ū, Q, hΦ, hM, ?_, ?_, ?_⟩⟩
      · show setAt (setAt S.T a _) j₁ _ i = _
        rw [setAt_ne_apply h₁, setAt_ne_apply hai]
        exact hi
      · show setAt (setAt S'.T a _) j₁ _ i = _
        rw [setAt_ne_apply h₁, setAt_ne_apply hai]
        exact hi'
      · exact setAt_agree (setAt_agree hj a _) j₁ _
    | error ht hr =>
      refine ⟨_, TStep.error (hTa ▸ ht) (hΦ ▸ hr), Or.inr ⟨d, t, p, ū, Q, ?_, hM, ?_, ?_,
        setAt_agree hj a _⟩⟩
      · show poison S'.Φ _ _ = poison S.Φ _ _
        rw [hΦ]
      · show setAt S.T a _ i = _
        rw [setAt_ne_apply hai]
        exact hi
      · show setAt S'.T a _ i = _
        rw [setAt_ne_apply hai]
        exact hi'

/-- **Theorem 4(a) over states, halting.** The two states halt alike: neither is empty, and
one is deadlocked iff the other is. -/
theorem theorem4_a_halt {kd kd' : AllKind} (hk : kd ≠ .dfs) (hk' : kd' ≠ .dfs) {i : Ident}
    {S S' : State} (hS : Swap i kd kd' S S') {ℓ : Label} :
    Step P S ℓ none ↔ Step P S' ℓ none := by
  have one : ∀ {kd kd' : AllKind}, kd ≠ .dfs → kd' ≠ .dfs → ∀ {S S' : State},
      Swap i kd kd' S S' → Step P S ℓ none → Step P S' ℓ none := by
    intro kd kd' hk hk' S S' hS h
    obtain ⟨d, t, p, ū, Q, _, _, hi, hi', _⟩ := id hS
    cases h with
    | haltOk hall => exact absurd (hall i) (by rw [hi]; simp)
    | haltDead _ hno =>
      refine .haltDead ⟨i, by rw [hi']; simp⟩ ?_
      rintro ⟨ℓ₁, a, S₁', hs'⟩
      obtain ⟨S₁, hs, _⟩ := theorem4_a_tstep hk' hk hS.symm hs'
      exact hno ⟨ℓ₁, a, S₁, hs⟩
  exact ⟨one hk hk' hS, one hk' hk hS.symm⟩

/-- **Theorem 4(a) over states, as a bisimulation.** `Swap ∪ Id` relates states with the same
transitions: each transition of one is matched by a transition of the other with the same
label and actor, into related states, in both directions, and they halt alike. -/
theorem theorem4_a_bisim {kd kd' : AllKind} (hk : kd ≠ .dfs) (hk' : kd' ≠ .dfs) {i : Ident}
    {S S' : State} (hS : S = S' ∨ Swap i kd kd' S S') :
    (∀ ℓ a S₁, TStep P S ℓ a S₁ → ∃ S₁', TStep P S' ℓ a S₁' ∧
      (S₁ = S₁' ∨ Swap i kd kd' S₁ S₁')) ∧
    (∀ ℓ a S₁', TStep P S' ℓ a S₁' → ∃ S₁, TStep P S ℓ a S₁ ∧
      (S₁ = S₁' ∨ Swap i kd kd' S₁ S₁')) ∧
    (∀ ℓ, Step P S ℓ none ↔ Step P S' ℓ none) := by
  rcases hS with rfl | hS
  · exact ⟨fun _ _ S₁ hs => ⟨S₁, hs, Or.inl rfl⟩, fun _ _ S₁ hs => ⟨S₁, hs, Or.inl rfl⟩,
      fun _ => Iff.rfl⟩
  refine ⟨fun ℓ a S₁ hs => ?_, fun ℓ a S₁' hs' => ?_, fun ℓ => theorem4_a_halt hk hk' hS⟩
  · obtain ⟨S₁', hs', h⟩ := theorem4_a_tstep hk hk' hS hs
    exact ⟨S₁', hs', h.elim (fun e => Or.inl e.symm) Or.inr⟩
  · obtain ⟨S₁, hs, h⟩ := theorem4_a_tstep hk' hk hS.symm hs'
    exact ⟨S₁, hs, h.elim (fun e => Or.inl e) (fun h => Or.inr h.symm)⟩

end StreamLog
