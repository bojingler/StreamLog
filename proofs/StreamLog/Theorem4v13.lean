/-
StreamLog v0.13, §4.3: **Theorem 4 for the calculus of v0.13**, with ends, capabilities in
messages and groups, a step being a rule followed by settling. The three equivalences are
those of §3.2 (`Equiv13`), stated between the configurations themselves.

`S.des i kd d t q ū Q` is the state `S` with the designated task `i` at
`(d = kd all(t : q(ū))) . Q` in status `run`: `S_all`, `S_tab`, `S_gpu` for the keywords
`dfs`, `tabled`, `gpu`. The three processes have the same free names, binders and
capabilities, so the rest of the state sees the same (`Twin13`): the same channels are closed
and abandoned, the same groups have members, and settling does the same.

* **(a)** `theorem4_a_13`: `S_gpu ∼ S_tab`, for every state and program, no hypothesis.
* **(b)** `theorem4_b_13_core`: if the search tree is finite, `S_all ≈ S_tab` and
  `S_all ≈ S_gpu`; so `≈ₜᵣ` (`WBisimilar.traceEq`). The witness is the sketch's `𝓡`
  (`AllBulk13`): on the left the task is at `all` before its query or at a search
  configuration reached from the root, on the right at the bulk form, everything else is
  equal. New in v0.13: a designated task whose group gets a mark is killed on both sides, from
  every status `𝓡` allows, into the same state.
* **(c)** `theorem4_c_13_core`: if the tree is infinite, `S_all ≈ S_Ω` (`Omega13`), so
  `Tr(S_all) = Tr(S_Ω)`; `theorem4_c_13_traces_core`: `Tr(S_all) ⊆ Tr(S_tab)`, `Tr(S_gpu)`;
  `theorem4_c_13_no_continuation`: in every execution from `S_all` the designated task is at its
  query, or was killed by R-KILL, so it never reaches its continuation. If the designated task
  is in no group (`grp i = ⊤`), no state reached halts and no trace has an outcome label
  (`theorem4_c_13_no_outcome`), and a halting `S_tab` is not trace equivalent
  (`theorem4_c_13_strict`). In a group these three statements are false (regression case T4-2).

The state must be well-typed and *settled* (§3.1), as every state of an execution is: in a
state that is only well-typed (b) and the inclusion of (c) are false (regression case T4-1).
What the search and the bulk set have to do with each other enters as in the older calculi:
`TreeOk` (the program and the root of the tree) and `CollectsBulk` (Theorem 5 and the reading
of `ext`), both statements about the program and the query, not about states.
`Theorem4v13Inst` discharges them from the standing hypotheses and the typing of the state.
-/
import StreamLog.Omega13
import StreamLog.Progress13
import StreamLog.Theorem4Bisim

namespace StreamLog

section Lemmas

variable {P : Program} {S : State13} {i : Ident}

theorem killed_put {t : Task} {Q : Proc} : (S.put i t).killed i Q = S.killed i Q := by
  show ({ S with Φ := _, M := _, T := setAt (setAt S.T i (some t)) i none } : State13) = _
  rw [setAt_setAt]
  rfl

theorem failed_put {t : Task} {Q : Proc} {e : Err} :
    (S.put i t).failed i Q e = S.failed i Q e := by
  show ({ S with Φ := _, M := _, T := setAt (setAt S.T i (some t)) i none, G := _ } : State13) = _
  simp only [setAt_setAt, markG_put]
  rfl

theorem errLabel_put {t : Task} {e : Err} : (S.put i t).errLabel i e = S.errLabel i e := rfl

/-- A rule that changes the task only. -/
theorem Rule13.here {t t' : Task} {ℓ : Label13} (hi : S.T i = some t) (hd : ¬ Doomed S i)
    (hl : LStep13 P S (Others13 S i) t ℓ S.Φ S.M t') : Rule13 P S ℓ i (S.put i t') :=
  .local hi hd hl

/-- R-ERROR, in a group or not. -/
theorem Rule13.fail {t : Task} {e : Err} (hi : S.T i = some t) (hd : ¬ Doomed S i)
    (hr : Raises13 P S t e) : Rule13 P S (S.errLabel i e) i (S.failed i t.proc e) := by
  cases hg : S.grp i with
  | none =>
    have h := Rule13.error hi hd hr hg
    have e₁ : S.errLabel i e = .err e := by simp only [State13.errLabel, hg]
    have e₂ : S.failed i t.proc e = { S with
        Φ := poison S.Φ t.proc e, M := markM S.M t.proc e, T := setAt S.T i none } := by
      simp only [State13.failed, hg]
    rw [e₁, e₂]; exact h
  | some g =>
    have h := Rule13.caught hi hd hr hg
    have e₁ : S.errLabel i e = .caught e := by simp only [State13.errLabel, hg]
    have e₂ : S.failed i t.proc e = { S with
        Φ := poison S.Φ t.proc e, M := markM S.M t.proc e, T := setAt S.T i none,
        G := markG S g e } := by
      simp only [State13.failed, hg]
    rw [e₁, e₂]; exact h

theorem Star.first {α : Type} {R : α → α → Prop} {a b : α} (h : Star R a b) :
    a = b ∨ ∃ c, R a c := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hs ih =>
    rcases ih with rfl | h
    · exact Or.inr ⟨_, hs⟩
    · exact Or.inr h

end Lemmas

section T4

variable {P : Program} {d t : Term} {q : Ref} {ū : List Term} {Q : Proc}

/-- The process of the designated task. -/
local notation "⟪" k "⟫" => Proc.act (Action.all k d t (PredSym.user q) ū) Q
local notation "root" => ([rootBranch (PredSym.user q) ū], ([] : List Term))

/-! ### The steps of the designated task -/

/-- The steps of a task at a bulk form: R-TAB-ALL / R-GPU-ALL, R-TAB-FAIL / R-GPU-FAIL, or,
if it is doomed, R-KILL. -/
theorem Rule13.bulk_inv {S S₁ : State13} {i : Ident} {k : AllKind} {ℓ : Label13} (hk : k ≠ .dfs)
    (hi : S.T i = some ⟨⟪k⟫, .run⟩) (h : Rule13 P S ℓ i S₁) :
    (¬ Doomed S i ∧ ∃ s θ, SetOf P (BulkAns P t q.sym ū) s ∧ IsMgu θ [d] [s] ∧ ℓ = .tau ∧
      S₁ = S.put i ⟨Q.subst θ, .run⟩) ∨
    (¬ Doomed S i ∧ ∃ s, SetOf P (BulkAns P t q.sym ū) s ∧ ¬ Unifiable [d] [s] ∧
      ℓ = S.errLabel i .fail ∧ S₁ = S.failed i ⟪k⟫ .fail) ∨
    (Doomed S i ∧ ℓ = .tau ∧ S₁ = S.killed i ⟪k⟫) := by
  cases h with
  | «local» hT hd hl =>
    rw [hi] at hT
    cases hT
    cases hl with
    | query hq => cases hq; exact absurd rfl hk
    | bulkAll _ hs hθ => exact Or.inl ⟨hd, _, _, hs, hθ, rfl, rfl⟩
    | send hv => cases hv
    | sendBlk hv => cases hv
    | out hv => cases hv
    | recv hv => cases hv
    | recvEmpty hv => cases hv
    | inp hv => cases hv
  | done hT => rw [hi] at hT; cases hT
  | par hT => rw [hi] at hT; cases hT
  | spawn hT => rw [hi] at hT; cases hT
  | group hT => rw [hi] at hT; cases hT
  | error hT hd hr hg =>
    rw [hi] at hT
    cases hT
    cases hr with
    | bulkFail _ hs hu =>
      refine Or.inr (Or.inl ⟨hd, _, hs, hu, ?_, ?_⟩)
      · simp only [State13.errLabel, hg]
      · simp only [State13.failed, hg]
    | sendGone hv => cases hv
    | recvEnd hv => cases hv
    | recvEndErr hv => cases hv
  | caught hT hd hr hg =>
    rw [hi] at hT
    cases hT
    cases hr with
    | bulkFail _ hs hu =>
      refine Or.inr (Or.inl ⟨hd, _, hs, hu, ?_, ?_⟩)
      · simp only [State13.errLabel, hg]
      · simp only [State13.failed, hg]
    | sendGone hv => cases hv
    | recvEnd hv => cases hv
    | recvEndErr hv => cases hv
  | wakeDoomed hT hs _ =>
    rw [hi] at hT
    cases hT
    rcases hs with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
  | kill hT _ hd =>
    rw [hi] at hT
    cases hT
    exact Or.inr (Or.inr ⟨hd, rfl, rfl⟩)

variable (P d t q ū Q) in
/-- The statuses the relation `𝓡` allows on the `all` side: before the query, or at a search
configuration reached from the root. -/
def DesSt (st : Status) : Prop :=
  st = .run ∨ ∃ Ξ A, st = .srch Ξ A ∧ Star (SearchStep P ⟪.dfs⟫) root (Ξ, A)

variable (P d t q ū Q) in
/-- A step of the search: R-QUERY, or R-SEARCH / R-ALL-ANS. -/
def SearchMove (st st' : Status) : Prop :=
  (st = .run ∧ st' = .srch [rootBranch (.user q) ū] []) ∨
    ∃ c c' : Stack × List Term, st = .srch c.1 c.2 ∧ st' = .srch c'.1 c'.2 ∧
      SearchStep P ⟪.dfs⟫ c c'

theorem DesSt.move {st st' : Status} (h : DesSt P d t q ū Q st)
    (hm : SearchMove P d t q ū Q st st') : DesSt P d t q ū Q st' := by
  rcases hm with ⟨_, rfl⟩ | ⟨c, c', rfl, rfl, hs⟩
  · exact Or.inr ⟨_, _, rfl, .refl⟩
  · rcases h with h | ⟨Ξ, A, h, hp⟩
    · cases h
    · cases h; exact Or.inr ⟨_, _, rfl, hp.tail hs⟩

/-- A step of the search is a rule of the designated task that changes its status only. -/
theorem SearchMove.rule {S : State13} {i : Ident} {st st' : Status}
    (hm : SearchMove P d t q ū Q st st') (hi : S.T i = some ⟨⟪.dfs⟫, st⟩) (hd : ¬ Doomed S i) :
    Rule13 P S .tau i (S.put i ⟨⟪.dfs⟫, st'⟩) := by
  rcases hm with ⟨rfl, rfl⟩ | ⟨c, c', rfl, rfl, hs⟩
  · exact .here hi hd (.query .all)
  · rcases hs.all_inv with ⟨hs, hA⟩ | ⟨r, Ξ, η, h₁, hη, h₂, h₃⟩
    · rw [hA]; exact .here hi hd (.search .all hs)
    · rw [h₂, h₃]; rw [h₁] at hi; exact .here hi hd (.allAns hη)

/-- The steps of a task at `all` in a status of `𝓡`: a step of the search, R-ALL-DONE or
R-ALL-FAIL on the empty stack, or, if the task is doomed, R-KILL. -/
theorem Rule13.all_inv {S S₁ : State13} {i : Ident} {st : Status} {ℓ : Label13}
    (hi : S.T i = some ⟨⟪.dfs⟫, st⟩) (hst : DesSt P d t q ū Q st) (h : Rule13 P S ℓ i S₁) :
    (¬ Doomed S i ∧ ∃ st', SearchMove P d t q ū Q st st' ∧ ℓ = .tau ∧
      S₁ = S.put i ⟨⟪.dfs⟫, st'⟩) ∨
    (¬ Doomed S i ∧ ∃ A s θ, Star (SearchStep P ⟪.dfs⟫) root ([], A) ∧
      SetOf P (fun v => v ∈ A) s ∧ IsMgu θ [d] [s] ∧ ℓ = .tau ∧
      S₁ = S.put i ⟨Q.subst θ, .run⟩) ∨
    (¬ Doomed S i ∧ ∃ A s, Star (SearchStep P ⟪.dfs⟫) root ([], A) ∧
      SetOf P (fun v => v ∈ A) s ∧ ¬ Unifiable [d] [s] ∧ ℓ = S.errLabel i .fail ∧
      S₁ = S.failed i ⟪.dfs⟫ .fail) ∨
    (Doomed S i ∧ ℓ = .tau ∧ S₁ = S.killed i ⟪.dfs⟫) := by
  have hsrch : ∀ {Ξ A}, st = .srch Ξ A → Star (SearchStep P ⟪.dfs⟫) root (Ξ, A) := by
    intro Ξ A e
    rcases hst with e' | ⟨Ξ', A', e', hp⟩
    · rw [e] at e'; cases e'
    · rw [e] at e'; cases e'; exact hp
  have hfail : ∀ {e}, Raises13 P S ⟨⟪.dfs⟫, st⟩ e → e = .fail ∧ ∃ A s,
      Star (SearchStep P ⟪.dfs⟫) root ([], A) ∧ SetOf P (fun v => v ∈ A) s ∧
        ¬ Unifiable [d] [s] := by
    intro e hr
    generalize hX : (⟨⟪.dfs⟫, st⟩ : Task) = X at hr
    cases hr with
    | allFail hs hu => cases hX; exact ⟨rfl, _, _, hsrch rfl, hs, hu⟩
    | bulkFail hk => cases hX; exact absurd rfl hk
    | sendGone hv => cases hX; cases hv
    | recvEnd hv => cases hX; cases hv
    | recvEndErr hv => cases hX; cases hv
    | unifyFail _ => cases hX
    | waitErr _ => cases hX
    | onceNo => cases hX
    | onErr _ _ _ _ _ => cases hX
  cases h with
  | «local» hT hd hl =>
    rw [hi] at hT
    cases hT
    generalize hX : (⟨⟪.dfs⟫, st⟩ : Task) = X at hl
    cases hl with
    | query hq =>
      cases hX; cases hq
      exact Or.inl ⟨hd, _, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩
    | @search _ _ _ _ Ξ Ξ' A hq hs =>
      cases hX; cases hq
      exact Or.inl ⟨hd, .srch Ξ' A, Or.inr ⟨(Ξ, A), (Ξ', A), rfl, rfl, fun _ => False,
        fun _ => none, fun _ => none, .search .all hs⟩, rfl, rfl⟩
    | @allAns _ _ _ _ _ r Ξ A η hη =>
      cases hX
      exact Or.inl ⟨hd, .srch Ξ (A ++ [t.subst η]), Or.inr ⟨((r, .nil) :: Ξ, A),
        (Ξ, A ++ [t.subst η]), rfl, rfl, fun _ => False, fun _ => none, fun _ => none,
        .allAns hη⟩, rfl, rfl⟩
    | allDone hs hθ =>
      cases hX
      exact Or.inr (Or.inl ⟨hd, _, _, _, hsrch rfl, hs, hθ, rfl, rfl⟩)
    | bulkAll hk => cases hX; exact absurd rfl hk
    | send hv => cases hX; cases hv
    | sendBlk hv => cases hX; cases hv
    | out hv => cases hX; cases hv
    | recv hv => cases hX; cases hv
    | recvEmpty hv => cases hX; cases hv
    | inp hv => cases hX; cases hv
    | wakeF _ _ => cases hX; rcases hst with e | ⟨_, _, e, _⟩ <;> cases e
    | wakeC _ _ => cases hX; rcases hst with e | ⟨_, _, e, _⟩ <;> cases e
    | wakeB _ _ => cases hX; rcases hst with e | ⟨_, _, e, _⟩ <;> cases e
    | _ => cases hX
  | done hT => rw [hi] at hT; cases hT
  | par hT => rw [hi] at hT; cases hT
  | spawn hT => rw [hi] at hT; cases hT
  | group hT => rw [hi] at hT; cases hT
  | error hT hd hr hg =>
    rw [hi] at hT
    cases hT
    obtain ⟨rfl, A, s, hp, hs, hu⟩ := hfail hr
    refine Or.inr (Or.inr (Or.inl ⟨hd, A, s, hp, hs, hu, ?_, ?_⟩))
    · simp only [State13.errLabel, hg]
    · simp only [State13.failed, hg]
  | caught hT hd hr hg =>
    rw [hi] at hT
    cases hT
    obtain ⟨rfl, A, s, hp, hs, hu⟩ := hfail hr
    refine Or.inr (Or.inr (Or.inl ⟨hd, A, s, hp, hs, hu, ?_, ?_⟩))
    · simp only [State13.errLabel, hg]
    · simp only [State13.failed, hg]
  | wakeDoomed hT hs _ =>
    rw [hi] at hT
    cases hT
    rcases hst with rfl | ⟨_, _, rfl, _⟩ <;>
      rcases hs with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
  | kill hT _ hd =>
    rw [hi] at hT
    cases hT
    exact Or.inr (Or.inr (Or.inr ⟨hd, rfl, rfl⟩))

theorem DesSt.kill {S : State13} {i : Ident} {st : Status} (hst : DesSt P d t q ū Q st)
    (hi : S.T i = some ⟨⟪.dfs⟫, st⟩) (hd : Doomed S i) :
    Rule13 P S .tau i (S.killed i ⟪.dfs⟫) := by
  refine .kill hi ?_ hd
  rcases hst with rfl | ⟨Ξ, A, rfl, _⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨Ξ, A, rfl⟩

/-! ### Theorem 4(a) -/

/-- **Theorem 4(a), the steps.** The two bulk forms have the same transitions: those of the
designated task lead to the same state, those of another task to two states that differ in the
keyword again. -/
theorem theorem4_a_13_step {S S₁ : State13} {i a : Ident} {k₁ k₂ : AllKind} {ℓ : Label13}
    (h₁ : k₁ ≠ .dfs) (h₂ : k₂ ≠ .dfs) (h : TStep13 P (S.des i k₁ d t q ū Q) ℓ a S₁) :
    ∃ S₂, TStep13 P (S.des i k₂ d t q ū Q) ℓ a S₂ ∧
      (S₁ = S₂ ∨ ∃ S' : State13, S₁ = S'.des i k₁ d t q ū Q ∧ S₂ = S'.des i k₂ d t q ū Q) := by
  have hi : (S.des i k₁ d t q ū Q).T i = some ⟨⟪k₁⟫, .run⟩ := put_T_same
  have hi' : (S.des i k₂ d t q ū Q).T i = some ⟨⟪k₂⟫, .run⟩ := put_T_same
  by_cases ha : a = i
  · subst ha
    obtain ⟨S'', hr, rfl⟩ := h
    rcases hr.bulk_inv h₁ hi with ⟨hd, s, θ, hs, hθ, rfl, rfl⟩ | ⟨hd, s, hs, hu, rfl, rfl⟩ |
      ⟨hd, rfl, rfl⟩
    · refine ⟨_, ⟨_, .here hi' hd (.bulkAll h₂ hs hθ), rfl⟩, Or.inl ?_⟩
      simp only [State13.des, put_put]
    · refine ⟨_, ⟨_, .fail hi' hd (.bulkFail h₂ hs hu), rfl⟩, Or.inl ?_⟩
      simp only [State13.des, failed_put]
      rfl
    · refine ⟨_, ⟨_, .kill hi' (Or.inl rfl) hd, rfl⟩, Or.inl ?_⟩
      show settle _ = settle ((S.put a _).killed a _)
      simp only [State13.des, killed_put]
      rfl
  · obtain ⟨hs, hT, _⟩ := h.transport (t := ⟨⟪k₂⟫, .run⟩) ha hi rfl rfl
    refine ⟨_, by simpa only [State13.des, put_put] using hs, Or.inr ⟨S₁, (put_self hT).symm, rfl⟩⟩

variable (d t q ū Q) in
/-- The relation of Theorem 4(a): equal, or different in the keyword of the designated task. -/
def KwSwap (i : Ident) (k₁ k₂ : AllKind) (o o' : Option State13) : Prop :=
  o = o' ∨ ∃ S : State13, o = some (S.des i k₁ d t q ū Q) ∧ o' = some (S.des i k₂ d t q ū Q)

theorem kwSwap_sim {i : Ident} {k₁ k₂ : AllKind} (h₁ : k₁ ≠ .dfs) (h₂ : k₂ ≠ .dfs) :
    StrongSim (CStep P) (CStep P) (KwSwap d t q ū Q i k₁ k₂) := by
  rintro o o' ℓ o₁ (rfl | ⟨S, rfl, rfl⟩) hs
  · exact ⟨o₁, hs, Or.inl rfl⟩
  · cases hs with
    | mk hs =>
      cases hs with
      | task hs =>
        obtain ⟨S₂, hs', h⟩ := theorem4_a_13_step h₁ h₂ hs
        refine ⟨some S₂, .mk (.task hs'), ?_⟩
        rcases h with rfl | ⟨S', rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨S', rfl, rfl⟩
      | haltOk h => exact absurd ((put_T_same (S := S)).symm.trans (h i)) (by simp)
      | haltDead _ hno =>
        refine ⟨none, .mk (.haltDead ⟨i, ?_⟩ ?_), Or.inl rfl⟩
        · rw [show (S.des i k₂ d t q ū Q).T i = _ from put_T_same]; exact Option.some_ne_none _
        · rintro ⟨ℓ', a, S₂, hs⟩
          obtain ⟨S₁, hs', _⟩ := theorem4_a_13_step h₂ h₁ hs
          exact hno ⟨ℓ', a, S₁, hs'⟩

/-- **Theorem 4(a) (transparency), v0.13.** `S_gpu ∼ S_tab`, for every state (well-typed,
settled or not), every program and every group of the designated task. -/
theorem theorem4_a_13 (P : Program) (S : State13) (i : Ident) (d t : Term) (q : Ref)
    (ū : List Term) (Q : Proc) :
    Bisimilar (CStep P) (CStep P) (some (S.des i .gpu d t q ū Q))
      (some (S.des i .tabled d t q ū Q)) := by
  refine ⟨KwSwap d t q ū Q i .gpu .tabled, kwSwap_sim (by simp) (by simp), ?_,
    Or.inr ⟨S, rfl, rfl⟩⟩
  refine (kwSwap_sim (i := i) (d := d) (t := t) (q := q) (ū := ū) (Q := Q) (k₁ := .tabled)
    (k₂ := .gpu) (by simp) (by simp)).congr fun o o' => ?_
  constructor
  · rintro (rfl | ⟨S, rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨S, rfl, rfl⟩
  · rintro (rfl | ⟨S, rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨S, rfl, rfl⟩

/-! ### Theorem 4(b) -/

/-- The search of the designated task, as `τ` steps of the state. -/
theorem search_taus {S : State13} {i : Ident} (hP : P.Ok) (hout : P.OutcomesTyped)
    (hG : Good13 P S) (hd : ¬ Doomed S i) {c c' : Stack × List Term}
    (hc : Star (SearchStep P ⟪.dfs⟫) c c') (hi : S.T i = some ⟨⟪.dfs⟫, .srch c.1 c.2⟩) :
    Star (fun X Y => TStep13 P X .tau i Y) S (S.put i ⟨⟪.dfs⟫, .srch c'.1 c'.2⟩) ∧
      Good13 P (S.put i ⟨⟪.dfs⟫, .srch c'.1 c'.2⟩) := by
  induction hc with
  | refl => rw [put_self hi]; exact ⟨.refl, hG⟩
  | @tail b c' _ hs ih =>
    obtain ⟨ih, hG'⟩ := ih
    have hi' : (S.put i ⟨⟪.dfs⟫, .srch b.1 b.2⟩).T i = some ⟨⟪.dfs⟫, .srch b.1 b.2⟩ :=
      put_T_same
    have hr := SearchMove.rule (P := P) (st' := .srch c'.1 c'.2)
      (Or.inr ⟨b, c', rfl, rfl, hs⟩) hi' hd
    have hstep : TStep13 P (S.put i ⟨⟪.dfs⟫, .srch b.1 b.2⟩) .tau i
        (S.put i ⟨⟪.dfs⟫, .srch c'.1 c'.2⟩) :=
      ⟨_, hr, by rw [settle_status hi', hG'.settle_eq, put_put]⟩
    exact ⟨ih.tail hstep, hG'.step hP hout hstep⟩

/-- A step of the search from a state of the relation: only the status changes. -/
theorem SearchMove.tstep {S : State13} {i : Ident} {st st' : Status} (hG : Good13 P S)
    (hm : SearchMove P d t q ū Q st st') (hi : S.T i = some ⟨⟪.dfs⟫, st⟩) (hd : ¬ Doomed S i) :
    TStep13 P S .tau i (S.put i ⟨⟪.dfs⟫, st'⟩) :=
  ⟨_, hm.rule hi hd, by rw [settle_status hi, hG.settle_eq]⟩

variable (P d t q ū Q) in
/-- `𝓡 ∪ Id` of the sketch: the designated task is at `all`, before its query or at a search
configuration reached from the root, on the left, and at the bulk form `k` on the right;
everything else is equal. The state is well-typed and settled. -/
inductive AllBulk13 (i : Ident) (k : AllKind) : Option State13 → Option State13 → Prop where
  | same (o : Option State13) : AllBulk13 i k o o
  | des {S : State13} {st : Status} : Good13 P S → S.T i = some ⟨⟪.dfs⟫, st⟩ →
      DesSt P d t q ū Q st → AllBulk13 i k (some S) (some (S.put i ⟨⟪k⟫, .run⟩))

section BC

variable {S : State13} {i : Ident} {k : AllKind} {st : Status}

/-- A step of another task, on the side of `all`: matched by the same step on the other. -/
theorem AllBulk13.other (hP : P.Ok) (hout : P.OutcomesTyped) (hG : Good13 P S)
    (hi : S.T i = some ⟨⟪.dfs⟫, st⟩) (hst : DesSt P d t q ū Q st) {ℓ : Label13} {a : Ident}
    (ha : a ≠ i) {S₁ : State13} (h : TStep13 P S ℓ a S₁) :
    TStep13 P (S.put i ⟨⟪k⟫, .run⟩) ℓ a (S₁.put i ⟨⟪k⟫, .run⟩) ∧
      AllBulk13 P d t q ū Q i k (some S₁) (some (S₁.put i ⟨⟪k⟫, .run⟩)) := by
  obtain ⟨hs, hT, _⟩ := h.transport (t := ⟨⟪k⟫, .run⟩) ha hi rfl rfl
  exact ⟨hs, .des (hG.step hP hout h) hT hst⟩

/-- A step of another task, on the side of the bulk form. -/
theorem AllBulk13.other_back (hP : P.Ok) (hout : P.OutcomesTyped) (hG : Good13 P S)
    (hi : S.T i = some ⟨⟪.dfs⟫, st⟩) {ℓ : Label13} {a : Ident}
    (ha : a ≠ i) {S₁ : State13} (h : TStep13 P (S.put i ⟨⟪k⟫, .run⟩) ℓ a S₁) :
    ∃ S₂, TStep13 P S ℓ a S₂ ∧ S₁ = S₂.put i ⟨⟪k⟫, .run⟩ ∧ Good13 P S₂ ∧
      S₂.T i = some ⟨⟪.dfs⟫, st⟩ := by
  obtain ⟨hs, hT, _⟩ := h.transport (t := ⟨⟪.dfs⟫, st⟩) ha put_T_same rfl rfl
  rw [put_back hi] at hs
  exact ⟨_, hs, (put_back hT).symm, hG.step hP hout hs, put_T_same⟩

/-- **Theorem 4(b), forth.** A step of the `all` side is a step of its search, after which
the pair is still in `𝓡`, or it is matched by the same step of the bulk side. -/
theorem theorem4_b_13_forth (hP : P.Ok) (hout : P.OutcomesTyped) (hk : k ≠ .dfs)
    (hcol : CollectsBulk P d t q ū Q) (hG : Good13 P S) (hi : S.T i = some ⟨⟪.dfs⟫, st⟩)
    (hst : DesSt P d t q ū Q st) {ℓ : Label13} {a : Ident} {S₁ : State13}
    (h : TStep13 P S ℓ a S₁) :
    (ℓ = .tau ∧ ∃ st', SearchMove P d t q ū Q st st' ∧ S₁ = S.put i ⟨⟪.dfs⟫, st'⟩) ∨
      ∃ S₂, TStep13 P (S.put i ⟨⟪k⟫, .run⟩) ℓ a S₂ ∧
        AllBulk13 P d t q ū Q i k (some S₁) (some S₂) := by
  by_cases ha : a = i
  · subst ha
    have hi' : (S.put a ⟨⟪k⟫, .run⟩).T a = some ⟨⟪k⟫, .run⟩ := put_T_same
    obtain ⟨S'', hr, rfl⟩ := h
    rcases hr.all_inv hi hst with ⟨hd, st', hm, rfl, rfl⟩ |
      ⟨hd, A, s, θ, hp, hs, hθ, rfl, rfl⟩ | ⟨hd, A, s, hp, hs, hu, rfl, rfl⟩ | ⟨hd, rfl, rfl⟩
    · exact Or.inl ⟨rfl, st', hm, by rw [settle_status hi, hG.settle_eq]⟩
    · have hr' := Rule13.here (P := P) hi' hd (.bulkAll hk (SetOf.congr (hcol hp) hs) hθ)
      rw [put_put] at hr'
      exact Or.inr ⟨_, ⟨_, hr', rfl⟩, .same _⟩
    · have hr' := Rule13.fail (P := P) hi' hd (.bulkFail hk (SetOf.congr (hcol hp) hs) hu)
      rw [failed_put] at hr'
      exact Or.inr ⟨_, ⟨_, hr', rfl⟩, .same _⟩
    · have hr' : Rule13 P _ .tau a ((S.put a ⟨⟪k⟫, .run⟩).killed a ⟪k⟫) :=
        .kill hi' (Or.inl rfl) hd
      rw [killed_put] at hr'
      exact Or.inr ⟨_, ⟨_, hr', rfl⟩, .same _⟩
  · obtain ⟨hs, hR⟩ := AllBulk13.other (k := k) hP hout hG hi hst ha h
    exact Or.inr ⟨_, hs, hR⟩

/-- From a state of the relation whose designated task is not doomed, a finite search runs to
its end by `τ` steps of the task. -/
theorem reach_exhausted13 {cls : Sym → List (List Var × Goal)} {Δ : NCtx} {τs : List Ty}
    (hP : P.Ok) (hout : P.OutcomesTyped) (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū))
    (hfin : FiniteAt P (rootBranch (.user q) ū) []) (hG : Good13 P S)
    (hi : S.T i = some ⟨⟪.dfs⟫, st⟩) (hst : DesSt P d t q ū Q st) (hd : ¬ Doomed S i) :
    ∃ A, Star (SearchStep P ⟪.dfs⟫) root ([], A) ∧
      Star (fun X Y => TStep13 P X .tau i Y) S (S.put i ⟨⟪.dfs⟫, .srch [] A⟩) ∧
      Good13 P (S.put i ⟨⟪.dfs⟫, .srch [] A⟩) := by
  rcases hst with rfl | ⟨Ξ, A, rfl, hp⟩
  · obtain ⟨A', ht, _⟩ := lemma8_finite_root h hfin
    have hpath := (theorem5_d_all (d := d) (t := t) (Q := Q)).2 ⟨_, ht, rfl⟩
    have hq := SearchMove.tstep (P := P) hG (Or.inl ⟨rfl, rfl⟩) hi hd
    obtain ⟨h₁, h₂⟩ := search_taus hP hout (hG.step hP hout hq) hd hpath put_T_same
    rw [put_put] at h₁ h₂
    exact ⟨_, hpath, (Star.single hq).trans h₁, h₂⟩
  · obtain ⟨Y, hY, rfl⟩ := theorem5_d_all.1 hp
    obtain ⟨Y', hY'⟩ := trav_finish h hfin hY
    have hcont := dstar_search (d := d) (t := t) (p := .user q) (Q := Q) hY'
    obtain ⟨h₁, h₂⟩ := search_taus hP hout hG hd hcont hi
    exact ⟨_, hp.trans hcont, h₁, h₂⟩

/-- **Theorem 4(b), back.** A step of the bulk side is matched by finitely many `τ` steps of
the search and the same step. -/
theorem theorem4_b_13_back {cls : Sym → List (List Var × Goal)} {Δ : NCtx} {τs : List Ty}
    (hP : P.Ok) (hout : P.OutcomesTyped) (hk : k ≠ .dfs)
    (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū)) (hcol : CollectsBulk P d t q ū Q)
    (hfin : FiniteAt P (rootBranch (.user q) ū) []) (hG : Good13 P S)
    (hi : S.T i = some ⟨⟪.dfs⟫, st⟩) (hst : DesSt P d t q ū Q st) {ℓ : Label13} {a : Ident}
    {S₂ : State13} (hs : TStep13 P (S.put i ⟨⟪k⟫, .run⟩) ℓ a S₂) :
    ∃ S' S₁, Star (fun X Y => TStep13 P X .tau i Y) S S' ∧ TStep13 P S' ℓ a S₁ ∧
      AllBulk13 P d t q ū Q i k (some S₁) (some S₂) := by
  by_cases ha : a = i
  · subst ha
    have hi' : (S.put a ⟨⟪k⟫, .run⟩).T a = some ⟨⟪k⟫, .run⟩ := put_T_same
    obtain ⟨S'', hr, rfl⟩ := hs
    by_cases hd : Doomed S a
    · rcases hr.bulk_inv hk hi' with ⟨hd', _⟩ | ⟨hd', _⟩ | ⟨_, rfl, rfl⟩
      · exact absurd hd hd'
      · exact absurd hd hd'
      · rw [killed_put]
        exact ⟨S, _, .refl, ⟨_, hst.kill hi hd, rfl⟩, .same _⟩
    · obtain ⟨A, hp, hτ, _⟩ := reach_exhausted13 hP hout h hfin hG hi hst hd
      have hi₂ : (S.put a ⟨⟪.dfs⟫, .srch [] A⟩).T a = some ⟨⟪.dfs⟫, .srch [] A⟩ := put_T_same
      rcases hr.bulk_inv hk hi' with ⟨_, s, θ, hs, hθ, rfl, rfl⟩ | ⟨_, s, hs, hu, rfl, rfl⟩ |
        ⟨hd', _⟩
      · have hr' := Rule13.here (P := P) hi₂ hd
          (.allDone (SetOf.congr (fun v => (hcol hp v).symm) hs) hθ)
        rw [put_put] at hr'
        rw [put_put]
        exact ⟨_, _, hτ, ⟨_, hr', rfl⟩, .same _⟩
      · have hr' := Rule13.fail (P := P) hi₂ hd
          (.allFail (SetOf.congr (fun v => (hcol hp v).symm) hs) hu)
        rw [failed_put] at hr'
        rw [failed_put]
        exact ⟨_, _, hτ, ⟨_, hr', rfl⟩, .same _⟩
      · exact absurd hd' hd
  · obtain ⟨S₁, hs', rfl, hG', hT⟩ := AllBulk13.other_back hP hout hG hi ha hs
    exact ⟨S, S₁, .refl, hs', .des hG' hT hst⟩

theorem taus_cstep {S S' : State13} (h : Star (fun X Y => TStep13 P X .tau i Y) S S') :
    Taus (CStep P) (some S) (some S') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (.mk (.task hs))

/-- On the empty stack the search has no step. -/
theorem SearchMove.not_nil {A : List Term} {st' : Status} :
    ¬ SearchMove P d t q ū Q (.srch [] A) st' := by
  rintro (⟨e, _⟩ | ⟨⟨Ξ, A'⟩, c', e, _, hs⟩)
  · cases e
  · cases e
    rcases hs.all_inv with ⟨hs, _⟩ | ⟨_, _, _, h, _⟩
    · cases hs
    · cases h

/-- **Theorem 4(b) (agreement with depth-first search), v0.13.** If the depth-first search
terminates (the search tree of `q(ū)` is finite), then `S_all ≈ S_tab` and `S_all ≈ S_gpu`. -/
theorem theorem4_b_13_core {cls : Sym → List (List Var × Goal)} {Δ : NCtx} {τs : List Ty}
    (hP : P.Ok) (hout : P.OutcomesTyped) (hk : k ≠ .dfs)
    (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū)) (hcol : CollectsBulk P d t q ū Q)
    (hfin : FiniteAt P (rootBranch (.user q) ū) []) (S : State13) (i : Ident)
    (hG : Good13 P (S.des i .dfs d t q ū Q)) :
    WBisimilar (CStep P) (CStep P) (some (S.des i .dfs d t q ū Q))
      (some (S.des i k d t q ū Q)) := by
  refine ⟨AllBulk13 P d t q ū Q i k, ?_, ?_, ?_⟩
  · intro o o' ℓ o₁ hR hs
    cases hR with
    | same => exact ⟨o₁, .of_step hs, .same _⟩
    | @des S st hG hi hst =>
      cases hs with
      | mk hs =>
        cases hs with
        | task hs =>
          rcases theorem4_b_13_forth hP hout hk hcol hG hi hst hs with
            ⟨rfl, st', hm, rfl⟩ | ⟨S₂, hs', hR⟩
          · refine ⟨_, .none, ?_⟩
            have hR := AllBulk13.des (k := k) (hG.step hP hout hs)
              (put_T_same (S := S)) (hst.move hm)
            rw [put_put] at hR
            exact hR
          · exact ⟨_, .of_step (.mk (.task hs')), hR⟩
        | haltOk hall => rw [hall i] at hi; cases hi
        | haltDead _ hno =>
          refine ⟨none, .of_step (.mk (.haltDead ⟨i, ?_⟩ ?_)), .same _⟩
          · rw [put_T_same]; exact Option.some_ne_none _
          · rintro ⟨ℓ', a, S₂, hs⟩
            obtain ⟨S', S₁, hτ, hs', _⟩ := theorem4_b_13_back hP hout hk h hcol hfin hG hi hst hs
            rcases hτ.first with rfl | ⟨S'', hs''⟩
            · exact hno ⟨_, _, _, hs'⟩
            · exact hno ⟨_, _, _, hs''⟩
  · intro o' o ℓ o₁ hR hs
    generalize ho : o' = o₂ at hR
    cases hR with
    | same => subst ho; exact ⟨o₁, .of_step hs, .same _⟩
    | @des S st hG hi hst =>
      subst ho
      cases hs with
      | mk hs =>
        cases hs with
        | task hs =>
          obtain ⟨S', S₁, hτ, hs', hR⟩ := theorem4_b_13_back hP hout hk h hcol hfin hG hi hst hs
          exact ⟨_, .of_taus_step (taus_cstep hτ) (.mk (.task hs')), hR⟩
        | haltOk hall => exact absurd ((put_T_same (S := S)).symm.trans (hall i)) (by simp)
        | haltDead _ hno =>
          have hd : ¬ Doomed S i := fun hd =>
            hno ⟨_, i, _, _, .kill (put_T_same (S := S)) (Or.inl rfl) hd, rfl⟩
          obtain ⟨A, hp, hτ, hG'⟩ := reach_exhausted13 hP hout h hfin hG hi hst hd
          refine ⟨none, .of_taus_step (taus_cstep hτ) (.mk (.haltDead ⟨i, ?_⟩ ?_)), .same _⟩
          · rw [put_T_same]; exact Option.some_ne_none _
          · rintro ⟨ℓ', a, S₂, hs⟩
            rcases theorem4_b_13_forth (k := k) hP hout hk hcol hG' put_T_same
              (Or.inr ⟨_, _, rfl, hp⟩) hs with ⟨_, _, hm, _⟩ | ⟨S₃, hs', _⟩
            · exact hm.not_nil
            · rw [put_put] at hs'
              exact hno ⟨_, _, _, hs'⟩
  · have hR := AllBulk13.des (k := k) hG put_T_same (Or.inl rfl)
    simpa only [State13.des, put_put] using hR

/-! ### Theorem 4(c) -/

/-- If the search diverges it never reaches the empty stack. -/
theorem not_exhausted {cls : Sym → List (List Var × Goal)} {Δ : NCtx} {τs : List Ty}
    (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū))
    (hinf : ¬ FiniteAt P (rootBranch (.user q) ū) []) {A : List Term} :
    ¬ Star (SearchStep P ⟪.dfs⟫) root ([], A) := fun hp =>
  hinf ((theorem5_d_all_exhausted h).1 ⟨A, hp⟩)

/-- **Theorem 4(c), a step of `S_all`.** If the search diverges, a step of the designated task
is a step of its search, or R-KILL if its group has a mark: it never reaches its
continuation and raises nothing. -/
theorem theorem4_c_13_des {cls : Sym → List (List Var × Goal)} {Δ : NCtx} {τs : List Ty}
    (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū))
    (hinf : ¬ FiniteAt P (rootBranch (.user q) ū) []) (hG : Good13 P S)
    (hi : S.T i = some ⟨⟪.dfs⟫, st⟩) (hst : DesSt P d t q ū Q st) {ℓ : Label13} {S₁ : State13}
    (hs : TStep13 P S ℓ i S₁) : ℓ = .tau ∧
    ((¬ Doomed S i ∧ ∃ st', SearchMove P d t q ū Q st st' ∧ S₁ = S.put i ⟨⟪.dfs⟫, st'⟩) ∨
      (Doomed S i ∧ S₁ = settle (S.killed i ⟪.dfs⟫))) := by
  obtain ⟨S'', hr, rfl⟩ := hs
  rcases hr.all_inv hi hst with ⟨hd, st', hm, rfl, rfl⟩ | ⟨_, _, _, _, hp, _⟩ |
    ⟨_, _, _, hp, _⟩ | ⟨hd, rfl, rfl⟩
  · exact ⟨rfl, Or.inl ⟨hd, st', hm, by rw [settle_status hi, hG.settle_eq]⟩⟩
  · exact absurd hp (not_exhausted h hinf)
  · exact absurd hp (not_exhausted h hinf)
  · exact ⟨rfl, Or.inr ⟨hd, rfl⟩⟩

/-- If the search diverges, the designated task always has a step. -/
theorem theorem4_c_13_live {cls : Sym → List (List Var × Goal)} {Δ : NCtx} {τs : List Ty}
    (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū))
    (hinf : ¬ FiniteAt P (rootBranch (.user q) ū) [])
    (hi : S.T i = some ⟨⟪.dfs⟫, st⟩) (hst : DesSt P d t q ū Q st) :
    ∃ S₁, TStep13 P S .tau i S₁ := by
  by_cases hd : Doomed S i
  · exact ⟨_, _, hst.kill hi hd, rfl⟩
  · suffices ∃ st', SearchMove P d t q ū Q st st' from
      let ⟨_, hm⟩ := this
      ⟨_, _, hm.rule hi hd, rfl⟩
    rcases hst with rfl | ⟨Ξ, A, rfl, hp⟩
    · exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨Y, hY, rfl⟩ := theorem5_d_all.1 hp
      obtain ⟨_, _, hnext, _, _⟩ := theorem5_c_infinite h hinf
      obtain ⟨_, c', hd'⟩ := hnext _ hY
      cases hd' with
      | @step _ Ξ' _ hs =>
        exact ⟨.srch Ξ' _, Or.inr ⟨(Ξ, _), (Ξ', _), rfl, rfl, fun _ => False, fun _ => none,
          fun _ => none, .search .all hs⟩⟩
      | @yield r Ξ' _ η hη =>
        exact ⟨.srch Ξ' _, Or.inr ⟨((r, .nil) :: Ξ', _), (Ξ', _), rfl, rfl, fun _ => False,
          fun _ => none, fun _ => none, .allAns hη⟩⟩

variable (P d t q ū Q) in
/-- The relation of Theorem 4(c): the designated task searches on the left and is `Ω` on the
right, or it was killed and the two sides are the same state. -/
inductive AllOmega (i : Ident) : Option State13 → OCfg → Prop where
  | des {S : State13} {st : Status} : Good13 P S → S.T i = some ⟨⟪.dfs⟫, st⟩ →
      DesSt P d t q ū Q st → AllOmega i (some S) (.omega (S.put i ⟨⟪.dfs⟫, .run⟩))
  | plain (S : State13) : AllOmega i (some S) (.plain S)
  | halted : AllOmega i none .halted

/-- **Theorem 4(c) (non-agreement), v0.13.** If the depth-first search diverges (the search
tree of `q(ū)` is infinite), then `S_all ≈ S_Ω`. -/
theorem theorem4_c_13_core {cls : Sym → List (List Var × Goal)} {Δ : NCtx} {τs : List Ty}
    (hP : P.Ok) (hout : P.OutcomesTyped) (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū))
    (hinf : ¬ FiniteAt P (rootBranch (.user q) ū) []) (S : State13) (i : Ident)
    (hG : Good13 P (S.des i .dfs d t q ū Q)) :
    WBisimilar (CStep P) (OStep P i) (some (S.des i .dfs d t q ū Q))
      (.omega (S.des i .dfs d t q ū Q)) := by
  refine ⟨AllOmega P d t q ū Q i, ?_, ?_, ?_⟩
  · intro o c ℓ o₁ hR hs
    cases hR with
    | halted => cases hs
    | plain S =>
      cases hs with
      | mk hs =>
        cases o₁ with
        | none => exact ⟨.halted, .of_step (.halt hs), .halted⟩
        | some S₁ => exact ⟨.plain S₁, .of_step (.plain hs), .plain S₁⟩
    | @des S st hGS hi hst =>
      cases hs with
      | mk hs =>
        cases hs with
        | @task _ a S₁ hs =>
          by_cases ha : a = i
          · subst ha
            obtain ⟨rfl, ⟨hd, st', hm, rfl⟩ | ⟨hd, rfl⟩⟩ := theorem4_c_13_des h hinf hGS hi hst hs
            · refine ⟨_, .none, ?_⟩
              have hR := AllOmega.des (hGS.step hP hout hs) (put_T_same (S := S)) (hst.move hm)
              rw [put_put] at hR
              exact hR
            · have hk := OStep.kill (P := P) (put_T_same (S := S) (i := a)
                (t := ⟨⟪.dfs⟫, .run⟩)) hd
              rw [killed_put] at hk
              exact ⟨_, .of_step hk, .plain _⟩
          · obtain ⟨hs', hT, _⟩ := hs.transport (t := ⟨⟪.dfs⟫, .run⟩) ha hi rfl rfl
            exact ⟨_, .of_step (.other ha hs'), .des (hGS.step hP hout hs) hT hst⟩
        | haltOk hall => rw [hall i] at hi; cases hi
        | haltDead _ hno =>
          obtain ⟨S₁, hs⟩ := theorem4_c_13_live h hinf hi hst
          exact absurd ⟨_, _, _, hs⟩ hno
  · intro c o ℓ c₁ hR hs
    cases hR with
    | halted => cases hs
    | plain S =>
      cases hs with
      | plain hs => exact ⟨_, .of_step (.mk hs), .plain _⟩
      | halt hs => exact ⟨_, .of_step (.mk hs), .halted⟩
    | @des S st hGS hi hst =>
      generalize hX : S.put i ⟨⟪.dfs⟫, .run⟩ = X at hs
      cases hs with
      | other ha hs =>
        subst hX
        obtain ⟨S₂, hs', rfl, hG', hT⟩ := AllBulk13.other_back hP hout hGS hi ha hs
        exact ⟨_, .of_step (.mk (.task hs')), .des hG' hT hst⟩
      | loop _ => subst hX; exact ⟨_, .none, .des hGS hi hst⟩
      | kill hT hd =>
        subst hX
        rw [put_T_same] at hT
        cases hT
        rw [killed_put]
        exact ⟨_, .of_step (.mk (.task ⟨_, hst.kill hi hd, rfl⟩)), .plain _⟩
  · have hR := AllOmega.des (P := P) hG put_T_same (Or.inl rfl)
    simpa only [State13.des, put_put] using hR

/-- **Theorem 4(c), the inclusion of traces.** If the search diverges, `Tr(S_all) ⊆ Tr(S_tab)`
and `Tr(S_all) ⊆ Tr(S_gpu)`: the bulk side delays its designated task and lets the other tasks
take the same steps. -/
theorem theorem4_c_13_traces_core {cls : Sym → List (List Var × Goal)} {Δ : NCtx}
    {τs : List Ty} (hP : P.Ok) (hout : P.OutcomesTyped)
    (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū))
    (hinf : ¬ FiniteAt P (rootBranch (.user q) ū) []) (k : AllKind) (S : State13) (i : Ident)
    (hG : Good13 P (S.des i .dfs d t q ū Q)) {w : List Label13}
    (hw : Tr (CStep P) (some (S.des i .dfs d t q ū Q)) w) :
    Tr (CStep P) (some (S.des i k d t q ū Q)) w := by
  have hsim : WeakSim (CStep P) (CStep P) (AllBulk13 P d t q ū Q i k) := by
    intro o o' ℓ o₁ hR hs
    cases hR with
    | same => exact ⟨o₁, .of_step hs, .same _⟩
    | @des S st hGS hi hst =>
      cases hs with
      | mk hs =>
        cases hs with
        | @task _ a S₁ hs =>
          by_cases ha : a = i
          · subst ha
            obtain ⟨rfl, ⟨hd, st', hm, rfl⟩ | ⟨hd, rfl⟩⟩ := theorem4_c_13_des h hinf hGS hi hst hs
            · refine ⟨_, .none, ?_⟩
              have hR := AllBulk13.des (k := k) (hGS.step hP hout hs) (put_T_same (S := S))
                (hst.move hm)
              rw [put_put] at hR
              exact hR
            · have hr' : Rule13 P _ .tau a ((S.put a ⟨⟪k⟫, .run⟩).killed a ⟪k⟫) :=
                .kill put_T_same (Or.inl rfl) hd
              rw [killed_put] at hr'
              exact ⟨_, .of_step (.mk (.task ⟨_, hr', rfl⟩)), .same _⟩
          · obtain ⟨hs', hR⟩ := AllBulk13.other (k := k) hP hout hGS hi hst ha hs
            exact ⟨_, .of_step (.mk (.task hs')), hR⟩
        | haltOk hall => rw [hall i] at hi; cases hi
        | haltDead _ hno =>
          obtain ⟨S₁, hs⟩ := theorem4_c_13_live h hinf hi hst
          exact absurd ⟨_, _, _, hs⟩ hno
  have hR := AllBulk13.des (P := P) (k := k) hG put_T_same (Or.inl rfl)
  simp only [State13.des, put_put] at hR
  exact hsim.tr hR hw

/-- **Theorem 4(c), the designated task never reaches its continuation.** If the search
diverges, every execution from `S_all` leads to a state where the designated task is still at
its query, searching or before the search, or it has passed the R-KILL step of that task, in a
state where its group has a mark. -/
theorem theorem4_c_13_no_continuation {cls : Sym → List (List Var × Goal)} {Δ : NCtx}
    {τs : List Ty} (hP : P.Ok) (hout : P.OutcomesTyped)
    (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū))
    (hinf : ¬ FiniteAt P (rootBranch (.user q) ū) []) (S : State13) (i : Ident)
    (hG : Good13 P (S.des i .dfs d t q ū Q)) {w : List Label13} {o : Option State13}
    (hx : Run (CStep P) (some (S.des i .dfs d t q ū Q)) w o) :
    (∃ S₁ st, o = some S₁ ∧ S₁.T i = some ⟨⟪.dfs⟫, st⟩ ∧ DesSt P d t q ū Q st) ∨
      ∃ S₁ w₁ w₂, Run (CStep P) (some (S.des i .dfs d t q ū Q)) w₁ (some S₁) ∧
        (∃ st, S₁.T i = some ⟨⟪.dfs⟫, st⟩ ∧ DesSt P d t q ū Q st) ∧ Doomed S₁ i ∧
        Run (CStep P) (some (settle (S₁.killed i ⟪.dfs⟫))) w₂ o ∧ w = w₁ ++ w₂ := by
  -- the statement for every state of the relation, by induction on the execution
  suffices H : ∀ {X : Option State13} {w : List Label13} {o : Option State13},
      Run (CStep P) X w o → ∀ {S₀ : State13} {st : Status}, X = some S₀ → Good13 P S₀ →
      S₀.T i = some ⟨⟪.dfs⟫, st⟩ → DesSt P d t q ū Q st →
      (∃ S₁ st, o = some S₁ ∧ S₁.T i = some ⟨⟪.dfs⟫, st⟩ ∧ DesSt P d t q ū Q st) ∨
        ∃ S₁ w₁ w₂, Run (CStep P) X w₁ (some S₁) ∧
          (∃ st, S₁.T i = some ⟨⟪.dfs⟫, st⟩ ∧ DesSt P d t q ū Q st) ∧ Doomed S₁ i ∧
          Run (CStep P) (some (settle (S₁.killed i ⟪.dfs⟫))) w₂ o ∧ w = w₁ ++ w₂ from
    H hx rfl hG put_T_same (Or.inl rfl)
  -- one step: the task is still there, or this was the R-KILL step
  have one : ∀ {S₀ : State13} {st : Status} {ℓ : Label13} {o : Option State13},
      Good13 P S₀ → S₀.T i = some ⟨⟪.dfs⟫, st⟩ → DesSt P d t q ū Q st → CStep P (some S₀) ℓ o →
      (∃ S₁ st', o = some S₁ ∧ Good13 P S₁ ∧ S₁.T i = some ⟨⟪.dfs⟫, st'⟩ ∧
        DesSt P d t q ū Q st') ∨
      (ℓ = .tau ∧ Doomed S₀ i ∧ o = some (settle (S₀.killed i ⟪.dfs⟫))) := by
    intro S₀ st ℓ o hG₀ hi hst hs
    cases hs with
    | mk hs =>
      cases hs with
      | @task _ a S₁ hs =>
        by_cases ha : a = i
        · subst ha
          obtain ⟨rfl, ⟨_, st', hm, rfl⟩ | ⟨hd, rfl⟩⟩ := theorem4_c_13_des h hinf hG₀ hi hst hs
          · exact Or.inl ⟨_, st', rfl, hG₀.step hP hout hs, put_T_same, hst.move hm⟩
          · exact Or.inr ⟨rfl, hd, rfl⟩
        · obtain ⟨_, hT, _⟩ := hs.transport (t := ⟨⟪.dfs⟫, .run⟩) ha hi rfl rfl
          exact Or.inl ⟨_, st, rfl, hG₀.step hP hout hs, hT, hst⟩
      | haltOk hall => rw [hall i] at hi; cases hi
      | haltDead _ hno =>
        obtain ⟨S₁, hs⟩ := theorem4_c_13_live h hinf hi hst
        exact absurd ⟨_, _, _, hs⟩ hno
  intro X w o hx
  induction hx with
  | refl => intro S₀ st e _ hi hst; exact Or.inl ⟨S₀, st, e, hi, hst⟩
  | tau hs hrest ih =>
    intro S₀ st e hG₀ hi hst
    subst e
    rcases one hG₀ hi hst hs with ⟨S₁, st', rfl, hG₁, hi₁, hst₁⟩ | ⟨_, hd, rfl⟩
    · rcases ih rfl hG₁ hi₁ hst₁ with h' | ⟨S₂, w₁, w₂, h₁, h₂, h₃, h₄, h₅⟩
      · exact Or.inl h'
      · exact Or.inr ⟨S₂, w₁, w₂, .tau hs h₁, h₂, h₃, h₄, h₅⟩
    · exact Or.inr ⟨S₀, [], _, .refl, ⟨st, hi, hst⟩, hd, hrest, rfl⟩
  | vis hs hne hrest ih =>
    intro S₀ st e hG₀ hi hst
    subst e
    rcases one hG₀ hi hst hs with ⟨S₁, st', rfl, hG₁, hi₁, hst₁⟩ | ⟨hτ, _, _⟩
    · rcases ih rfl hG₁ hi₁ hst₁ with h' | ⟨S₂, w₁, w₂, h₁, h₂, h₃, h₄, h₅⟩
      · exact Or.inl h'
      · exact Or.inr ⟨S₂, _ :: w₁, w₂, .vis hs hne h₁, h₂, h₃, h₄, by rw [h₅]; rfl⟩
    · exact absurd hτ hne

/-- **Theorem 4(c), no outcome label, outside a group.** If the search diverges and the
designated task is in no group (`grp i = ⊤`), no execution from `S_all` halts and no trace of
`S_all` has an outcome label. In a group this is false (T4-2). -/
theorem theorem4_c_13_no_outcome {cls : Sym → List (List Var × Goal)} {Δ : NCtx}
    {τs : List Ty} (hP : P.Ok) (hout : P.OutcomesTyped)
    (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū))
    (hinf : ¬ FiniteAt P (rootBranch (.user q) ū) []) (S : State13) (i : Ident)
    (hG : Good13 P (S.des i .dfs d t q ū Q)) (hg : S.grp i = none) {w : List Label13}
    {o : Option State13} (hx : Run (CStep P) (some (S.des i .dfs d t q ū Q)) w o) :
    (∃ S₁, o = some S₁ ∧ ∀ ℓ, ¬ Step13 P S₁ ℓ none) ∧ .ok ∉ w ∧ .dead ∉ w := by
  suffices H : ∀ {X : Option State13} {w : List Label13} {o : Option State13},
      Run (CStep P) X w o → ∀ {S₀ : State13} {st : Status}, X = some S₀ → Good13 P S₀ →
      S₀.T i = some ⟨⟪.dfs⟫, st⟩ → DesSt P d t q ū Q st → S₀.grp i = none →
      (∃ S₁, o = some S₁ ∧ ∀ ℓ, ¬ Step13 P S₁ ℓ none) ∧ .ok ∉ w ∧ .dead ∉ w from
    H hx rfl hG put_T_same (Or.inl rfl) hg
  have halt : ∀ {S₀ : State13} {st : Status}, S₀.T i = some ⟨⟪.dfs⟫, st⟩ →
      DesSt P d t q ū Q st → ∀ ℓ, ¬ Step13 P S₀ ℓ none := by
    intro S₀ st hi hst ℓ hs
    cases hs with
    | haltOk hall => rw [hall i] at hi; cases hi
    | haltDead _ hno =>
      obtain ⟨S₁, hs⟩ := theorem4_c_13_live h hinf hi hst
      exact hno ⟨_, _, _, hs⟩
  have one : ∀ {S₀ : State13} {st : Status} {ℓ : Label13} {o : Option State13},
      Good13 P S₀ → S₀.T i = some ⟨⟪.dfs⟫, st⟩ → DesSt P d t q ū Q st → S₀.grp i = none →
      CStep P (some S₀) ℓ o →
      (∃ S₁ st', o = some S₁ ∧ Good13 P S₁ ∧ S₁.T i = some ⟨⟪.dfs⟫, st'⟩ ∧
        DesSt P d t q ū Q st' ∧ S₁.grp i = none) ∧ ℓ ≠ .ok ∧ ℓ ≠ .dead := by
    intro S₀ st ℓ o hG₀ hi hst hg₀ hs
    cases hs with
    | mk hs =>
      cases o with
      | none => exact absurd hs (halt hi hst ℓ)
      | some S₁ =>
        cases hs with
        | @task _ a _ hs =>
          have hlab : ℓ ≠ .ok ∧ ℓ ≠ .dead := let ⟨_, hr, _⟩ := hs; hr.prog_label
          refine ⟨?_, hlab⟩
          by_cases ha : a = i
          · subst ha
            obtain ⟨_, ⟨_, st', hm, rfl⟩ | ⟨⟨_, _, _, hd, _⟩, _⟩⟩ :=
              theorem4_c_13_des h hinf hG₀ hi hst hs
            · exact ⟨_, st', rfl, hG₀.step hP hout hs, put_T_same, hst.move hm, hg₀⟩
            · rw [hg₀] at hd; cases hd
          · obtain ⟨_, hT, hg₁⟩ := hs.transport (t := ⟨⟪.dfs⟫, .run⟩) ha hi rfl rfl
            exact ⟨_, st, rfl, hG₀.step hP hout hs, hT, hst, hg₁.trans hg₀⟩
  intro X w o hx
  induction hx with
  | refl =>
    intro S₀ st e _ hi hst _
    exact ⟨⟨S₀, e, halt hi hst⟩, List.not_mem_nil, List.not_mem_nil⟩
  | tau hs _ ih =>
    intro S₀ st e hG₀ hi hst hg₀
    subst e
    obtain ⟨⟨S₁, st', rfl, hG₁, hi₁, hst₁, hg₁⟩, _⟩ := one hG₀ hi hst hg₀ hs
    exact ih rfl hG₁ hi₁ hst₁ hg₁
  | vis hs _ _ ih =>
    intro S₀ st e hG₀ hi hst hg₀
    subst e
    obtain ⟨⟨S₁, st', rfl, hG₁, hi₁, hst₁, hg₁⟩, hok, hdead⟩ := one hG₀ hi hst hg₀ hs
    obtain ⟨h₁, h₂, h₃⟩ := ih rfl hG₁ hi₁ hst₁ hg₁
    exact ⟨h₁, fun hm => (List.mem_cons.mp hm).elim (fun e => hok e.symm) h₂,
      fun hm => (List.mem_cons.mp hm).elim (fun e => hdead e.symm) h₃⟩

/-- **Theorem 4(c), strictness, outside a group.** If the search diverges, the designated task
is in no group and `S_tab` can halt, then `S_all ≉ₜᵣ S_tab`: a completed trace of `S_tab` is
none of `S_all`. The same for `S_gpu`. -/
theorem theorem4_c_13_strict {cls : Sym → List (List Var × Goal)} {Δ : NCtx}
    {τs : List Ty} (hP : P.Ok) (hout : P.OutcomesTyped)
    (h : TreeOk P cls Δ ū τs (rootBranch (.user q) ū))
    (hinf : ¬ FiniteAt P (rootBranch (.user q) ū) []) (k : AllKind) (S : State13) (i : Ident)
    (hG : Good13 P (S.des i .dfs d t q ū Q)) (hg : S.grp i = none) {w : List Label13}
    (hw : Tr (CStep P) (some (S.des i k d t q ū Q)) w) (hh : .ok ∈ w ∨ .dead ∈ w) :
    ¬ TraceEq (CStep P) (CStep P) (some (S.des i .dfs d t q ū Q)) (some (S.des i k d t q ū Q)) := by
  intro he
  obtain ⟨o, hx⟩ := (he w).2 hw
  obtain ⟨_, h₁, h₂⟩ := theorem4_c_13_no_outcome hP hout h hinf S i hG hg hx
  exact hh.elim h₁ h₂

/-! ### The typing of the three states -/

/-- "Assume one of them is well-typed; then all three are, under the same `Δ`": (all) and
(gpu) have the same premises for a GPU-eligible predicate. -/
theorem wt_des_iff {Δ : NCtx} (hq : GpuEligible P.D (.user q)) (S : State13) (i : Ident)
    (k₁ k₂ : AllKind) (h : WT13 P Δ (S.des i k₁ d t q ū Q)) : WT13 P Δ (S.des i k₂ d t q ū Q) := by
  obtain ⟨Pis, hw⟩ := h
  have hi : (S.des i k₁ d t q ū Q).T i = some ⟨⟪k₁⟫, .run⟩ := put_T_same
  have htt := hw.tasks i _ hi
  obtain ⟨Γ, hU, hty⟩ := htt.proc
  have hty' : Typed P.D VSet.empty Γ Δ (Pis i) ⟪k₂⟫ := by
    cases hty with
    | all h₁ h₂ h₃ h₄ h₅ _ h₇ => exact .all h₁ h₂ h₃ h₄ h₅ (fun _ => hq) h₇
  have hU' := hw.toWTW13U.upd_task hi (some ⟨⟪k₂⟫, .run⟩)
    (fun t' e => by cases e; exact TaskTyped13.run' ⟨Γ, hU, hty'⟩) (fun e => by cases e)
  have hU'' : WTW13U P Δ ((S.des i k₁ d t q ū Q).put i ⟨⟪k₂⟫, .run⟩) Pis := hU'
  have hm : ∀ h' ge, ((S.des i k₁ d t q ū Q).put i ⟨⟪k₂⟫, .run⟩).G h' = some ge →
      HasMember ((S.des i k₁ d t q ū Q).put i ⟨⟪k₂⟫, .run⟩) h' := by
    intro h' ge hg
    rw [hasMember_put hi]
    exact hw.grpMember h' ge hg
  have := WTW13.mk hU'' hm
  simp only [State13.des, put_put] at this
  exact ⟨Pis, this⟩

/-- If one of the three states is settled, all are. -/
theorem settled_des_iff (S : State13) (i : Ident) (k₁ k₂ : AllKind)
    (h : (S.des i k₁ d t q ū Q).Settled) : (S.des i k₂ d t q ū Q).Settled := by
  have hi : (S.des i k₁ d t q ū Q).T i = some ⟨⟪k₁⟫, .run⟩ := put_T_same
  have h' := settled_put (t := ⟨⟪k₂⟫, .run⟩) hi rfl h
  simp only [State13.des, put_put] at h'
  exact h'

end BC

end T4

end StreamLog
