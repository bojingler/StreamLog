/-
StreamLog v0.13.3, §4.2: **Lemma 11 (Reachable names only shrink)**.

If `S —ℓ→ S'` is a step (a rule followed by settling), every name of `reach(S')` is in
`reach(S)`, or was not allocated in `S` (the step allocated it: the `c` of R-NEWC with its
two ends, or the `φ` of R-NEWF), or is a name of `Ext` (`lemma11`). A channel of `Ext` has no
mailbox and is neither closed nor abandoned (`ext_not_closed`). Hence a channel that is
closed in `S` is closed in `S'` (`lemma11_closed`), one that is abandoned stays abandoned
(`lemma11_abandoned`), and a closed channel with an empty queue keeps an empty queue
(`lemma11_closed_empty`).

## Readings and hypotheses

* **`Ext` names.** A procedure body may name a channel of `Ext` that no task held before
  R-PROC (`emit(n) :- out⟨n⟩ . 0`; §4.5, R40). This proof found that the statement of v0.13.2
  forgot them (erratum E7); since v0.13.3 they are its third case, as here.
* **`State13.NamesOk`**, the parts of `Δ ⊢ S` (§4.1) that the proof uses, to be derived from
  the configuration typing of v0.13 (W6 slice 4c): the names of `Ext` are neither futures
  nor channels nor ends (`dom M ∩ Ext = ∅`; `Ext` holds channels), and the names of a
  search status are names of the task's process or of `Ext` (§3.1: they come from the
  arguments of its query; *names come from the inputs*, Theorem 5(f)).
* **`Program.NamesOk`**: a procedure body has no free name but those of `Ext` (§4.2, the
  sketch), and the rows of `ext(p)` none but those of `Ext` (they are tuples of constants,
  `Program.Ok`).
* That an mgu brings no name that its problem lacks is proved (`IsMgu.names`).
-/
import StreamLog.Names13
import StreamLog.Theorem5

namespace StreamLog

/-- The parts of `Δ ⊢ S` that Lemma 11 uses. -/
structure State13.NamesOk (P : Program) (S : State13) : Prop where
  ext : ∀ n, P.D.ext n ≠ none → S.Φ n = none ∧ S.M n = none ∧ ¬ S.IsEnd n
  srch : ∀ i H Ξ A, S.T i = some ⟨H, .srch Ξ A⟩ →
    (∀ b, b ∈ Ξ → ∀ n, n ∈ Term.namesL b.1 → n ∈ H.fn ∨ P.D.ext n ≠ none) ∧
    (∀ a, a ∈ A → ∀ n, n ∈ a.names → n ∈ H.fn ∨ P.D.ext n ≠ none)

/-- Procedure bodies and the rows of `ext(p)` have no names but those of `Ext`. -/
structure Program.NamesOk (P : Program) : Prop where
  proc : ∀ q ys B, P.procVariant q ys B → ∀ n, n ∈ B.fn → P.D.ext n ≠ none
  bulk : ∀ p ā, P.bulkExt p ā → ∀ n, n ∈ Term.namesL ā → P.D.ext n ≠ none

/-- The names that Lemma 11 allows after a step from `S`. -/
def Old (P : Program) (S : State13) (n : Name) : Prop :=
  Reach S n ∨ Unalloc13 P S n ∨ P.D.ext n ≠ none

theorem Term.namesL_single {t : Term} {n : Name} (h : n ∈ Term.namesL [t]) : n ∈ t.names := by
  simpa [Term.namesL] using h

theorem setAt_eq_some {α : Type} {f : Nat → Option α} {n k : Nat} {o : Option α} {v : α}
    (h : setAt f n o k = some v) : (k = n ∧ o = some v) ∨ (k ≠ n ∧ f k = some v) := by
  by_cases hk : k = n
  · subst hk; rw [setAt_same] at h; exact Or.inl ⟨rfl, h⟩
  · rw [setAt_other _ _ hk] at h; exact Or.inr ⟨hk, h⟩

section Frame

variable {P : Program} {S S'' : State13}

/-- **The frame of Lemma 11.** If every task of `S''` is a task of `S` or has old names,
every stored value is an old one or has old names, and every mailbox is an old one with the
same ends, whose messages are old or have old names, or is empty, then every name reachable
in `S''` is old. -/
theorem old_of_frame (hS : S.NamesOk P)
    (hT : ∀ j t', S''.T j = some t' →
      (∃ i t, S.T i = some t ∧ t'.proc = t.proc) ∨ ∀ n, n ∈ t'.proc.fn → Old P S n)
    (hΦ : ∀ φ v, S''.Φ φ = some (.val v) →
      S.Φ φ = some (.val v) ∨ ∀ n, n ∈ v.names → Old P S n)
    (hM : ∀ c mb'', S''.M c = some mb'' →
      (∃ mb, S.M c = some mb ∧ mb''.ends = mb.ends ∧
        ∀ m, m ∈ mb''.q → m ∈ mb.q ∨ ∀ n, n ∈ m.v.names ++ m.caps → Old P S n) ∨
      mb''.q = []) :
    ∀ n, Reach S'' n → Old P S n := by
  intro n h
  induction h with
  | proc hT' hn =>
    rcases hT _ _ hT' with ⟨i, t, hi, e⟩ | h
    · rw [e] at hn
      exact Or.inl (.proc hi hn)
    · exact h _ hn
  | @fut φ v n _ hv hn ih =>
    rcases hΦ φ v hv with h | h
    · rcases ih with ih | ih | ih
      · exact Or.inl (.fut ih h hn)
      · rw [ih.1] at h; cases h
      · rw [(hS.ext φ ih).1] at h; cases h
    · exact h n hn
  | @msgC c mb m n _ hM' hm hn ih =>
    rcases hM c mb hM' with ⟨mb₀, h₀, _, hq⟩ | hq
    · rcases hq m hm with hm | h
      · rcases ih with ih | ih | ih
        · exact Or.inl (.msgC ih h₀ hm hn)
        · rw [ih.2.1] at h₀; cases h₀
        · rw [(hS.ext c ih).2.1] at h₀; cases h₀
      · exact h n hn
    · rw [hq] at hm; exact absurd hm List.not_mem_nil
  | @msgM c cp cm mb m n _ hM' he hm hn ih =>
    rcases hM c mb hM' with ⟨mb₀, h₀, he₀, hq⟩ | hq
    · have he' : mb₀.ends = some (cp, cm) := by rw [← he₀]; exact he
      have hend : S.IsEnd cm := ⟨c, mb₀, h₀, cp, cm, he', Or.inr rfl⟩
      rcases hq m hm with hm | h
      · rcases ih with ih | ih | ih
        · exact Or.inl (.msgM ih h₀ he' hm hn)
        · exact absurd hend ih.2.2.1
        · exact absurd hend (hS.ext cm ih).2.2
      · exact h n hn
    · rw [hq] at hm; exact absurd hm List.not_mem_nil

end Frame

/-! ### Settling adds no name -/

theorem settle_T (S : State13) : (settle S).T = S.T := rfl

open Classical in
theorem settle_M {S : State13} {c : Name} {mb' : MBox} (h : (settle S).M c = some mb') :
    ∃ mb, S.M c = some mb ∧ mb'.ends = mb.ends ∧ (mb'.q = mb.q ∨ mb'.q = []) := by
  have h' : (S.M c).map (fun mb => if Abandoned S c then { mb with q := [] } else mb) =
      some mb' := h
  cases hc : S.M c with
  | none => rw [hc] at h'; cases h'
  | some mb =>
    rw [hc] at h'
    refine ⟨mb, rfl, ?_⟩
    have h'' : (if Abandoned S c then { mb with q := [] } else mb) = mb' := Option.some.inj h'
    split at h''
    · subst h''
      exact ⟨rfl, Or.inr rfl⟩
    · subst h''
      exact ⟨rfl, Or.inl rfl⟩

theorem Err.toTerm_names : ∀ e : Err, e.toTerm.names = []
  | .fail => rfl
  | .poisoned e => by simp [Err.toTerm, Term.names, Term.namesL, Err.toTerm_names e]
  | .closed => rfl
  | .dropped => rfl
  | .aborted => rfl

theorem outcomeOf_names : ∀ o : Option Err, (outcomeOf o).names = []
  | none => rfl
  | some e => by simp [outcomeOf, Term.names, Term.namesL, Err.toTerm_names e]

open Classical in
theorem settle_Φ {S : State13} {φ : Name} {v : Term} (h : (settle S).Φ φ = some (.val v)) :
    S.Φ φ = some (.val v) ∨ v.names = [] := by
  have h' : (if h : ∃ g ge, S.G g = some ge ∧ ge.cap = φ ∧ ¬ HasMember S g then
      some (FutVal.val (outcomeOf (Classical.choose (Classical.choose_spec h)).mark))
    else if ∃ c mb m, S.M c = some mb ∧ Abandoned S c ∧ m ∈ mb.q ∧ φ ∈ m.caps then
      some (FutVal.err .dropped) else S.Φ φ) = some (.val v) := h
  split at h'
  · cases (Option.some.inj h')
    exact Or.inr (outcomeOf_names _)
  · split at h'
    · cases h'
    · exact Or.inl h'

/-- Settling adds no reachable name. -/
theorem reach_of_settle {S : State13} : ∀ {n : Name}, Reach (settle S) n → Reach S n := by
  intro n h
  induction h with
  | proc hT hn => exact .proc hT hn
  | fut _ hv hn ih =>
    rcases settle_Φ hv with h | h
    · exact .fut ih h hn
    · rw [h] at hn; exact absurd hn List.not_mem_nil
  | msgC _ hM hm hn ih =>
    obtain ⟨mb, h₀, _, hq⟩ := settle_M hM
    rcases hq with hq | hq
    · rw [hq] at hm; exact .msgC ih h₀ hm hn
    · rw [hq] at hm; exact absurd hm List.not_mem_nil
  | msgM _ hM he hm hn ih =>
    obtain ⟨mb, h₀, he₀, hq⟩ := settle_M hM
    rw [he₀] at he
    rcases hq with hq | hq
    · rw [hq] at hm; exact .msgM ih h₀ he hm hn
    · rw [hq] at hm; exact absurd hm List.not_mem_nil

/-! ### The rules -/

section Rules

variable {P : Program} {S : State13}

theorem old_of_proc {i : Ident} {t : Task} (hi : S.T i = some t) {n : Name}
    (hn : n ∈ t.proc.fn) : Old P S n := Or.inl (.proc hi hn)

/-- The names of an mgu of two parts of the process are old. -/
theorem old_of_mgu {θ : Subst}
    {ts us : List Term} (hθ : IsMgu θ ts us)
    (hts : ∀ n, n ∈ Term.namesL ts → Old P S n) (hus : ∀ n, n ∈ Term.namesL us → Old P S n)
    {n : Name} (hn : θ.Rng n) : Old P S n :=
  (hθ.rng_names hn).elim (hts n) (hus n)

theorem fn_subst_old {Q : Proc} {θ : Subst} (hQ : ∀ n, n ∈ Q.fn → Old P S n)
    (hθ : ∀ n, θ.Rng n → Old P S n) : ∀ n, n ∈ (Q.subst θ).fn → Old P S n := fun n hn =>
  (Proc.fn_subst Q θ hn).elim (hQ n) (hθ n)

theorem mem_act_fn {a : Action} {Q : Proc} {n : Name} (h : n ∈ a.names ∨ n ∈ Q.fn) :
    n ∈ (Proc.act a Q).fn := List.mem_append.mpr h

/-- The names of the actor's new process after a rule of one task. -/
theorem lstep_fn (hP : P.NamesOk) (hS : S.NamesOk P) {others : Name → Prop} {i : Ident}
    {t : Task} {ℓ : Label13} {Φ' : FStore} {M' : Name → Option MBox} {t' : Task}
    (hi : S.T i = some t) (h : LStep13 P S others t ℓ Φ' M' t') :
    ∀ n, n ∈ t'.proc.fn → Old P S n := by
  have hold : ∀ n, n ∈ t.proc.fn → Old P S n := fun n hn => old_of_proc hi hn
  cases h with
  | @newc c τ κ Q hc _ =>
    intro n hn
    by_cases e : n = c
    · subst e; exact Or.inr (Or.inl hc)
    · exact hold n (mem_filter_ne.mpr ⟨hn, e⟩)
  | @newce c cp cm τ κ Q hc hcp hcm _ _ _ _ _ _ =>
    intro n hn
    by_cases e₁ : n = c
    · subst e₁; exact Or.inr (Or.inl hc)
    by_cases e₂ : n = cp
    · subst e₂; exact Or.inr (Or.inl hcp)
    by_cases e₃ : n = cm
    · subst e₃; exact Or.inr (Or.inl hcm)
    exact hold n (mem_filter_ne3.mpr ⟨hn, e₁, e₂, e₃⟩)
  | @newf φ τ Q hφ _ =>
    intro n hn
    by_cases e : n = φ
    · subst e; exact Or.inr (Or.inl hφ)
    · exact hold n (mem_filter_ne.mpr ⟨hn, e⟩)
  | ex _ _ =>
    refine fn_subst_old (fun n hn => hold n hn) (fun n hn => ?_)
    have := single_rng hn
    simp [Term.names] at this
  | @unify t₁ t₂ Q θ hθ =>
    refine fn_subst_old (fun n hn => hold n (mem_act_fn (Or.inr hn))) (fun n hn => ?_)
    refine old_of_mgu hθ (fun n hn => hold n ?_) (fun n hn => hold n ?_) hn
    · exact mem_act_fn (Or.inl (List.mem_append_left _ (Term.namesL_single hn)))
    · exact mem_act_fn (Or.inl (List.mem_append_right _ (Term.namesL_single hn)))
  | send hv _ _ _ _ _ _ =>
    exact fun n hn => hold n (sendView_fn hv (Or.inr (Or.inr (Or.inr hn))))
  | sendBlk _ _ _ _ _ => exact hold
  | out hv _ _ => exact fun n hn => hold n (sendView_fn hv (Or.inr (Or.inr (Or.inr hn))))
  | @recv Q₀ Q k c x ys mb m q hv hM hpos hq =>
    intro n hn
    rcases fn_recvCont hn with hn | hn
    · exact hold n (recvView_fn hv (Or.inr hn))
    · have hk : Reach S k := .proc hi (recvView_fn hv (Or.inl (by simp [Term.names])))
      have hm : m ∈ mb.q := by rw [hq]; exact List.mem_cons_self
      rcases hpos with e | ⟨cp, e⟩
      · subst e; exact Or.inl (.msgC hk hM hm hn)
      · exact Or.inl (.msgM hk hM e hm hn)
  | recvEmpty _ _ _ _ _ => exact hold
  | @inp Q₀ Q c x v τ hv _ hty =>
    refine fn_subst_old (fun n hn => hold n (recvView_fn hv (Or.inr hn))) (fun n hn => ?_)
    have := single_rng hn
    rw [HasTy.names_nil hty] at this
    exact absurd this List.not_mem_nil
  | @onRecv k c x ys Q₁ Q₂ mb m q hM hpos hq =>
    intro n hn
    rcases fn_recvCont hn with hn | hn
    · exact hold n (List.mem_append_left _ (List.mem_append_right _ hn))
    · have hk : Reach S k :=
        .proc hi (List.mem_append_left _ (List.mem_append_left _ (by simp [Term.names])))
      have hm : m ∈ mb.q := by rw [hq]; exact List.mem_cons_self
      rcases hpos with e | ⟨cp, e⟩
      · subst e; exact Or.inl (.msgC hk hM hm hn)
      · exact Or.inl (.msgM hk hM e hm hn)
  | onEmpty _ _ _ _ => exact hold
  | onEnd _ _ _ _ _ => exact fun n hn => hold n (List.mem_append_right _ hn)
  | @onIn c x Q₁ Q₂ v τ _ hty =>
    refine fn_subst_old (fun n hn => hold n (List.mem_append_left _ (List.mem_append_right _ hn)))
      (fun n hn => ?_)
    have := single_rng hn
    rw [HasTy.names_nil hty] at this
    exact absurd this List.not_mem_nil
  | bind _ _ => exact fun n hn => hold n (mem_act_fn (Or.inr hn))
  | @waitReady φ x Q v hv =>
    refine fn_subst_old (fun n hn => hold n (mem_act_fn (Or.inr hn))) (fun n hn => ?_)
    have hφ : Reach S φ := .proc hi (mem_act_fn (Or.inl (by simp [Action.names, Term.names])))
    exact Or.inl (.fut hφ hv (single_rng hn))
  | waitSusp _ => exact hold
  | wakeF _ _ => exact hold
  | wakeC _ _ => exact hold
  | wakeB _ _ => exact hold
  | @proc q es Q ys B hv _ _ =>
    intro n hn
    rcases fn_expand hn with hn | hn | hn
    · exact Or.inr (Or.inr (hP.proc q ys B hv n hn))
    · exact hold n (mem_act_fn (Or.inr hn))
    · exact hold n (mem_act_fn (Or.inl hn))
  | query _ => exact hold
  | search _ _ => exact hold
  | @onceYes p ū Q r Ξ A θ hθ =>
    have hsr := (hS.srch i _ _ _ hi).1 (r, .nil) List.mem_cons_self
    refine fn_subst_old (fun n hn => hold n (mem_act_fn (Or.inr hn))) (fun n hn => ?_)
    refine old_of_mgu hθ (fun n hn => hold n (mem_act_fn (Or.inl hn))) (fun n hn => ?_) hn
    rcases hsr n hn with h | h
    · exact hold n h
    · exact Or.inr (Or.inr h)
  | @ifYes p ū Q₁ Q₂ r Ξ A θ hθ =>
    have hsr := (hS.srch i _ _ _ hi).1 (r, .nil) List.mem_cons_self
    refine fn_subst_old
      (fun n hn => hold n (List.mem_append_left _ (List.mem_append_right _ hn))) (fun n hn => ?_)
    refine old_of_mgu hθ
      (fun n hn => hold n (List.mem_append_left _ (List.mem_append_left _ hn))) (fun n hn => ?_) hn
    rcases hsr n hn with h | h
    · exact hold n h
    · exact Or.inr (Or.inr h)
  | ifNo => exact fun n hn => hold n (List.mem_append_right _ hn)
  | allAns _ => exact hold
  | @allDone d t p ū Q A s θ hs hθ =>
    have hsr := (hS.srch i _ _ _ hi).2
    refine fn_subst_old (fun n hn => hold n (mem_act_fn (Or.inr hn))) (fun n hn => ?_)
    refine old_of_mgu hθ (fun n hn => hold n ?_) (fun n hn => ?_) hn
    · exact mem_act_fn (Or.inl (List.mem_append_left _
        (List.mem_append_left _ (Term.namesL_single hn))))
    · obtain ⟨ws, rfl, _, hws⟩ := hs
      have hn' : n ∈ Term.namesL ws := by simpa [Term.namesL, Term.names] using hn
      obtain ⟨w, hw, hnw⟩ := Term.mem_namesL.mp hn'
      rcases hsr w ((hws w).mp hw) n hnw with h | h
      · exact hold n h
      · exact Or.inr (Or.inr h)
  | @bulkAll kd d t p ū Q s θ _ hs hθ =>
    refine fn_subst_old (fun n hn => hold n (mem_act_fn (Or.inr hn))) (fun n hn => ?_)
    refine old_of_mgu hθ (fun n hn => hold n ?_) (fun n hn => ?_) hn
    · exact mem_act_fn (Or.inl (List.mem_append_left _
        (List.mem_append_left _ (Term.namesL_single hn))))
    · obtain ⟨ws, rfl, _, hws⟩ := hs
      have hn' : n ∈ Term.namesL ws := by simpa [Term.namesL, Term.names] using hn
      obtain ⟨w, hw, hnw⟩ := Term.mem_namesL.mp hn'
      obtain ⟨ā, η, hā, hη, rfl⟩ := (hws w).mp hw
      rcases Term.names_subst t hnw with h | h
      · exact hold n (mem_act_fn (Or.inl (List.mem_append_left _ (List.mem_append_right _ h))))
      · rcases hη.rng_names h with h | h
        · exact hold n (mem_act_fn (Or.inl (List.mem_append_right _ h)))
        · exact Or.inr (Or.inr (hP.bulk _ ā hā n h))

/-- The stored values after a rule of one task. -/
theorem lstep_Φ {others : Name → Prop} {i : Ident} {t : Task} {ℓ : Label13} {Φ' : FStore}
    {M' : Name → Option MBox} {t' : Task} (hi : S.T i = some t)
    (h : LStep13 P S others t ℓ Φ' M' t') :
    ∀ φ v, Φ' φ = some (.val v) → S.Φ φ = some (.val v) ∨ ∀ n, n ∈ v.names → Old P S n := by
  intro φ v hv
  cases h with
  | newf _ _ =>
    rcases setAt_eq_some hv with ⟨_, h⟩ | ⟨_, h⟩
    · cases h
    · exact Or.inl h
  | @bind φ' t₀ Q _ _ =>
    rcases setAt_eq_some hv with ⟨_, h⟩ | ⟨_, h⟩
    · cases h
      exact Or.inr (fun n hn => old_of_proc hi (mem_act_fn (Or.inl (List.mem_append_right _ hn))))
    · exact Or.inl h
  | _ => exact Or.inl hv

/-- The mailboxes after a rule of one task. -/
theorem lstep_M {others : Name → Prop} {i : Ident} {t : Task} {ℓ : Label13} {Φ' : FStore}
    {M' : Name → Option MBox} {t' : Task} (hi : S.T i = some t)
    (h : LStep13 P S others t ℓ Φ' M' t') :
    ∀ c mb'', M' c = some mb'' →
      (∃ mb, S.M c = some mb ∧ mb''.ends = mb.ends ∧
        ∀ m, m ∈ mb''.q → m ∈ mb.q ∨ ∀ n, n ∈ m.v.names ++ m.caps → Old P S n) ∨
      mb''.q = [] := by
  intro c mb'' hM
  have keep : S.M c = some mb'' →
      (∃ mb, S.M c = some mb ∧ mb''.ends = mb.ends ∧
        ∀ m, m ∈ mb''.q → m ∈ mb.q ∨ ∀ n, n ∈ m.v.names ++ m.caps → Old P S n) ∨
      mb''.q = [] := fun h => Or.inl ⟨mb'', h, rfl, fun m hm => Or.inl hm⟩
  cases h with
  | newc _ _ =>
    rcases setAt_eq_some hM with ⟨_, h⟩ | ⟨_, h⟩
    · cases h; exact Or.inr rfl
    · exact keep h
  | newce _ _ _ _ _ _ _ _ _ =>
    rcases setAt_eq_some hM with ⟨_, h⟩ | ⟨_, h⟩
    · cases h; exact Or.inr rfl
    · exact keep h
  | @send Q₀ Q k c₀ t₀ ws φs mb hv hM₀ _ _ _ _ hws =>
    rcases setAt_eq_some hM with ⟨e, h⟩ | ⟨_, h⟩
    · cases h
      subst e
      refine Or.inl ⟨mb, hM₀, rfl, fun m hm => ?_⟩
      rcases List.mem_append.mp hm with hm | hm
      · exact Or.inl hm
      · rw [List.mem_singleton.mp hm]
        refine Or.inr (fun n hn => old_of_proc hi (sendView_fn hv ?_))
        rcases List.mem_append.mp hn with hn | hn
        · exact Or.inr (Or.inl hn)
        · subst hws; rw [namesL_map_fut]; exact Or.inr (Or.inr (Or.inl hn))
    · exact keep h
  | @recv Q₀ Q k c₀ x ys mb m q _ hM₀ _ hq =>
    rcases setAt_eq_some hM with ⟨e, h⟩ | ⟨_, h⟩
    · cases h
      subst e
      refine Or.inl ⟨mb, hM₀, rfl, fun m' hm' => Or.inl ?_⟩
      rw [hq]; exact List.mem_cons_of_mem _ hm'
    · exact keep h
  | @onRecv k c₀ x ys Q₁ Q₂ mb m q hM₀ _ hq =>
    rcases setAt_eq_some hM with ⟨e, h⟩ | ⟨_, h⟩
    · cases h
      subst e
      refine Or.inl ⟨mb, hM₀, rfl, fun m' hm' => Or.inl ?_⟩
      rw [hq]; exact List.mem_cons_of_mem _ hm'
    · exact keep h
  | _ => exact keep hM

theorem poison_val {Φ : FStore} {Q : Proc} {e : Err} {φ : Name} {v : Term}
    (h : poison Φ Q e φ = some (.val v)) : Φ φ = some (.val v) := by
  unfold poison at h
  split at h
  · cases h
  · exact h

open Classical in
theorem markM_some {M : Name → Option MBox} {Q : Proc} {e : Err} {c : Name} {mb'' : MBox}
    (h : markM M Q e c = some mb'') : ∃ mb, M c = some mb ∧ mb''.ends = mb.ends ∧ mb''.q = mb.q := by
  have h' : (M c).map (fun mb =>
      if mb.mark = none ∧ (c ∈ Q.fn ∨ ∃ cp cm, mb.ends = some (cp, cm) ∧ cp ∈ Q.fn) then
        { mb with mark := some e } else mb) = some mb'' := h
  cases hc : M c with
  | none => rw [hc] at h'; cases h'
  | some mb =>
    rw [hc] at h'
    refine ⟨mb, rfl, ?_⟩
    have h'' : (if mb.mark = none ∧ (c ∈ Q.fn ∨ ∃ cp cm, mb.ends = some (cp, cm) ∧ cp ∈ Q.fn)
        then { mb with mark := some e } else mb) = mb'' := Option.some.inj h'
    split at h''
    · subst h''; exact ⟨rfl, rfl⟩
    · subst h''; exact ⟨rfl, rfl⟩

/-- **Lemma 11 for a rule**, before settling. -/
theorem lemma11_rule (hP : P.NamesOk) (hS : S.NamesOk P) {ℓ : Label13} {i : Ident}
    {S'' : State13} (h : Rule13 P S ℓ i S'') : ∀ n, Reach S'' n → Old P S n := by
  have same : ∀ j t', S.T j = some t' →
      (∃ i t, S.T i = some t ∧ t'.proc = t.proc) := fun j t' h => ⟨j, t', h, rfl⟩
  have keepM : ∀ c mb'', S.M c = some mb'' →
      (∃ mb, S.M c = some mb ∧ mb''.ends = mb.ends ∧
        ∀ m, m ∈ mb''.q → m ∈ mb.q ∨ ∀ n, n ∈ m.v.names ++ m.caps → Old P S n) ∨
      mb''.q = [] := fun c mb'' h => Or.inl ⟨mb'', h, rfl, fun m hm => Or.inl hm⟩
  have keepΦ : ∀ φ v, S.Φ φ = some (.val v) →
      S.Φ φ = some (.val v) ∨ ∀ n, n ∈ v.names → Old P S n := fun _ _ h => Or.inl h
  cases h with
  | @«local» i t ℓ Φ' M' t' hi _ hl =>
    refine old_of_frame hS (fun j t'' hj => ?_) (lstep_Φ hi hl) (lstep_M hi hl)
    rcases setAt_eq_some hj with ⟨_, e⟩ | ⟨_, e⟩
    · cases e; exact Or.inr (lstep_fn hP hS hi hl)
    · exact Or.inl (same _ _ e)
  | done hi _ =>
    refine old_of_frame hS (fun j t'' hj => ?_) keepΦ keepM
    rcases setAt_eq_some hj with ⟨_, e⟩ | ⟨_, e⟩
    · cases e
    · exact Or.inl (same _ _ e)
  | @par i j k Q₁ Q₂ hi _ _ _ _ =>
    refine old_of_frame hS (fun j' t'' hj => ?_) keepΦ keepM
    rcases setAt_eq_some hj with ⟨_, e⟩ | ⟨_, hj⟩
    · cases e
      exact Or.inr (fun n hn => old_of_proc hi (List.mem_append_right _ hn))
    rcases setAt_eq_some hj with ⟨_, e⟩ | ⟨_, hj⟩
    · cases e
      exact Or.inr (fun n hn => old_of_proc hi (List.mem_append_left _ hn))
    rcases setAt_eq_some hj with ⟨_, e⟩ | ⟨_, e⟩
    · cases e
    · exact Or.inl (same _ _ e)
  | @spawn i j q es Q hi _ _ =>
    refine old_of_frame hS (fun j' t'' hj => ?_) keepΦ keepM
    rcases setAt_eq_some hj with ⟨_, e⟩ | ⟨_, hj⟩
    · cases e
      refine Or.inr (fun n hn => old_of_proc hi (mem_act_fn (Or.inl ?_)))
      simpa [Proc.fn, Action.names] using hn
    rcases setAt_eq_some hj with ⟨_, e⟩ | ⟨_, e⟩
    · cases e
      exact Or.inr (fun n hn => old_of_proc hi (mem_act_fn (Or.inr hn)))
    · exact Or.inl (same _ _ e)
  | @group i j h φ q es Q hi _ _ _ =>
    refine old_of_frame hS (fun j' t'' hj => ?_) keepΦ keepM
    rcases setAt_eq_some hj with ⟨_, e⟩ | ⟨_, hj⟩
    · cases e
      refine Or.inr (fun n hn => old_of_proc hi (mem_act_fn (Or.inl ?_)))
      have hn' : n ∈ Actual.namesL es := by simpa [Proc.fn, Action.names] using hn
      exact List.mem_append_right _ hn'
    rcases setAt_eq_some hj with ⟨_, e⟩ | ⟨_, e⟩
    · cases e
      exact Or.inr (fun n hn => old_of_proc hi (mem_act_fn (Or.inr hn)))
    · exact Or.inl (same _ _ e)
  | error hi _ _ _ =>
    refine old_of_frame hS (fun j t'' hj => ?_) (fun φ v hv => Or.inl (poison_val hv))
      (fun c mb'' hM => ?_)
    · rcases setAt_eq_some hj with ⟨_, e⟩ | ⟨_, e⟩
      · cases e
      · exact Or.inl (same _ _ e)
    · obtain ⟨mb, h₀, he, hq⟩ := markM_some hM
      exact Or.inl ⟨mb, h₀, he, fun m hm => Or.inl (hq ▸ hm)⟩
  | caught hi _ _ _ =>
    refine old_of_frame hS (fun j t'' hj => ?_) (fun φ v hv => Or.inl (poison_val hv))
      (fun c mb'' hM => ?_)
    · rcases setAt_eq_some hj with ⟨_, e⟩ | ⟨_, e⟩
      · cases e
      · exact Or.inl (same _ _ e)
    · obtain ⟨mb, h₀, he, hq⟩ := markM_some hM
      exact Or.inl ⟨mb, h₀, he, fun m hm => Or.inl (hq ▸ hm)⟩
  | @wakeDoomed i Q s hi _ _ =>
    refine old_of_frame hS (fun j t'' hj => ?_) keepΦ keepM
    rcases setAt_eq_some hj with ⟨_, e⟩ | ⟨_, e⟩
    · cases e; exact Or.inr (fun n hn => old_of_proc hi hn)
    · exact Or.inl (same _ _ e)
  | kill hi _ _ =>
    refine old_of_frame hS (fun j t'' hj => ?_) (fun φ v hv => Or.inl (poison_val hv))
      (fun c mb'' hM => ?_)
    · rcases setAt_eq_some hj with ⟨_, e⟩ | ⟨_, e⟩
      · cases e
      · exact Or.inl (same _ _ e)
    · obtain ⟨mb, h₀, he, hq⟩ := markM_some hM
      exact Or.inl ⟨mb, h₀, he, fun m hm => Or.inl (hq ▸ hm)⟩

end Rules

/-! ### Lemma 11 -/

section Lemma11

variable {P : Program} {S S' : State13} {ℓ : Label13} {i : Ident}

/-- **Lemma 11 (Reachable names only shrink).** Every name reachable after a step is
reachable before it, or was not allocated (the step allocated it), or is a name of `Ext`. -/
theorem lemma11 (hP : P.NamesOk) (hS : S.NamesOk P) (h : TStep13 P S ℓ i S') :
    ∀ n, Reach S' n → Reach S n ∨ Unalloc13 P S n ∨ P.D.ext n ≠ none := by
  obtain ⟨S'', hr, rfl⟩ := h
  exact fun n hn => lemma11_rule hP hS hr n (reach_of_settle hn)

open Classical in
theorem markM_keep {M : Name → Option MBox} {c : Name} {mb : MBox} (hc : M c = some mb)
    (Q : Proc) (e : Err) : ∃ mb'', markM M Q e c = some mb'' ∧ mb''.ends = mb.ends ∧
      mb''.q = mb.q := by
  refine ⟨if mb.mark = none ∧ (c ∈ Q.fn ∨ ∃ cp cm, mb.ends = some (cp, cm) ∧ cp ∈ Q.fn) then
    { mb with mark := some e } else mb, ?_, ?_⟩
  · show (M c).map _ = _
    rw [hc]; rfl
  · split <;> exact ⟨rfl, rfl⟩

/-- A rule keeps every mailbox, with its ends. -/
theorem rule_M {S'' : State13} (h : Rule13 P S ℓ i S'') {c : Name} {mb : MBox}
    (hc : S.M c = some mb) : ∃ mb'', S''.M c = some mb'' ∧ mb''.ends = mb.ends := by
  have other : ∀ (c' : Name) (o : Option MBox), c ≠ c' →
      ∃ mb'', setAt S.M c' o c = some mb'' ∧ mb''.ends = mb.ends :=
    fun c' o hne => ⟨mb, by rw [setAt_other _ _ hne, hc], rfl⟩
  cases h with
  | «local» _ _ hl =>
    cases hl with
    | @newc c' τ κ Q hc' _ =>
      exact other c' _ (fun e => by rw [e, hc'.2.1] at hc; cases hc)
    | @newce c' cp cm τ κ Q hc' _ _ _ _ _ _ _ _ =>
      exact other c' _ (fun e => by rw [e, hc'.2.1] at hc; cases hc)
    | @send Q₀ Q k c' t ws φs mb₀ _ hM₀ _ _ _ _ _ =>
      by_cases e : c = c'
      · subst e
        rw [hM₀] at hc
        cases hc
        exact ⟨_, setAt_same _ _ _, rfl⟩
      · exact other c' _ e
    | @recv Q₀ Q k c' x ys mb₀ m q _ hM₀ _ _ =>
      by_cases e : c = c'
      · subst e
        rw [hM₀] at hc
        cases hc
        exact ⟨_, setAt_same _ _ _, rfl⟩
      · exact other c' _ e
    | @onRecv k c' x ys Q₁ Q₂ mb₀ m q hM₀ _ _ =>
      by_cases e : c = c'
      · subst e
        rw [hM₀] at hc
        cases hc
        exact ⟨_, setAt_same _ _ _, rfl⟩
      · exact other c' _ e
    | _ => exact ⟨mb, hc, rfl⟩
  | error => obtain ⟨mb'', h, he, _⟩ := markM_keep hc _ _; exact ⟨mb'', h, he⟩
  | caught => obtain ⟨mb'', h, he, _⟩ := markM_keep hc _ _; exact ⟨mb'', h, he⟩
  | kill => obtain ⟨mb'', h, he, _⟩ := markM_keep hc _ _; exact ⟨mb'', h, he⟩
  | _ => exact ⟨mb, hc, rfl⟩

open Classical in
/-- A step keeps every mailbox, with its ends. -/
theorem tstep_M (h : TStep13 P S ℓ i S') {c : Name} {mb : MBox} (hc : S.M c = some mb) :
    ∃ mb', S'.M c = some mb' ∧ mb'.ends = mb.ends := by
  obtain ⟨S'', hr, rfl⟩ := h
  obtain ⟨mb'', h'', he⟩ := rule_M hr hc
  refine ⟨if Abandoned S'' c then { mb'' with q := [] } else mb'', ?_, ?_⟩
  · show (S''.M c).map _ = _
    rw [h'']; rfl
  · split <;> exact he

/-- A name of an allocated channel, or one of its ends, reachable after a step was
reachable before it. -/
theorem reach_back (hP : P.NamesOk) (hS : S.NamesOk P) (h : TStep13 P S ℓ i S') {c : Name}
    {mb : MBox} (hc : S.M c = some mb) {n : Name} (hn : n = c ∨ mb.HasEnd n)
    (hr : Reach S' n) : Reach S n := by
  rcases lemma11 hP hS h n hr with h | h | h
  · exact h
  · rcases hn with rfl | hn
    · rw [h.2.1] at hc; cases hc
    · exact absurd ⟨c, mb, hc, hn⟩ h.2.2.1
  · rcases hn with rfl | hn
    · rw [(hS.ext _ h).2.1] at hc; cases hc
    · exact absurd ⟨c, mb, hc, hn⟩ (hS.ext _ h).2.2

/-- A closed channel stays closed. -/
theorem lemma11_closed (hP : P.NamesOk) (hS : S.NamesOk P) (h : TStep13 P S ℓ i S')
    {c : Name} (hc : Closed S c) : Closed S' c := by
  obtain ⟨mb, hM, hnc, hncp⟩ := hc
  obtain ⟨mb', hM', he⟩ := tstep_M h hM
  refine ⟨mb', hM', fun hr => hnc (reach_back hP hS h hM (Or.inl rfl) hr), ?_⟩
  intro cp cm he' hr
  rw [he] at he'
  exact hncp cp cm he' (reach_back hP hS h hM (Or.inr ⟨cp, cm, he', Or.inl rfl⟩) hr)

/-- An abandoned channel stays abandoned. -/
theorem lemma11_abandoned (hP : P.NamesOk) (hS : S.NamesOk P) (h : TStep13 P S ℓ i S')
    {c : Name} (hc : Abandoned S c) : Abandoned S' c := by
  obtain ⟨mb, hM, hnc, hncm⟩ := hc
  obtain ⟨mb', hM', he⟩ := tstep_M h hM
  refine ⟨mb', hM', fun hr => hnc (reach_back hP hS h hM (Or.inl rfl) hr), ?_⟩
  intro cp cm he' hr
  rw [he] at he'
  exact hncm cp cm he' (reach_back hP hS h hM (Or.inr ⟨cp, cm, he', Or.inr rfl⟩) hr)

/-- A channel of `Ext` has no mailbox, so it is neither closed nor abandoned: the third case
of Lemma 11 does not concern its consequences. -/
theorem ext_not_closed (hS : S.NamesOk P) {c : Name} (hc : P.D.ext c ≠ none) :
    ¬ Closed S c ∧ ¬ Abandoned S c := by
  have hM := (hS.ext c hc).2.1
  exact ⟨fun ⟨_, h, _⟩ => (by rw [hM] at h; cases h), fun ⟨_, h, _⟩ => (by rw [hM] at h; cases h)⟩

open Classical in
/-- A closed channel with an empty queue keeps an empty queue: a message enters a queue only
by R-SEND, whose actor holds `c` or `c⁺`. -/
theorem lemma11_closed_empty (h : TStep13 P S ℓ i S') {c : Name} (hc : Closed S c)
    {mb : MBox} (hM : S.M c = some mb) (hq : mb.q = []) :
    ∃ mb', S'.M c = some mb' ∧ mb'.q = [] := by
  obtain ⟨mb₀, hM₀, hnc, hncp⟩ := hc
  rw [hM] at hM₀
  cases hM₀
  obtain ⟨S'', hr, rfl⟩ := h
  have other : ∀ (c' : Name) (o : Option MBox), c ≠ c' →
      ∃ mb'', setAt S.M c' o c = some mb'' ∧ mb''.q = [] :=
    fun c' o hne => ⟨mb, by rw [setAt_other _ _ hne, hM], hq⟩
  -- after the rule the queue at `c` is still empty
  have h'' : ∃ mb'', S''.M c = some mb'' ∧ mb''.q = [] := by
    cases hr with
    | @«local» i₀ t₀ ℓ₀ Φ' M' t' hi _ hl =>
      cases hl with
      | @newc c' τ κ Q hc' _ =>
        exact other c' _ (fun e => by rw [e, hc'.2.1] at hM; cases hM)
      | @newce c' cp cm τ κ Q hc' _ _ _ _ _ _ _ _ =>
        exact other c' _ (fun e => by rw [e, hc'.2.1] at hM; cases hM)
      | @send Q₀ Q k c' t ws φs mb₀ hv hM₀ hpos _ _ _ _ =>
        by_cases e : c = c'
        · subst e
          rw [hM] at hM₀
          cases hM₀
          have hk : Reach S k := .proc hi (sendView_fn hv (Or.inl (by simp [Term.names])))
          rcases hpos with rfl | ⟨cm, he⟩
          · exact absurd hk hnc
          · exact absurd hk (hncp k cm he)
        · exact other c' _ e
      | @recv Q₀ Q k c' x ys mb₀ m q _ hM₀ _ hq₀ =>
        by_cases e : c = c'
        · subst e
          rw [hM] at hM₀
          cases hM₀
          rw [hq] at hq₀; cases hq₀
        · exact other c' _ e
      | @onRecv k c' x ys Q₁ Q₂ mb₀ m q hM₀ _ hq₀ =>
        by_cases e : c = c'
        · subst e
          rw [hM] at hM₀
          cases hM₀
          rw [hq] at hq₀; cases hq₀
        · exact other c' _ e
      | _ => exact ⟨mb, hM, hq⟩
    | error => obtain ⟨mb'', h, _, he⟩ := markM_keep hM _ _; exact ⟨mb'', h, he ▸ hq⟩
    | caught => obtain ⟨mb'', h, _, he⟩ := markM_keep hM _ _; exact ⟨mb'', h, he ▸ hq⟩
    | kill => obtain ⟨mb'', h, _, he⟩ := markM_keep hM _ _; exact ⟨mb'', h, he ▸ hq⟩
    | _ => exact ⟨mb, hM, hq⟩
  obtain ⟨mb'', hM'', hq''⟩ := h''
  refine ⟨if Abandoned S'' c then { mb'' with q := [] } else mb'', ?_, ?_⟩
  · show (S''.M c).map _ = _
    rw [hM'']; rfl
  · split
    · rfl
    · exact hq''

end Lemma11

end StreamLog
