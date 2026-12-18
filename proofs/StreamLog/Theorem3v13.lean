/-
StreamLog v0.13.2, §4.3 and §3.7: Theorem 3 (single assignment and no orphaned promises)
for the states of v0.13.

(a) A task whose head is a bind `φ! := t` owns `φ!`, and `Φ(φ) = None` (`theorem3_a_13`);
no owner of any kind holds a resolved future (`theorem3_no_second_bind_13`).
(b) Each `φ` with `Φ(φ) = None` has exactly one owner holding `φ!`: a task, a message in
the queue of a channel that is not abandoned, or a group that has a member
(`theorem3_b_13`). That queued messages are never in an abandoned channel holds after
every step, because settling empties those queues and changes no reachable name
(`State13.Settled`, `settle_settled`).
(c) In a fair maximal execution, a task occurrence that stays in `waitf(φ)` sees `φ`
unresolved, with exactly one owner, at every later point (`theorem3_c_13`). Fairness has
the three clauses of §3.7; the proof uses clause (ii) and that resolution is stable.

The three conditions §3.7 adds as stable in v0.13 are stable here: a closed channel stays
closed and an abandoned one abandoned (Lemma 11), and a doomed task stays doomed
(`doomed_stable`), `stable13`.
-/
import StreamLog.Progress13
import StreamLog.Theorem3c

namespace StreamLog

/-! ### Settled states -/

/-- No abandoned channel has a message in its queue: the state after every step. -/
def State13.Settled (S : State13) : Prop :=
  ∀ c mb, S.M c = some mb → Abandoned S c → mb.q = []

section Settled

variable {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx}

/-- Settling keeps every reachable name, when the futures it resolves were unbound. -/
theorem reach_settle (hE : ∀ φ, Ends S φ → S.Φ φ = some .unbound)
    (hD : ∀ φ, Drops S φ → S.Φ φ = some .unbound) : ∀ {n : Name}, Reach S n → Reach (settle S) n := by
  intro n h
  induction h with
  | proc hT hn => exact .proc hT hn
  | @fut φ v n _ hΦ hn ih =>
    have hkeep : (settle S).Φ φ = some (.val v) := by
      by_cases he : Ends S φ
      · rw [hE φ he] at hΦ; cases hΦ
      by_cases hd : Drops S φ
      · rw [hD φ hd] at hΦ; cases hΦ
      rw [settle_Φ_keep he hd]; exact hΦ
    exact .fut ih hkeep hn
  | @msgC c mb m n hr hM hm hn ih =>
    obtain ⟨mb', h', _, _, hq⟩ := settle_M_of hM
    rcases hq with ⟨hq, _⟩ | ⟨_, hab⟩
    · exact .msgC ih h' (hq ▸ hm) hn
    · obtain ⟨_, _, hnr, _⟩ := hab
      exact absurd hr hnr
  | @msgM c cp cm mb m n hr hM he hm hn ih =>
    obtain ⟨mb', h', he', _, hq⟩ := settle_M_of hM
    rcases hq with ⟨hq, _⟩ | ⟨_, hab⟩
    · exact .msgM ih h' (he'.trans he) (hq ▸ hm) hn
    · obtain ⟨mb₀, hM₀, _, hncm⟩ := hab
      rw [hM] at hM₀; cases hM₀
      exact absurd hr (hncm cp cm he)

/-- The state after settling is settled. -/
theorem settle_settled (hE : ∀ φ, Ends S φ → S.Φ φ = some .unbound)
    (hD : ∀ φ, Drops S φ → S.Φ φ = some .unbound) : (settle S).Settled := by
  intro c mb' h hab
  obtain ⟨mb, hM, he, _, hq⟩ := settle_M_some h
  rcases hq with ⟨_, hna⟩ | ⟨hq, _⟩
  · exfalso
    apply hna
    obtain ⟨mb'', h'', hnr, hncm⟩ := hab
    rw [h] at h''; cases h''
    exact ⟨mb, hM, fun hr => hnr (reach_settle hE hD hr),
      fun cp cm he₀ hr => hncm cp cm (he.trans he₀) (reach_settle hE hD hr)⟩
  · exact hq

theorem WTW13U.settle_settled (h : WTW13U P Δ S Pis) : (settle S).Settled :=
  _root_.StreamLog.settle_settled
    (fun φ ⟨g, ge, hG, hc, _⟩ => h.grpOwn φ ⟨g, ge, hG, hc⟩)
    (fun φ ⟨c, mb, m, hc, _, hm, hφ⟩ => h.msgOwn φ ⟨c, mb, m, hc, hm, hφ⟩)

/-- After a step from a well-typed state, the state is settled. -/
theorem tstep13_settled (hP : P.Ok) (h : WTW13U P Δ S Pis) {ℓ : Label13} {i : Ident}
    {S' : State13} (hs : TStep13 P S ℓ i S') : S'.Settled := by
  obtain ⟨S'', hr, rfl⟩ := hs
  obtain ⟨_, _, _, h'⟩ := rule13_preserves hP h hr
  exact h'.settle_settled

/-- Well-typed and settled in every state reachable from a well-typed, settled state. -/
theorem wt13_reach (hP : P.Ok) (hout : P.OutcomesTyped) {S₀ : State13} (h0 : WT13 P Δ S₀)
    (hs0 : S₀.Settled) {S : State13}
    (hst : Star (fun A B => ∃ ℓ i, TStep13 P A ℓ i B) S₀ S) :
    ∃ Δ', WT13 P Δ' S ∧ S.Settled := by
  induction hst with
  | refl => exact ⟨Δ, h0, hs0⟩
  | tail _ hst ih =>
    obtain ⟨Δ₁, ⟨Pis₁, h₁⟩, _⟩ := ih
    obtain ⟨ℓ, i, hst'⟩ := hst
    obtain ⟨Δ₂, _, h₂⟩ := theorem1_13 hP hout h₁ hst'
    exact ⟨Δ₂, h₂, tstep13_settled hP h₁.toWTW13U hst'⟩

end Settled

/-! ### Theorem 3(a)(b) -/

section AB

variable {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx}

/-- **Theorem 3(a), v0.13.** A task whose head is a bind `w := t` owns `w`, which is a
concrete `φ!`, and `Φ(φ) = None`. -/
theorem theorem3_a_13 (h : WTW13U P Δ S Pis) {i : Ident} {w : Cap} {t : Term} {Q : Proc}
    {s : Status} (hi : S.T i = some ⟨.act (.bind w t) Q, s⟩) :
    ∃ φ τ, w = .fut φ ∧ Pis i (.fut φ) = some τ ∧ S.Φ φ = some .unbound := by
  obtain ⟨⟨Γ, _, hty⟩, _, _⟩ := h.tasks i _ hi
  have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.bind w t) Q) := hty
  cases hty' with
  | bind hw _ _ _ =>
    cases w with
    | pvar y => rw [h.pvar i y] at hw; cases hw
    | fut φ => exact ⟨φ, _, rfl, hw, (h.taskOwn i φ _ hw).1⟩

/-- No owner of any kind holds a future that is not `None`: none is bound twice. -/
theorem theorem3_no_second_bind_13 (h : WTW13U P Δ S Pis) {φ : Name}
    (hφ : S.Φ φ ≠ some .unbound) :
    (∀ i, Pis i (.fut φ) = none) ∧ ¬ MsgOwns S φ ∧ ¬ GrpOwns S φ := by
  refine ⟨fun i => ?_, fun hm => hφ (h.msgOwn φ hm), fun hg => hφ (h.grpOwn φ hg)⟩
  cases hp : Pis i (.fut φ) with
  | none => rfl
  | some τ => exact absurd (h.taskOwn i φ τ hp).1 hφ

/-- `φ!` has exactly one owner: a task of the state, a message in the queue of a channel
that is not abandoned (at one position), or a group that has a member. -/
def OneOwner13 (S : State13) (Pis : Ident → PCtx) (φ : Name) : Prop :=
  (∃ i, S.T i ≠ none ∧ Pis i (.fut φ) ≠ none ∧ (∀ j, Pis j (.fut φ) ≠ none → j = i) ∧
      ¬ MsgOwns S φ ∧ ¬ GrpOwns S φ) ∨
  (∃ c mb k m, S.M c = some mb ∧ mb.q[k]? = some m ∧ φ ∈ m.caps ∧ ¬ Abandoned S c ∧
      (∀ c' mb' (k' : Nat) m', S.M c' = some mb' → mb'.q[k']? = some m' → φ ∈ m'.caps →
        c' = c ∧ k' = k) ∧
      (∀ i, Pis i (.fut φ) = none) ∧ ¬ GrpOwns S φ) ∨
  (∃ g ge, S.G g = some ge ∧ ge.cap = φ ∧ HasMember S g ∧
      (∀ g' ge', S.G g' = some ge' → ge'.cap = φ → g' = g) ∧
      (∀ i, Pis i (.fut φ) = none) ∧ ¬ MsgOwns S φ)

/-- **Theorem 3(b), v0.13.** In a well-typed settled state, each `φ` with `Φ(φ) = None` has
exactly one owner holding `φ!`: a task, a message in the queue of a channel that is not
abandoned, or a group that has a member. -/
theorem theorem3_b_13 (h : WTW13 P Δ S Pis) (hset : S.Settled) {φ : Name}
    (hφ : S.Φ φ = some .unbound) : OneOwner13 S Pis φ := by
  have hnt : ∀ i, MsgOwns S φ ∨ GrpOwns S φ → Pis i (.fut φ) = none := by
    intro i ho
    cases hp : Pis i (.fut φ) with
    | none => rfl
    | some τ =>
      have hp' : Pis i (.fut φ) ≠ none := by rw [hp]; exact Option.some_ne_none _
      rcases ho with ho | ho
      · exact absurd ho (h.tm i φ hp')
      · exact absurd ho (h.tg i φ hp')
  rcases h.owned φ hφ with ⟨i, hi⟩ | hm | hg
  · refine Or.inl ⟨i, fun hT => hi (h.empty i hT _), hi, fun j hj => ?_, h.tm i φ hi,
      h.tg i φ hi⟩
    by_cases e : j = i
    · exact e
    · exact absurd (h.tt i j _ (fun e' => e e'.symm) hi) hj
  · obtain ⟨c, mb, m, hc, hm', hφm⟩ := hm
    obtain ⟨k, hk⟩ := mem_getElem? hm'
    refine Or.inr (Or.inl ⟨c, mb, k, m, hc, hk, hφm, fun hab => ?_,
      fun c' mb' k' m' h₁ h₂ h₃ => h.mm c' c mb' mb k' k m' m φ h₁ h₂ h₃ hc hk hφm,
      fun i => hnt i (Or.inl ⟨c, mb, m, hc, hm', hφm⟩),
      h.mg φ ⟨c, mb, m, hc, hm', hφm⟩⟩)
    rw [hset c mb hc hab] at hm'
    cases hm'
  · obtain ⟨g, ge, hG, hcap⟩ := hg
    refine Or.inr (Or.inr ⟨g, ge, hG, hcap, h.grpMember g ge hG,
      fun g' ge' h₁ h₂ => h.gg g' g ge' ge h₁ hG (h₂.trans hcap.symm),
      fun i => hnt i (Or.inr ⟨g, ge, hG, hcap⟩),
      fun hm => h.mg φ hm ⟨g, ge, hG, hcap⟩⟩)

/-- Theorem 3(a) in every state reachable from a well-typed, settled state. -/
theorem theorem3_a_13_reach (hP : P.Ok) (hout : P.OutcomesTyped) {S₀ : State13}
    (h0 : WT13 P Δ S₀) (hs0 : S₀.Settled)
    (hst : Star (fun A B => ∃ ℓ i, TStep13 P A ℓ i B) S₀ S) {i : Ident} {w : Cap} {t : Term}
    {Q : Proc} {s : Status} (hi : S.T i = some ⟨.act (.bind w t) Q, s⟩) :
    ∃ φ, w = .fut φ ∧ S.Φ φ = some .unbound := by
  obtain ⟨Δ', ⟨Pis', h'⟩, _⟩ := wt13_reach hP hout h0 hs0 hst
  obtain ⟨φ, _, e, _, hφ⟩ := theorem3_a_13 h'.toWTW13U hi
  exact ⟨φ, e, hφ⟩

/-- Theorem 3(b) in every state reachable from a well-typed, settled state. -/
theorem theorem3_b_13_reach (hP : P.Ok) (hout : P.OutcomesTyped) {S₀ : State13}
    (h0 : WT13 P Δ S₀) (hs0 : S₀.Settled)
    (hst : Star (fun A B => ∃ ℓ i, TStep13 P A ℓ i B) S₀ S) {φ : Name}
    (hφ : S.Φ φ = some .unbound) : ∃ Δ' Pis', WTW13 P Δ' S Pis' ∧ OneOwner13 S Pis' φ := by
  obtain ⟨Δ', ⟨Pis', h'⟩, hset⟩ := wt13_reach hP hout h0 hs0 hst
  exact ⟨Δ', Pis', h', theorem3_b_13 h' hset hφ⟩

end AB

end StreamLog

namespace StreamLog

/-! ### Executions of v0.13 and fairness (§3.7) -/

/-- An execution with actors of v0.13: states `S n`, and for every `n` below the length
(`none`: infinite) a step with label `ℓ n` and actor `a n` from `S n` to `S (n + 1)`. -/
structure AExec13 (P : Program) where
  S : Nat → State13
  len : Option Nat
  ℓ : Nat → Label13
  a : Nat → Ident
  step : ∀ n, (∀ m, len = some m → n < m) → TStep13 P (S n) (ℓ n) (a n) (S (n + 1))

/-- R-SEND of task `i` into the queue of `c`, followed by settling. -/
def SendsTo13 (P : Program) (S : State13) (i : Ident) (c : Name) (S' : State13) : Prop :=
  ∃ Q₀ Q k t ws φs mb, S.T i = some ⟨Q₀, .run⟩ ∧ ¬ Doomed S i ∧
    LStep13 P S (Others13 S i) ⟨Q₀, .run⟩ .tau S.Φ
      (setAt S.M c (some { mb with q := mb.q ++ [⟨t, φs⟩] })) ⟨Q, .run⟩ ∧
    Q₀.sendView = some (.name k, t, ws, Q) ∧ S.M c = some mb ∧
    S' = settle (S.withMT (setAt S.M c (some { mb with q := mb.q ++ [⟨t, φs⟩] }))
      (setAt S.T i (some ⟨Q, .run⟩)))

namespace AExec13

variable {P : Program} (E : AExec13 P)

/-- `S n` is a state of the execution. -/
def InRange (n : Nat) : Prop := ∀ m, E.len = some m → n ≤ m

/-- Maximal (§3.2): infinite, or its last state has no step but inputs from the
environment. -/
def Maximal : Prop :=
  ∀ L, E.len = some L → ∀ ℓ j S', TStep13 P (E.S L) ℓ j S' → ∃ c v, ℓ = .inp c v

/-- Clause (i) of §3.7: no identity stays in `run` or `srch` with an enabled step that is
not an input, from some point on, without a later step of its own. -/
def FairRun : Prop :=
  E.len = none → ∀ i k,
    (∀ n, k ≤ n → ∃ t, (E.S n).T i = some t ∧ (t.st = .run ∨ ∃ Ξ A, t.st = .srch Ξ A)) →
    (∀ n, k ≤ n → ∃ ℓ S', TStep13 P (E.S n) ℓ i S' ∧ ∀ c v, ℓ ≠ .inp c v) →
    ∃ n, k ≤ n ∧ E.a n = i

/-- Clause (ii) of §3.7, strong fairness for waking: no identity stays suspended from some
point on, with R-WAKE enabled infinitely often and no later step of its own (a suspended
task's only steps are R-WAKE). -/
def FairWake : Prop :=
  E.len = none → ∀ i k,
    (∀ n, k ≤ n → ∃ t, (E.S n).T i = some t ∧ t.st.Suspended) →
    (∀ m, ∃ n, m ≤ n ∧ k ≤ n ∧ ∃ S', TStep13 P (E.S n) .tau i S') →
    ∃ n, k ≤ n ∧ E.a n = i

/-- Clause (iii) of §3.7, eventual notice: no channel is the target of infinitely many
R-SEND steps taken while it is abandoned. -/
def FairNotice : Prop :=
  E.len = none → ∀ c, ¬ ∀ m, ∃ n, m ≤ n ∧ Abandoned (E.S n) c ∧
    SendsTo13 P (E.S n) (E.a n) c (E.S (n + 1))

/-- A fair execution (§3.7): the three clauses. -/
def Fair : Prop := E.FairRun ∧ E.FairWake ∧ E.FairNotice

end AExec13

/-! ### Resolution is stable -/

section Stable

variable {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx}

/-- A rule that rewrites one task changes `Φ` only by R-NEWF (at an unallocated name) and
R-BIND (at an unresolved future). -/
theorem LStep13.store_cases {others : Name → Prop} {t : Task} {ℓ : Label13} {Φ' : FStore}
    {M' : Name → Option MBox} {t' : Task} (h : LStep13 P S others t ℓ Φ' M' t') :
    Φ' = S.Φ ∨ (∃ φ, S.Φ φ = none ∧ Φ' = setAt S.Φ φ (some .unbound)) ∨
      (∃ φ v, S.Φ φ = some .unbound ∧ Φ' = setAt S.Φ φ (some (.val v))) := by
  cases h
  case newf hu _ => exact Or.inr (Or.inl ⟨_, hu.1, rfl⟩)
  case bind hφ _ => exact Or.inr (Or.inr ⟨_, _, hφ, rfl⟩)
  all_goals exact Or.inl rfl

/-- In a well-typed state a resolved future keeps its value across a rule. -/
theorem rule13_store_stable (h : WTW13U P Δ S Pis) {ℓ : Label13} {i : Ident} {S'' : State13}
    (hr : Rule13 P S ℓ i S'') {φ : Name} {f : FutVal} (hφ : S.Φ φ = some f)
    (hf : f ≠ .unbound) : S''.Φ φ = some f := by
  have poisoned : ∀ {j : Ident} {t : Task} (e : Err), S.T j = some t →
      poison S.Φ t.proc e φ = some f := by
    intro j t e hj
    unfold poison
    split
    · rename_i hmem
      obtain ⟨⟨Γ, _, hty⟩, _, _⟩ := h.tasks j t hj
      have hne := (lemma2_iii hty (.fut φ)).1 hmem
      cases hτ : Pis j (.fut φ) with
      | none => exact absurd hτ hne
      | some τ =>
        rw [(h.taskOwn j φ τ hτ).1] at hφ
        cases hφ; exact absurd rfl hf
    · exact hφ
  cases hr with
  | «local» _ _ hl =>
    rcases hl.store_cases with heq | ⟨φ', hn, heq⟩ | ⟨φ', v, hu, heq⟩
    · dsimp only; rw [heq]; exact hφ
    · dsimp only
      have hne : φ ≠ φ' := fun e => by rw [e, hn] at hφ; cases hφ
      rw [heq, setAt_other _ _ hne]; exact hφ
    · dsimp only
      have hne : φ ≠ φ' := fun e => by rw [e, hu] at hφ; cases hφ; exact hf rfl
      rw [heq, setAt_other _ _ hne]; exact hφ
  | done _ _ => exact hφ
  | par _ _ _ _ _ => exact hφ
  | spawn _ _ _ => exact hφ
  | group _ _ _ _ => exact hφ
  | error hi _ _ _ => exact poisoned _ hi
  | caught hi _ _ _ => exact poisoned _ hi
  | wakeDoomed _ _ _ => exact hφ
  | kill hi _ _ => exact poisoned (t := ⟨_, _⟩) _ hi

/-- In a well-typed state a resolved future keeps its value across a step: settling
resolves only unbound futures. -/
theorem tstep13_store_stable (hP : P.Ok) (h : WTW13U P Δ S Pis) {ℓ : Label13} {i : Ident}
    {S' : State13} (hs : TStep13 P S ℓ i S') {φ : Name} {f : FutVal} (hφ : S.Φ φ = some f)
    (hf : f ≠ .unbound) : S'.Φ φ = some f := by
  obtain ⟨S'', hr, rfl⟩ := hs
  have h₁ := rule13_store_stable h hr hφ hf
  obtain ⟨_, _, _, h''⟩ := rule13_preserves hP h hr
  have he : ¬ Ends S'' φ := fun ⟨g, ge, hG, hc, _⟩ => by
    rw [h''.grpOwn φ ⟨g, ge, hG, hc⟩] at h₁; cases h₁; exact hf rfl
  have hd : ¬ Drops S'' φ := fun ⟨c, mb, m, hc, _, hm, hφm⟩ => by
    rw [h''.msgOwn φ ⟨c, mb, m, hc, hm, hφm⟩] at h₁; cases h₁; exact hf rfl
  rw [settle_Φ_keep he hd]; exact h₁

/-- A step whose actor waits on a future is an R-WAKE: afterwards the task runs. -/
theorem tstep13_waitf_actor {ℓ : Label13} {i : Ident} {S' : State13}
    (hs : TStep13 P S ℓ i S') {Q : Proc} {φ : Name} (hi : S.T i = some ⟨Q, .waitf φ⟩) :
    S'.T i = some ⟨Q, .run⟩ := by
  obtain ⟨S'', hr, rfl⟩ := hs
  show S''.T i = _
  cases hr with
  | «local» hi' _ hl =>
    rw [hi] at hi'
    cases hi'
    cases hl with
    | wakeF _ _ => exact setAt_same _ _ _
  | done hi' _ => rw [hi] at hi'; cases hi'
  | par hi' _ _ _ _ => rw [hi] at hi'; cases hi'
  | spawn hi' _ _ => rw [hi] at hi'; cases hi'
  | group hi' _ _ _ => rw [hi] at hi'; cases hi'
  | error hi' _ hr _ => rw [hi] at hi'; cases hi'; cases hr
  | caught hi' _ hr _ => rw [hi] at hi'; cases hi'; cases hr
  | wakeDoomed hi' _ _ => rw [hi] at hi'; cases hi'; exact setAt_same _ _ _
  | kill hi' hs' _ =>
    rw [hi] at hi'; cases hi'
    rcases hs' with e | ⟨_, _, e⟩ <;> cases e

/-- R-WAKE of a task waiting on a resolved future is enabled, doomed or not. -/
theorem wake_enabled13 {i : Ident} {Q : Proc} {φ : Name} {f : FutVal}
    (hi : S.T i = some ⟨Q, .waitf φ⟩) (hφ : S.Φ φ = some f) (hf : f ≠ .unbound) :
    ∃ S', TStep13 P S .tau i S' := by
  by_cases hd : Doomed S i
  · exact ⟨_, _, Rule13.wakeDoomed hi (Or.inl ⟨φ, rfl⟩) hd, rfl⟩
  · exact ⟨_, _, Rule13.local hi hd (LStep13.wakeF hφ hf), rfl⟩

/-- Every state of an execution from a well-typed, settled state is well-typed and settled
(Theorem 1). -/
theorem AExec13.wt (hP : P.Ok) (hout : P.OutcomesTyped) (E : AExec13 P) (h0 : WT13 P Δ (E.S 0))
    (hs0 : (E.S 0).Settled) :
    ∀ n, E.InRange n → ∃ Δ', WT13 P Δ' (E.S n) ∧ (E.S n).Settled := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨Δ, h0, hs0⟩
  | succ n ih =>
    intro hr
    obtain ⟨Δ₁, ⟨Pis₁, h₁⟩, _⟩ := ih (fun m hm => Nat.le_of_succ_le (hr m hm))
    have hs := E.step n (fun m hm => hr m hm)
    obtain ⟨Δ₂, _, h₂⟩ := theorem1_13 hP hout h₁ hs
    exact ⟨Δ₂, h₂, tstep13_settled hP h₁.toWTW13U hs⟩

end Stable

/-! ### Theorem 3(c) -/

/-- **Theorem 3(c), v0.13.** In a fair maximal execution from a well-typed, settled state,
if the task `i` is in status `waitf(φ)` in every state from `k` on, then in every such
state `φ` is unresolved and has exactly one owner: a task, a message in the queue of a
channel that is not abandoned, or a group that has a member. -/
theorem theorem3_c_13 {P : Program} (hP : P.Ok) (hout : P.OutcomesTyped) (E : AExec13 P)
    {Δ : NCtx} (h0 : WT13 P Δ (E.S 0)) (hs0 : (E.S 0).Settled) (hmax : E.Maximal)
    (hfair : E.Fair) {i : Ident} {k : Nat} {φ : Name}
    (hstay : ∀ n, k ≤ n → E.InRange n → ∃ Q, (E.S n).T i = some ⟨Q, .waitf φ⟩) :
    ∀ n, k ≤ n → E.InRange n → (E.S n).Φ φ = some .unbound ∧
      ∃ Δ' Pis, WTW13 P Δ' (E.S n) Pis ∧ OneOwner13 (E.S n) Pis φ := by
  have hwt := AExec13.wt hP hout E h0 hs0
  -- in every state from `k` on, `φ` is allocated: the waiter's head is `wait φ(x)`
  have halloc : ∀ n, k ≤ n → E.InRange n → ∃ f, (E.S n).Φ φ = some f := by
    intro n hkn hn
    obtain ⟨Q, hQ⟩ := hstay n hkn hn
    obtain ⟨Δ', ⟨Pis, hw⟩, _⟩ := hwt n hn
    obtain ⟨⟨Γ, hU, hty⟩, hcoh, _⟩ := hw.tasks i _ hQ
    obtain ⟨x, Q', rfl⟩ := hcoh
    have hty' : Typed P.D VSet.empty Γ Δ' (Pis i) (.act (.wait (.name φ) x) Q') := hty
    cases hty' with
    | wait hk hgk _ _ _ =>
      obtain ⟨φ', f, hφ', hf⟩ := hw.toWTW13U.fut_pos hP hU hk hgk
      cases hφ'
      exact ⟨f, hf⟩
  -- once resolved, resolved for good
  have hstable : ∀ n f, E.InRange n → (E.S n).Φ φ = some f → f ≠ .unbound →
      ∀ d, E.InRange (n + d) → (E.S (n + d)).Φ φ = some f := by
    intro n f _ hf hne d
    induction d with
    | zero => exact fun _ => hf
    | succ d ih =>
      intro hr
      have hr' : E.InRange (n + d) := fun m hm => Nat.le_of_succ_le (hr m hm)
      obtain ⟨Δ', ⟨Pis, hw⟩, _⟩ := hwt _ hr'
      exact tstep13_store_stable hP hw.toWTW13U (E.step (n + d) (fun m hm => hr m hm))
        (ih hr') hne
  intro n hkn hn
  have hunb : (E.S n).Φ φ = some .unbound := by
    obtain ⟨f, hf⟩ := halloc n hkn hn
    by_cases hfu : f = .unbound
    · rw [hf, hfu]
    exfalso
    have hwake : ∀ d, E.InRange (n + d) → ∃ S', TStep13 P (E.S (n + d)) .tau i S' := by
      intro d hr
      obtain ⟨Q, hQ⟩ := hstay (n + d) (Nat.le_trans hkn (Nat.le_add_right _ _)) hr
      exact wake_enabled13 hQ (hstable n f hn hf hfu d hr) hfu
    cases hlen : E.len with
    | none =>
      have hinf : ∀ m, E.InRange m := fun m L hL => by rw [hlen] at hL; cases hL
      obtain ⟨m, hkm, ham⟩ := hfair.2.1 hlen i k
        (fun m hkm => by
          obtain ⟨Q, hQ⟩ := hstay m hkm (hinf m)
          exact ⟨_, hQ, trivial⟩)
        (fun m => ⟨n + m, by omega, by omega, hwake m (hinf _)⟩)
      obtain ⟨Q, hQ⟩ := hstay m hkm (hinf m)
      have hs := E.step m (fun L hL => by rw [hlen] at hL; cases hL)
      rw [ham] at hs
      have hrun := tstep13_waitf_actor hs hQ
      obtain ⟨Q', hQ'⟩ := hstay (m + 1) (by omega) (hinf _)
      rw [hrun] at hQ'
      cases hQ'
    | some L =>
      have hnL : n ≤ L := hn L hlen
      have hr : E.InRange (n + (L - n)) := fun m hm => by rw [hlen] at hm; cases hm; omega
      obtain ⟨S', hs⟩ := hwake (L - n) hr
      have heq : n + (L - n) = L := by omega
      rw [heq] at hs
      obtain ⟨c, v, hcv⟩ := hmax L hlen _ _ _ hs
      cases hcv
  refine ⟨hunb, ?_⟩
  obtain ⟨Δ', ⟨Pis, hw⟩, hset⟩ := hwt n hn
  exact ⟨Δ', Pis, hw, theorem3_b_13 hw hset hunb⟩

end StreamLog

namespace StreamLog

/-! ### The three stable conditions of v0.13 (§3.7) -/

section StableConditions

variable {P : Program} {Δ : NCtx} {S : State13}

/-- **A doomed task stays doomed**: while it exists, its group keeps a mark (R-ERROR only
adds marks, and a group with a member is not removed by settling). -/
theorem doomed_stable {ℓ : Label13} {j : Ident} {S' : State13} (hs : TStep13 P S ℓ j S')
    {i : Ident} (hd : Doomed S i) (hi : S.T i ≠ none) (hi' : S'.T i ≠ none) : Doomed S' i := by
  classical
  obtain ⟨S'', hr, rfl⟩ := hs
  obtain ⟨g, ge, e, hg, hG, hm⟩ := hd
  -- the group and the mark of `i` before settling
  have pre : S''.grp i = some g ∧ ∃ ge', S''.G g = some ge' ∧ ge'.mark ≠ none := by
    have hne : ∀ {k : Ident}, S.T k = none → i ≠ k := fun hk e' => hi (e' ▸ hk)
    cases hr with
    | «local» _ _ _ => exact ⟨hg, ge, hG, by rw [hm]; exact Option.some_ne_none _⟩
    | done _ _ => exact ⟨hg, ge, hG, by rw [hm]; exact Option.some_ne_none _⟩
    | par _ _ hj hk _ =>
      refine ⟨?_, ge, hG, by rw [hm]; exact Option.some_ne_none _⟩
      show setAt (setAt S.grp _ (S.grp _)) _ (S.grp _) i = some g
      rw [setAt_other _ _ (hne hk), setAt_other _ _ (hne hj)]; exact hg
    | spawn _ _ hj =>
      refine ⟨?_, ge, hG, by rw [hm]; exact Option.some_ne_none _⟩
      show setAt S.grp _ (S.grp _) i = some g
      rw [setAt_other _ _ (hne hj)]; exact hg
    | @group _ _ h₀ _ _ _ _ _ _ hj hG₀ =>
      refine ⟨?_, ge, ?_, by rw [hm]; exact Option.some_ne_none _⟩
      · show setAt S.grp _ (some h₀) i = some g
        rw [setAt_other _ _ (hne hj)]; exact hg
      · show setAt S.G h₀ _ g = some ge
        have : g ≠ h₀ := fun e' => by rw [e', hG₀] at hG; cases hG
        rw [setAt_other _ _ this]; exact hG
    | error _ _ _ _ => exact ⟨hg, ge, hG, by rw [hm]; exact Option.some_ne_none _⟩
    | @caught _ _ _ g₀ _ _ _ _ =>
      refine ⟨hg, ?_⟩
      show ∃ ge', markG S g₀ _ g = some ge' ∧ ge'.mark ≠ none
      rw [markG_eq, hG]
      refine ⟨_, rfl, ?_⟩
      dsimp only
      split
      · exact Option.some_ne_none _
      · split
        · exact Option.some_ne_none _
        · rw [hm]; exact Option.some_ne_none _
    | wakeDoomed _ _ _ => exact ⟨hg, ge, hG, by rw [hm]; exact Option.some_ne_none _⟩
    | kill _ _ _ => exact ⟨hg, ge, hG, by rw [hm]; exact Option.some_ne_none _⟩
  obtain ⟨hg', ge', hG', hm'⟩ := pre
  -- settling keeps the group: `i` is a member
  have hmem : HasMember S'' g := by
    cases hT : S''.T i with
    | none => exact absurd hT hi'
    | some t => exact ⟨i, t, g, hT, hg', .refl _⟩
  cases hmk : ge'.mark with
  | none => exact absurd hmk hm'
  | some e' =>
    refine ⟨g, ge', e', hg', ?_, hmk⟩
    show (if HasMember S'' g then S''.G g else none) = some ge'
    simp only [hmem, ite_true]; exact hG'

/-- **The three conditions of v0.13 that are stable** (§3.7): a closed channel stays
closed, an abandoned one stays abandoned (Lemma 11), and a doomed task stays doomed. -/
theorem stable13 (hP : P.Ok) (hB : P.BulkNames) (h : WT13 P Δ S) {ℓ : Label13} {j : Ident}
    {S' : State13} (hs : TStep13 P S ℓ j S') :
    (∀ c, Closed S c → Closed S' c) ∧ (∀ c, Abandoned S c → Abandoned S' c) ∧
      (∀ i, Doomed S i → S.T i ≠ none → S'.T i ≠ none → Doomed S' i) :=
  ⟨fun _ hc => lemma11_closed_wt hP hB h hs hc, fun _ hc => lemma11_abandoned_wt hP hB h hs hc,
    fun _ hd hi hi' => doomed_stable hs hd hi hi'⟩

end StableConditions

end StreamLog
