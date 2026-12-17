import StreamLog.Theorem2

/-!
# Theorem 3(c) (§4.3, §3.7): no orphaned promise along a fair execution

If a task occurrence stays in status `waitf(φ)` from some point of a fair maximal
execution in all later states, then at every later point `Φ(φ) = None` and exactly one
task owns `φ!` (`theorem3_c`).

Executions with actors are sequences of states with a transition and its actor between
consecutive ones (`AExec`), finite or infinite. Maximality (§3.2) and clause (ii) of
fairness (§3.7, strong fairness for waking) are stated on them; clause (i) is not used.
The proof is the sketch of §4.3: resolution of a future is stable in a well-typed state
(R-ERROR poisons only owned, hence unresolved, futures: Lemma 2(iii) and the ownership
invariant), so once `φ` is resolved R-WAKE stays enabled for the waiter; fairness then
makes it fire in an infinite execution, and in a finite maximal one its last state would
have a transition that is not an input. Either contradicts that the waiter stays.
-/

namespace StreamLog

/-! ### Executions with actors -/

/-- An execution with actors (§3.1): states `S n`, and for every `n` below the length
(`none`: infinite) a transition with label `ℓ n` and actor `a n` from `S n` to
`S (n + 1)`. -/
structure AExec (P : Program) where
  S : Nat → State
  len : Option Nat
  ℓ : Nat → Label
  a : Nat → Ident
  step : ∀ n, (∀ m, len = some m → n < m) → TStep P (S n) (ℓ n) (a n) (S (n + 1))

/-- `waitf`, `waitc` and `blk`. -/
def Status.Suspended : Status → Prop
  | .waitf _ => True
  | .waitc _ => True
  | .blk _ => True
  | _ => False

namespace AExec

variable {P : Program} (E : AExec P)

/-- `S n` is a state of the execution. -/
def InRange (n : Nat) : Prop := ∀ m, E.len = some m → n ≤ m

/-- Maximal (§3.2): infinite, or its last state has no transition but inputs from the
environment (a halted or a waiting execution). -/
def Maximal : Prop :=
  ∀ L, E.len = some L → ∀ ℓ j S', TStep P (E.S L) ℓ j S' → ∃ c v, ℓ = .inp c v

/-- Clause (ii) of §3.7, strong fairness for waking, on an infinite execution: no identity
stays suspended from some point on with R-WAKE enabled infinitely often and no later step
of its own (a suspended task's only steps are R-WAKE). -/
def FairWake : Prop :=
  E.len = none → ∀ i k,
    (∀ n, k ≤ n → ∃ t, (E.S n).T i = some t ∧ t.st.Suspended) →
    (∀ m, ∃ n, m ≤ n ∧ k ≤ n ∧ ∃ S', TStep P (E.S n) .tau i S') →
    ∃ n, k ≤ n ∧ E.a n = i

end AExec

/-! ### Resolution is stable -/

/-- A rule that rewrites one task changes `Φ` only by R-NEWF (at an unallocated name) and
R-BIND (at an unresolved future). -/
theorem LStep.store_cases {P : Program} {others : Name → Prop} {Φ : FStore} {M : MBoxes}
    {t : Task} {ℓ : Label} {Φ' : FStore} {M' : MBoxes} {t' : Task}
    (h : LStep P others Φ M t ℓ Φ' M' t') :
    Φ' = Φ ∨ (∃ φ, Φ φ = none ∧ Φ' = setAt Φ φ (some .unbound)) ∨
      (∃ φ v, Φ φ = some .unbound ∧ Φ' = setAt Φ φ (some (.val v))) := by
  cases h
  case newf hu _ => exact Or.inr (Or.inl ⟨_, hu.1, rfl⟩)
  case bind hφ _ => exact Or.inr (Or.inr ⟨_, _, hφ, rfl⟩)
  all_goals exact Or.inl rfl

/-- In a well-typed state, a resolved future keeps its value across a transition. -/
theorem TStep.store_stable {P : Program} {Δ : NCtx} {S S' : State} {Pis : Ident → PCtx}
    (hw : WTW P Δ S Pis) {ℓ : Label} {i : Ident} (h : TStep P S ℓ i S') {φ : Name}
    {f : FutVal} (hφ : S.Φ φ = some f) (hf : f ≠ .unbound) : S'.Φ φ = some f := by
  cases h with
  | «local» _ hl =>
    rcases hl.store_cases with heq | ⟨φ', hn, heq⟩ | ⟨φ', v, hu, heq⟩
    · dsimp only
      rw [heq]
      exact hφ
    · dsimp only
      have hne : φ ≠ φ' := fun h => by rw [h, hn] at hφ; cases hφ
      rw [heq, setAt_other _ _ hne]
      exact hφ
    · dsimp only
      have hne : φ ≠ φ' := fun h => by rw [h, hu] at hφ; cases hφ; exact hf rfl
      rw [heq, setAt_other _ _ hne]
      exact hφ
  | done _ => exact hφ
  | par _ _ _ _ => exact hφ
  | spawn _ _ => exact hφ
  | error hi _ =>
    show poison S.Φ _ _ φ = some f
    unfold poison
    split
    · rename_i hmem
      obtain ⟨⟨Γ, _, hty⟩, _, _⟩ := hw.tasks _ _ hi
      have hne := (lemma2_iii hty (.fut φ)).1 hmem
      cases hτ : Pis i (.fut φ) with
      | none => exact absurd hτ hne
      | some τ =>
        obtain ⟨φ'', h1, h2, _⟩ := (hw.own _ τ).1 ⟨_, hτ⟩
        cases h1
        rw [hφ] at h2
        cases h2
        exact absurd rfl hf
    · exact hφ

/-- A step whose actor waits on a future is an R-WAKE: afterwards the task runs. -/
theorem TStep.waitf_actor {P : Program} {S S' : State} {ℓ : Label} {i : Ident}
    (h : TStep P S ℓ i S') {Q : Proc} {φ : Name} (hi : S.T i = some ⟨Q, .waitf φ⟩) :
    S'.T i = some ⟨Q, .run⟩ := by
  cases h with
  | «local» hi' hl =>
    rw [hi] at hi'
    cases hi'
    cases hl with
    | wakeF _ _ => exact setAt_same _ _ _
  | done hi' => rw [hi] at hi'; cases hi'
  | par hi' _ _ _ => rw [hi] at hi'; cases hi'
  | spawn hi' _ => rw [hi] at hi'; cases hi'
  | error hi' hr =>
    rw [hi] at hi'
    cases hi'
    cases hr

/-! ### Well-typed along an execution -/

/-- Every state of an execution from a well-typed state is well-typed (Theorem 1). -/
theorem AExec.wtc {P : Program} (hP : P.Ok) (hD : P.D.DataWF) (hE : P.D.ExtClosed)
    (hV : VariantsClosed P) (E : AExec P) {Δ : NCtx} (h0 : WTC P Δ (E.S 0)) :
    ∀ n, E.InRange n → ∃ Δ', WTC P Δ' (E.S n) := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨Δ, h0⟩
  | succ n ih =>
    intro hr
    obtain ⟨Δ₁, h₁⟩ := ih (fun m hm => Nat.le_of_succ_le (hr m hm))
    have hs := E.step n (fun m hm => hr m hm)
    rcases theorem1_closed hP hD hE hV h₁ (Step.task hs) with ⟨h, _⟩ | ⟨S', Δ', hS, _, hw⟩
    · cases h
    · cases hS
      exact ⟨Δ', hw⟩

/-! ### Theorem 3(c) -/

/-- **Theorem 3(c).** In a fair maximal execution from a well-typed state, if the task `i`
is in status `waitf(φ)` in every state from `k` on, then in every such state `φ` is
unresolved and has exactly one owner, a task of that state. -/
theorem theorem3_c {P : Program} (hP : P.Ok) (hD : P.D.DataWF) (hE : P.D.ExtClosed)
    (hV : VariantsClosed P) (E : AExec P) {Δ : NCtx} (h0 : WTC P Δ (E.S 0))
    (hmax : E.Maximal) (hfair : E.FairWake) {i : Ident} {k : Nat} {φ : Name}
    (hstay : ∀ n, k ≤ n → E.InRange n → ∃ Q, (E.S n).T i = some ⟨Q, .waitf φ⟩) :
    ∀ n, k ≤ n → E.InRange n → (E.S n).Φ φ = some .unbound ∧
      ∃ (Pis : Ident → PCtx) (j : Ident) (τ : Ty), (E.S n).T j ≠ none ∧
        Pis j (.fut φ) = some τ ∧ ∀ j', Pis j' (.fut φ) ≠ none → j' = j := by
  have hwt := AExec.wtc hP hD hE hV E h0
  -- In every state from `k` on, `φ` is allocated: the waiter's head is `wait φ(x)`.
  have halloc : ∀ n, k ≤ n → E.InRange n → ∃ f, (E.S n).Φ φ = some f := by
    intro n hkn hn
    obtain ⟨Q, hQ⟩ := hstay n hkn hn
    obtain ⟨Δ', Pis, hw, _⟩ := hwt n hn
    obtain ⟨⟨Γ, hU, hty⟩, hcoh, _⟩ := hw.tasks i _ hQ
    obtain ⟨x, Q', rfl⟩ := hcoh
    generalize Pis i = Pi at hty
    cases hty with
    | wait hk hgk _ _ _ =>
      obtain ⟨φ', f, hφ', hf⟩ := hw.fut_pos hP hU hk hgk
      cases hφ'
      exact ⟨f, hf⟩
  -- Once resolved, resolved for good.
  have hstable : ∀ n f, E.InRange n → (E.S n).Φ φ = some f → f ≠ .unbound →
      ∀ d, E.InRange (n + d) → (E.S (n + d)).Φ φ = some f := by
    intro n f _ hf hne d
    induction d with
    | zero => exact fun _ => hf
    | succ d ih =>
      intro hr
      have hr' : E.InRange (n + d) := fun m hm => Nat.le_of_succ_le (hr m hm)
      obtain ⟨Δ', Pis, hw, _⟩ := hwt _ hr'
      exact TStep.store_stable hw (E.step (n + d) (fun m hm => hr m hm)) (ih hr') hne
  intro n hkn hn
  have hunb : (E.S n).Φ φ = some .unbound := by
    obtain ⟨f, hf⟩ := halloc n hkn hn
    by_cases hfu : f = .unbound
    · rw [hf, hfu]
    exfalso
    -- R-WAKE is enabled for `i` in every later state
    have hwake : ∀ d, E.InRange (n + d) → ∃ S', TStep P (E.S (n + d)) .tau i S' := by
      intro d hr
      obtain ⟨Q, hQ⟩ := hstay (n + d) (Nat.le_trans hkn (Nat.le_add_right _ _)) hr
      exact ⟨_, TStep.local hQ (LStep.wakeF (hstable n f hn hf hfu d hr) hfu)⟩
    cases hlen : E.len with
    | none =>
      have hinf : ∀ m, E.InRange m := fun m L hL => by rw [hlen] at hL; cases hL
      obtain ⟨m, hkm, ham⟩ := hfair hlen i k
        (fun m hkm => by
          obtain ⟨Q, hQ⟩ := hstay m hkm (hinf m)
          exact ⟨_, hQ, trivial⟩)
        (fun m => ⟨n + m, by omega, by omega, hwake m (hinf _)⟩)
      obtain ⟨Q, hQ⟩ := hstay m hkm (hinf m)
      have hs := E.step m (fun L hL => by rw [hlen] at hL; cases hL)
      rw [ham] at hs
      have hrun := TStep.waitf_actor hs hQ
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
  obtain ⟨Δ', Pis, hw, _⟩ := hwt n hn
  obtain ⟨j, τ, hT, hown, huniq⟩ := theorem3_b hw hunb
  exact ⟨Pis, j, τ, hT, hown, huniq⟩

end StreamLog
