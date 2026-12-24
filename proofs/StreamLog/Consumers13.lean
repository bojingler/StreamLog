/-
StreamLog v0.13.12, §4.3: **Theorem 5(d) and (e) for the rules of v0.13**, for every program.

`Consumers.lean` has the two parts for the rules of v0.12. The query forms have the same rules
in v0.13 (§3.5); what is new is around them: a step is followed by settling (§3.1), a failure in
a group is caught by it, and a doomed task is killed whatever it does (§3.3).

* `SearchStep13`: a rule of v0.13 that takes a task from search status to search status.
  `searchStep13_eq`: the relation is that of `Consumers.lean`, so the simulation of the
  reference traversal carries over.
* `theorem5_d_first_yields`, `theorem5_d_first_diverges`, `theorem5_d_all_diverges`: the YES rule
  and divergence, which `Consumers.lean` leaves to its text.
* **(e)** `theorem5_e_local13`, `theorem5_e_raises13`: what a searching task does depends on
  nothing but itself. `theorem5_e_13`: so does its step in a state, up to settling, except that a
  doomed task is killed instead (R-KILL). `theorem5_e_13_run`: under every interleaving with the
  other tasks, the search of a task passes through the configurations that its own search steps
  give, until a step of its own ends it.
-/
import StreamLog.Consumers
import StreamLog.Track13

namespace StreamLog

section Consumers13

variable {P : Program}

/-! ### Theorem 5(e): what a searching task does -/

/-- **Theorem 5(e), the task, v0.13.** A rule that rewrites a task in search status is a `τ` step
that leaves `Φ` and `M` as they are, and it applies with the same result in every state. -/
theorem theorem5_e_local13 {S : State13} {others : Name → Prop} {Φ' : FStore}
    {M' : Name → Option MBox} {H : Proc} {Ξ : Stack} {A : List Term} {ℓ : Label13} {t' : Task}
    (h : LStep13 P S others ⟨H, .srch Ξ A⟩ ℓ Φ' M' t') :
    ℓ = .tau ∧ Φ' = S.Φ ∧ M' = S.M ∧
      ∀ (S₂ : State13) others₂, LStep13 P S₂ others₂ ⟨H, .srch Ξ A⟩ .tau S₂.Φ S₂.M t' := by
  cases h with
  | search hq hs => exact ⟨rfl, rfl, rfl, fun _ _ => .search hq hs⟩
  | onceYes hθ => exact ⟨rfl, rfl, rfl, fun _ _ => .onceYes hθ⟩
  | ifYes hθ => exact ⟨rfl, rfl, rfl, fun _ _ => .ifYes hθ⟩
  | ifNo => exact ⟨rfl, rfl, rfl, fun _ _ => .ifNo⟩
  | allAns hη => exact ⟨rfl, rfl, rfl, fun _ _ => .allAns hη⟩
  | allDone hs hθ => exact ⟨rfl, rfl, rfl, fun _ _ => .allDone hs hθ⟩

/-- **Theorem 5(e), the decision to fail, v0.13.** A task in search status raises only `fail`,
only on the empty stack, and whatever the state is. -/
theorem theorem5_e_raises13 {S : State13} {H : Proc} {Ξ : Stack} {A : List Term} {e : Err}
    (h : Raises13 P S ⟨H, .srch Ξ A⟩ e) :
    e = .fail ∧ Ξ = [] ∧ ∀ S₂ : State13, Raises13 P S₂ ⟨H, .srch Ξ A⟩ .fail := by
  cases h with
  | onceNo => exact ⟨rfl, rfl, fun _ => .onceNo⟩
  | allFail hs hn => exact ⟨rfl, rfl, fun _ => .allFail hs hn⟩

/-- **Theorem 5(e), v0.13, one step.** A step of a task in search status is one of these:

* the task is not doomed, and the step is a `τ` step that rewrites the task to some `t'` and
  settles; the task has the same step in every state in which it is the same and not doomed;
* the task is not doomed, its stack is empty, and it fails with `fail`; it can fail in the same
  way in every such state;
* the task is doomed, and the step is R-KILL. -/
theorem theorem5_e_13 {S S' : State13} {ℓ : Label13} {i : Ident} {H : Proc} {Ξ : Stack}
    {A : List Term} (hi : S.T i = some ⟨H, .srch Ξ A⟩) (hs : TStep13 P S ℓ i S') :
    (¬ Doomed S i ∧ ∃ t', ℓ = .tau ∧ S' = settle { S with T := setAt S.T i (some t') } ∧
      ∀ S₂ : State13, S₂.T i = some ⟨H, .srch Ξ A⟩ → ¬ Doomed S₂ i →
        TStep13 P S₂ .tau i (settle { S₂ with T := setAt S₂.T i (some t') })) ∨
    (¬ Doomed S i ∧ Ξ = [] ∧ (ℓ = .err .fail ∨ ℓ = .caught .fail) ∧ S'.T i = none ∧
      ∀ S₂ : State13, S₂.T i = some ⟨H, .srch Ξ A⟩ → ¬ Doomed S₂ i →
        ∃ ℓ₂ S₃, (ℓ₂ = .err .fail ∨ ℓ₂ = .caught .fail) ∧ TStep13 P S₂ ℓ₂ i S₃ ∧
          S₃.T i = none) ∨
    (Doomed S i ∧ ℓ = .tau ∧ S'.T i = none) := by
  have fails : ∀ S₂ : State13, S₂.T i = some ⟨H, .srch Ξ A⟩ → ¬ Doomed S₂ i →
      Raises13 P S₂ ⟨H, .srch Ξ A⟩ .fail →
      ∃ ℓ₂ S₃, (ℓ₂ = .err .fail ∨ ℓ₂ = .caught .fail) ∧ TStep13 P S₂ ℓ₂ i S₃ ∧
        S₃.T i = none := by
    intro S₂ h₂ hd₂ hr
    cases hg : S₂.grp i with
    | none => exact ⟨_, _, .inl rfl, ⟨_, .error h₂ hd₂ hr hg, rfl⟩, setAt_same _ _ _⟩
    | some g => exact ⟨_, _, .inr rfl, ⟨_, .caught h₂ hd₂ hr hg, rfl⟩, setAt_same _ _ _⟩
  obtain ⟨S'', hr, rfl⟩ := hs
  cases hr with
  | «local» ht hd hl =>
    rw [hi] at ht
    cases ht
    obtain ⟨rfl, rfl, rfl, hall⟩ := theorem5_e_local13 hl
    exact .inl ⟨hd, _, rfl, rfl, fun S₂ h₂ hd₂ => ⟨_, .local h₂ hd₂ (hall S₂ _), rfl⟩⟩
  | done ht _ => rw [hi] at ht; cases ht
  | par ht _ _ _ _ => rw [hi] at ht; cases ht
  | spawn ht _ _ => rw [hi] at ht; cases ht
  | group ht _ _ _ => rw [hi] at ht; cases ht
  | error ht hd hr _ =>
    rw [hi] at ht
    cases ht
    obtain ⟨rfl, rfl, hall⟩ := theorem5_e_raises13 hr
    exact .inr (.inl ⟨hd, rfl, .inl rfl, setAt_same _ _ _,
      fun S₂ h₂ hd₂ => fails S₂ h₂ hd₂ (hall S₂)⟩)
  | caught ht hd hr _ =>
    rw [hi] at ht
    cases ht
    obtain ⟨rfl, rfl, hall⟩ := theorem5_e_raises13 hr
    exact .inr (.inl ⟨hd, rfl, .inr rfl, setAt_same _ _ _,
      fun S₂ h₂ hd₂ => fails S₂ h₂ hd₂ (hall S₂)⟩)
  | wakeDoomed ht hs _ =>
    rw [hi] at ht
    cases ht
    rcases hs with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | kill _ _ hd => exact .inr (.inr ⟨hd, rfl, setAt_same _ _ _⟩)

/-! ### The search steps of v0.13 -/

/-- A search step of the task with process `H`: a rule of v0.13 that takes it from search status
to search status (R-SEARCH, R-ALL-ANS). By 5(e) the state does not matter. -/
def SearchStep13 (P : Program) (H : Proc) (c c' : Stack × List Term) : Prop :=
  ∃ (S : State13) (others : Name → Prop),
    LStep13 P S others ⟨H, .srch c.1 c.2⟩ .tau S.Φ S.M ⟨H, .srch c'.1 c'.2⟩

/-- **The search steps of v0.13 are those of v0.12.** -/
theorem searchStep13_eq (P : Program) (H : Proc) : SearchStep13 P H = SearchStep P H := by
  funext c c'
  obtain ⟨Ξ, A⟩ := c
  obtain ⟨Ξ', A'⟩ := c'
  refine propext ⟨?_, ?_⟩
  · rintro ⟨S, others, hl⟩
    have key : ∀ {ℓ Φ' M' t t'}, LStep13 P S others t ℓ Φ' M' t' → t = ⟨H, .srch Ξ A⟩ →
        t' = ⟨H, .srch Ξ' A'⟩ → SearchStep P H (Ξ, A) (Ξ', A') := by
      intro ℓ Φ' M' t t' hl ht ht'
      cases hl
      case search hq hs =>
        cases ht; cases ht'
        exact ⟨fun _ => False, fun _ => none, fun _ => none, .search hq hs⟩
      case allAns hη =>
        cases ht; cases ht'
        exact ⟨fun _ => False, fun _ => none, fun _ => none, .allAns hη⟩
      all_goals first
        | (cases ht; done)
        | (cases ht'; done)
        | (cases ht; cases ht')
    exact key hl rfl rfl
  · rintro ⟨others, Φ, M, hl⟩
    have key : ∀ {ℓ Φ' M' t t'}, LStep P others Φ M t ℓ Φ' M' t' → t = ⟨H, .srch Ξ A⟩ →
        t' = ⟨H, .srch Ξ' A'⟩ → SearchStep13 P H (Ξ, A) (Ξ', A') := by
      intro ℓ Φ' M' t t' hl ht ht'
      let S : State13 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩
      cases hl
      case search hq hs => cases ht; cases ht'; exact ⟨S, fun _ => False, .search hq hs⟩
      case allAns hη => cases ht; cases ht'; exact ⟨S, fun _ => False, .allAns hη⟩
      all_goals first
        | (cases ht; done)
        | (cases ht'; done)
        | (cases ht; cases ht')
    exact key hl rfl rfl

/-- **Theorem 5(e), v0.13, a run.** Let a task be in search status, and let any steps follow, of
this task and of others, each followed by settling. Then the task is still in its search, at a
configuration that its own search steps reach; or its search went through such configurations up
to a step of its own that ended it (a decision, or R-KILL). -/
theorem theorem5_e_13_run {S S' : State13} {i : Ident} {H : Proc} {Ξ : Stack} {A : List Term}
    (hi : S.T i = some ⟨H, .srch Ξ A⟩)
    (hs : Star (fun S₁ S₂ => ∃ ℓ j, TStep13 P S₁ ℓ j S₂) S S') :
    (∃ Ξ' A', S'.T i = some ⟨H, .srch Ξ' A'⟩ ∧ Star (SearchStep13 P H) (Ξ, A) (Ξ', A')) ∨
    ∃ S₁ ℓ S₂ Ξ₁ A₁, Star (fun S₁ S₂ => ∃ ℓ j, TStep13 P S₁ ℓ j S₂) S S₁ ∧
      S₁.T i = some ⟨H, .srch Ξ₁ A₁⟩ ∧ Star (SearchStep13 P H) (Ξ, A) (Ξ₁, A₁) ∧
      TStep13 P S₁ ℓ i S₂ ∧ (¬ ∃ Ξ₂ A₂, S₂.T i = some ⟨H, .srch Ξ₂ A₂⟩) ∧
      Star (fun S₁ S₂ => ∃ ℓ j, TStep13 P S₁ ℓ j S₂) S₂ S' := by
  induction hs with
  | refl => exact .inl ⟨Ξ, A, hi, .refl⟩
  | @tail S₁ S₂ h₁ h₂ ih =>
    rcases ih with ⟨Ξ₁, A₁, hT, hst⟩ | ⟨Sa, ℓ, Sb, Ξ₁, A₁, a, b, c, d, e, f⟩
    · obtain ⟨ℓ, j, hstep⟩ := h₂
      by_cases hj : j = i
      · subst hj
        by_cases hex : ∃ Ξ₂ A₂, S₂.T j = some ⟨H, .srch Ξ₂ A₂⟩
        · obtain ⟨Ξ₂, A₂, hT₂⟩ := hex
          refine .inl ⟨Ξ₂, A₂, hT₂, hst.tail ?_⟩
          obtain ⟨S'', hr, rfl⟩ := hstep
          have hT₂' : S''.T j = some ⟨H, .srch Ξ₂ A₂⟩ := hT₂
          cases hr with
          | «local» ht hd hl =>
            rw [hT] at ht
            cases ht
            obtain ⟨rfl, rfl, rfl, _⟩ := theorem5_e_local13 hl
            have e := (setAt_same S₁.T j _).symm.trans hT₂'
            cases e
            exact ⟨S₁, _, hl⟩
          | done ht _ => rw [hT] at ht; cases ht
          | par ht _ _ _ _ => rw [hT] at ht; cases ht
          | spawn ht _ _ => rw [hT] at ht; cases ht
          | group ht _ _ _ => rw [hT] at ht; cases ht
          | error _ _ _ _ =>
            have e := (setAt_same S₁.T j _).symm.trans hT₂'; cases e
          | caught _ _ _ _ =>
            have e := (setAt_same S₁.T j _).symm.trans hT₂'; cases e
          | wakeDoomed ht hs _ =>
            rw [hT] at ht
            cases ht
            rcases hs with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          | kill _ _ _ =>
            have e := (setAt_same S₁.T j _).symm.trans hT₂'; cases e
        · exact .inr ⟨S₁, ℓ, S₂, Ξ₁, A₁, h₁, hT, hst, hstep, hex, .refl⟩
      · exact .inl ⟨Ξ₁, A₁, hstep.other_unchanged hT hj, hst⟩
    · exact .inr ⟨Sa, ℓ, Sb, Ξ₁, A₁, a, b, c, d, e, f.tail h₂⟩

/-! ### Theorem 5(d): the YES rule and divergence -/

/-- R-SEARCH as a search step. -/
theorem SearchStep.of_step {H : Proc} {p : PredSym} {ū : List Term} {ot : Option Term}
    {Ξ Ξ' : Stack} {A : List Term} (hq : QForm H p ū ot) (hs : SStep P Ξ Ξ') :
    SearchStep P H (Ξ, A) (Ξ', A) :=
  ⟨fun _ => False, fun _ => none, fun _ => none, .search hq hs⟩

/-- R-ALL-ANS as a search step. -/
theorem SearchStep.of_yield {d t : Term} {p : PredSym} {ū r : List Term} {Q : Proc} {Ξ : Stack}
    {A : List Term} {η : Subst} (hη : IsMgu η ū r) :
    SearchStep P (.act (.all .dfs d t p ū) Q) ((r, .nil) :: Ξ, A) (Ξ, A ++ [t.subst η]) :=
  ⟨fun _ => False, fun _ => none, fun _ => none, .allAns hη⟩

/-- **Theorem 5(d) for `once` and `if`, the first answer.** The task comes to an answer on top of
its stack, where R-ONCE-YES / R-IF-YES take the unifier `θ`, iff the traversal comes to a
configuration without answers from which it yields `θ`, its first answer. -/
theorem theorem5_d_first_yields {H : Proc} {p : PredSym} {ū : List Term}
    (hH : (∃ Q, H = .act (.once p ū) Q) ∨ ∃ Q₁ Q₂, H = .ite p ū Q₁ Q₂) {Ξ : Stack} {θ : Subst} :
    (∃ r A, Star (SearchStep P H) ([rootBranch p ū], []) ((r, .nil) :: Ξ, A) ∧ IsMgu θ ū r) ↔
      ∃ Ξ₀, Trav P p ū (Ξ₀, []) ∧ DStep P ū (Ξ₀, []) (Ξ, [θ]) := by
  constructor
  · rintro ⟨r, A, hs, hθ⟩
    obtain ⟨_, ht⟩ := (theorem5_d_first hH).1 hs
    exact ⟨_, ht, .yield (Y := []) hθ⟩
  · rintro ⟨Ξ₀, ht, hd⟩
    generalize hc : ((Ξ, [θ]) : IterCfg) = c at hd
    cases hd with
    | step _ => simp at hc
    | yield hη =>
      simp only [List.nil_append, Prod.mk.injEq, List.cons.injEq, and_true] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨_, [], (theorem5_d_first hH).2 ⟨rfl, ht⟩, hη⟩

/-- A traversal that has yielded an answer has a first one. -/
theorem Trav.first {p : PredSym} {ū : List Term} {c : IterCfg} (h : Trav P p ū c)
    (hc : c.2 ≠ []) : ∃ Ξ₀ Ξ θ, Trav P p ū (Ξ₀, []) ∧ DStep P ū (Ξ₀, []) (Ξ, [θ]) := by
  induction h with
  | refl => exact absurd rfl hc
  | @tail b c' hb hd ih =>
    by_cases hY : b.2 = []
    · obtain ⟨Ξ₀, Y⟩ := b
      cases hY
      cases hd with
      | step _ => exact absurd rfl hc
      | yield hη => exact ⟨_, _, _, hb, .yield (Y := []) hη⟩
    · exact ih hY

variable {cls : Sym → List (List Var × Goal)} {Δ : NCtx} {τs : List Ty}

/-- A configuration of the traversal of a query that is not `([], Y)` has a next one. -/
theorem Trav.next {p : PredSym} {ū : List Term} (h : TreeOk P cls Δ ū τs (rootBranch p ū))
    {c : IterCfg} (ht : Trav P p ū c) (hc : c.1 ≠ []) : ∃ c', DStep P ū c c' := by
  obtain ⟨Ξ, Y⟩ := c
  cases Ξ with
  | nil => exact absurd rfl hc
  | cons b Ξ =>
    obtain ⟨L, hL, hnodes, _⟩ := lemma8_I2 h ht
    cases L with
    | nil => cases hL
    | cons e L =>
      obtain ⟨he, -⟩ := List.cons.inj hL
      have hn := hnodes e List.mem_cons_self
      rw [he] at hn
      obtain ⟨r, G⟩ := b
      by_cases hG : G = .nil
      · subst hG
        obtain ⟨η, hη⟩ := answer_exists h hn
        exact ⟨_, .yield hη⟩
      · obtain ⟨Ξ', hs⟩ := lemma5_b_progress' (variantsExist_of_clauses h.variants) h.ok.aggTyped Ξ
          (lemma5_c' h.ok h.root hn) hG
        exact ⟨_, .step hs⟩

/-- **Theorem 5(d) for `all`, divergence.** If the tree is infinite, every configuration that the
search of `all(t : p(ū))` reaches has a next search step, and none has the empty stack. -/
theorem theorem5_d_all_diverges {d t : Term} {p : PredSym} {ū : List Term} {Q : Proc}
    (h : TreeOk P cls Δ ū τs (rootBranch p ū)) (hinf : ¬ FiniteAt P (rootBranch p ū) [])
    {c : Stack × List Term}
    (hc : Star (SearchStep P (.act (.all .dfs d t p ū) Q)) ([rootBranch p ū], []) c) :
    c.1 ≠ [] ∧ ∃ c', SearchStep P (.act (.all .dfs d t p ū) Q) c c' := by
  obtain ⟨Ξ, A⟩ := c
  obtain ⟨Y, ht, rfl⟩ := theorem5_d_all.1 hc
  have hne : Ξ ≠ [] := by rintro rfl; exact lemma8_infinite_root h hinf ht
  refine ⟨hne, ?_⟩
  obtain ⟨c', hd⟩ := Trav.next h ht hne
  cases hd with
  | step hs => exact ⟨_, SearchStep.of_step .all hs⟩
  | yield hη => exact ⟨_, SearchStep.of_yield hη⟩

/-- **Theorem 5(d) for `once` and `if`, divergence.** The search of the task goes on for ever (it
comes neither to an answer on top nor to the empty stack) iff the traversal is infinite and
yields nothing. -/
theorem theorem5_d_first_diverges {H : Proc} {p : PredSym} {ū : List Term}
    (hH : (∃ Q, H = .act (.once p ū) Q) ∨ ∃ Q₁ Q₂, H = .ite p ū Q₁ Q₂)
    (h : TreeOk P cls Δ ū τs (rootBranch p ū)) :
    (∀ c, Star (SearchStep P H) ([rootBranch p ū], []) c →
        c.1 ≠ [] ∧ (∀ r Ξ, c.1 ≠ (r, .nil) :: Ξ) ∧ ∃ c', SearchStep P H c c') ↔
      ¬ FiniteAt P (rootBranch p ū) [] ∧ ∀ c, Trav P p ū c → c.2 = [] := by
  constructor
  · intro hdiv
    have hno : ∀ c, Trav P p ū c → c.2 = [] := by
      intro c ht
      refine Classical.byContradiction fun hne => ?_
      obtain ⟨Ξ₀, Ξ, θ, ht₀, hd⟩ := ht.first hne
      obtain ⟨r, A, hs, _⟩ := (theorem5_d_first_yields hH).2 ⟨Ξ₀, ht₀, hd⟩
      exact (hdiv _ hs).2.1 r Ξ rfl
    refine ⟨fun hfin => ?_, hno⟩
    obtain ⟨A', ht, _⟩ := lemma8_finite_root h hfin
    have hY : A'.map Prod.snd = [] := hno _ ht
    rw [hY] at ht
    exact (hdiv _ ((theorem5_d_first hH).2 ⟨rfl, ht⟩)).1 rfl
  · rintro ⟨hinf, hno⟩ ⟨Ξ, A⟩ hs
    obtain ⟨rfl, ht⟩ := (theorem5_d_first hH).1 hs
    have hne : Ξ ≠ [] := by rintro rfl; exact lemma8_infinite_root h hinf ht
    have hna : ∀ r Ξ', Ξ ≠ (r, .nil) :: Ξ' := by
      rintro r Ξ' rfl
      obtain ⟨L, hL, hnodes, _⟩ := lemma8_I2 h ht
      cases L with
      | nil => cases hL
      | cons e L =>
        obtain ⟨he, -⟩ := List.cons.inj hL
        have hn := hnodes e List.mem_cons_self
        rw [he] at hn
        obtain ⟨η, hη⟩ := answer_exists h hn
        have := hno _ (ht.tail (.yield hη))
        simp at this
    refine ⟨hne, hna, ?_⟩
    obtain ⟨c', hd⟩ := Trav.next h ht hne
    have hq : ∃ ot, QForm H p ū ot := by
      rcases hH with ⟨Q, rfl⟩ | ⟨Q₁, Q₂, rfl⟩
      · exact ⟨_, .once⟩
      · exact ⟨_, .ite⟩
    obtain ⟨ot, hq⟩ := hq
    cases hd with
    | step hs => exact ⟨_, SearchStep.of_step hq hs⟩
    | yield hη => exact absurd rfl (hna _ _)

end Consumers13

end StreamLog
