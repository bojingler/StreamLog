/-
Theorem 5(d) and (e) (§4.3): the query forms consume the reference traversal, and a
search is independent of the scheduling.

* **(e) Scheduling independence.** Every rule that rewrites a task in search status is a
  `τ` step that leaves `Φ` and `M` as they are and applies with the same result whatever the
  other tasks, `Φ` and `M` are (`theorem5_e_local`); so is the decision R-ONCE-NO /
  R-ALL-FAIL (`theorem5_e_raises`). A step of another task never changes the searching
  task (`TStep.other_unchanged`), and a step of the searching task in one state is a step
  of it in every state where it is the same task, with the same effect
  (`theorem5_e`). So under every interleaving the search of a task passes through the same
  configurations.
* **(d) Consumers.** A search step of a task (`SearchStep`: an `LStep` from search status to
  search status) is a step of the traversal. For `all(t : p(ū))`, R-SEARCH is D-STEP and
  R-ALL-ANS is D-YIELD followed by the projection `η ↦ tη`: the search configurations of the
  task are exactly the configurations `(Ξ, Y)` of the traversal with `A = Y·t`
  (`theorem5_d_all`); so the task reaches the empty stack, where R-ALL-DONE or R-ALL-FAIL
  fires, iff the tree is finite (`theorem5_d_all_exhausted`), and then
  `A = { tη | η ∈ Ans(p(ū)) }` (`theorem5_d_all_set`). For `once` and `if` the search
  configurations are those of the traversal before its first yield (`theorem5_d_first`): at
  an answer on top, R-ONCE-YES / R-IF-YES take the mgu that D-YIELD would yield, the first
  answer; the empty stack, where R-ONCE-NO / R-IF-NO fire, is reached iff the tree is finite
  and has no success leaf (`theorem5_d_no`).
-/
import StreamLog.Traverse

namespace StreamLog

section Consumers

variable {P : Program}

/-! ### Theorem 5(e), scheduling independence -/

/-- **Theorem 5(e), the task.** A rule that rewrites a task in search status is a `τ` step
that leaves `Φ` and `M` as they are, and it applies with the same result in any
surroundings: neither the other tasks' binders nor `Φ` nor `M` are read. -/
theorem theorem5_e_local {others : Name → Prop} {Φ Φ' : FStore} {M M' : MBoxes} {H : Proc}
    {Ξ : Stack} {A : List Term} {ℓ : Label} {t' : Task}
    (h : LStep P others Φ M ⟨H, .srch Ξ A⟩ ℓ Φ' M' t') :
    ℓ = .tau ∧ Φ' = Φ ∧ M' = M ∧
      ∀ others₂ Φ₂ M₂, LStep P others₂ Φ₂ M₂ ⟨H, .srch Ξ A⟩ .tau Φ₂ M₂ t' := by
  cases h with
  | search hq hs => exact ⟨rfl, rfl, rfl, fun _ _ _ => .search hq hs⟩
  | onceYes hθ => exact ⟨rfl, rfl, rfl, fun _ _ _ => .onceYes hθ⟩
  | ifYes hθ => exact ⟨rfl, rfl, rfl, fun _ _ _ => .ifYes hθ⟩
  | ifNo => exact ⟨rfl, rfl, rfl, fun _ _ _ => .ifNo⟩
  | allAns hη => exact ⟨rfl, rfl, rfl, fun _ _ _ => .allAns hη⟩
  | allDone hs hθ => exact ⟨rfl, rfl, rfl, fun _ _ _ => .allDone hs hθ⟩

/-- **Theorem 5(e), the decision to fail.** A task in search status raises only `fail`, only
on the empty stack, and whatever `Φ` is. -/
theorem theorem5_e_raises {Φ : FStore} {H : Proc} {Ξ : Stack} {A : List Term} {e : Err}
    (h : Raises P Φ ⟨H, .srch Ξ A⟩ e) :
    e = .fail ∧ Ξ = [] ∧ ∀ Φ₂, Raises P Φ₂ ⟨H, .srch Ξ A⟩ e := by
  cases h with
  | onceNo => exact ⟨rfl, rfl, fun _ => .onceNo⟩
  | allFail hs hn => exact ⟨rfl, rfl, fun _ => .allFail hs hn⟩

/-- A step of another task leaves a task as it is. -/
theorem TStep.other_unchanged {S S' : State} {ℓ : Label} {i a : Ident} {t : Task}
    (hi : S.T i = some t) (hs : TStep P S ℓ a S') (ha : a ≠ i) : S'.T i = some t := by
  have hia : i ≠ a := fun e => ha e.symm
  have hne : ∀ j, S.T j = none → i ≠ j := fun j hj e => by
    subst e
    rw [hi] at hj
    cases hj
  cases hs with
  | «local» _ _ => simp [setAt, hia, hi]
  | done _ => simp [setAt, hia, hi]
  | par _ hj hk _ => simp [setAt, hia, hne _ hj, hne _ hk, hi]
  | spawn _ hj => simp [setAt, hia, hne _ hj, hi]
  | error _ _ => simp [setAt, hia, hi]

/-- **Theorem 5(e).** A step of a task in search status is a `τ` step that changes only that
task, or the decision to fail on the empty stack; and it is a step of the task, with the same
effect, in every state in which the task is the same. -/
theorem theorem5_e {S S' : State} {ℓ : Label} {i : Ident} {H : Proc} {Ξ : Stack}
    {A : List Term} (hi : S.T i = some ⟨H, .srch Ξ A⟩) (hs : TStep P S ℓ i S') :
    (∃ t', ℓ = .tau ∧ S' = ⟨S.Φ, S.M, setAt S.T i (some t')⟩ ∧
      ∀ S₂ : State, S₂.T i = some ⟨H, .srch Ξ A⟩ →
        TStep P S₂ .tau i ⟨S₂.Φ, S₂.M, setAt S₂.T i (some t')⟩) ∨
    (ℓ = .err .fail ∧ Ξ = [] ∧ S' = ⟨poison S.Φ H .fail, S.M, setAt S.T i none⟩ ∧
      ∀ S₂ : State, S₂.T i = some ⟨H, .srch Ξ A⟩ →
        TStep P S₂ (.err .fail) i ⟨poison S₂.Φ H .fail, S₂.M, setAt S₂.T i none⟩) := by
  cases hs with
  | «local» ht hl =>
    rw [hi] at ht
    cases ht
    obtain ⟨rfl, rfl, rfl, hall⟩ := theorem5_e_local hl
    exact Or.inl ⟨_, rfl, rfl, fun S₂ h₂ => TStep.local h₂ (hall _ _ _)⟩
  | done ht => rw [hi] at ht; cases ht
  | par ht _ _ _ => rw [hi] at ht; cases ht
  | spawn ht _ => rw [hi] at ht; cases ht
  | error ht hr =>
    rw [hi] at ht
    cases ht
    obtain ⟨rfl, rfl, hall⟩ := theorem5_e_raises hr
    exact Or.inr ⟨rfl, rfl, rfl, fun S₂ h₂ => TStep.error h₂ (hall _)⟩

/-! ### Theorem 5(d), the consumers -/

/-- A search step of the task with process `H`: a rule that takes it from search status to
search status (R-SEARCH, R-ALL-ANS). By 5(e) the surroundings do not matter. -/
def SearchStep (P : Program) (H : Proc) (c c' : Stack × List Term) : Prop :=
  ∃ (others : Name → Prop) (Φ : FStore) (M : MBoxes),
    LStep P others Φ M ⟨H, .srch c.1 c.2⟩ .tau Φ M ⟨H, .srch c'.1 c'.2⟩

/-- Some surroundings, for steps that do not read them. -/
private def noΦ : FStore := fun _ => none
private def noM : MBoxes := fun _ => none

/-- A search step of `all(t : p(ū))` is R-SEARCH or R-ALL-ANS. -/
theorem SearchStep.all_inv {d t : Term} {p : PredSym} {ū : List Term} {Q : Proc}
    {c c' : Stack × List Term} (h : SearchStep P (.act (.all .dfs d t p ū) Q) c c') :
    (SStep P c.1 c'.1 ∧ c'.2 = c.2) ∨
      ∃ r Ξ η, c.1 = (r, .nil) :: Ξ ∧ IsMgu η ū r ∧ c'.1 = Ξ ∧ c'.2 = c.2 ++ [t.subst η] := by
  obtain ⟨Ξ, A⟩ := c
  obtain ⟨Ξ', A'⟩ := c'
  obtain ⟨_, _, _, hl⟩ := h
  dsimp only at hl
  generalize ht' : (⟨.act (.all .dfs d t p ū) Q, .srch Ξ' A'⟩ : Task) = t' at hl
  cases hl with
  | search _ hs =>
    obtain ⟨-, h₂⟩ := Task.mk.inj ht'
    cases h₂
    exact Or.inl ⟨hs, rfl⟩
  | allAns hη =>
    obtain ⟨-, h₂⟩ := Task.mk.inj ht'
    cases h₂
    exact Or.inr ⟨_, _, _, rfl, hη, rfl, rfl⟩
  | allDone _ _ =>
    obtain ⟨-, h₂⟩ := Task.mk.inj ht'
    cases h₂

/-- **Theorem 5(d) for `all`.** The search configurations of a task `all(t : p(ū))` are
exactly the configurations `(Ξ, Y)` of the reference traversal of `p(ū)`, with the answers
yielded so far projected through the template: `A = tη₁ ⋯ tηₖ` for `Y = η₁ ⋯ ηₖ`. R-SEARCH is
D-STEP; R-ALL-ANS is D-YIELD followed by the projection. -/
theorem theorem5_d_all {d t : Term} {p : PredSym} {ū : List Term} {Q : Proc} {Ξ : Stack}
    {A : List Term} :
    Star (SearchStep P (.act (.all .dfs d t p ū) Q)) ([rootBranch p ū], []) (Ξ, A) ↔
      ∃ Y, Trav P p ū (Ξ, Y) ∧ A = Y.map (fun η => t.subst η) := by
  constructor
  · have gen : ∀ c, Star (SearchStep P (.act (.all .dfs d t p ū) Q)) ([rootBranch p ū], []) c →
        ∃ Y, Trav P p ū (c.1, Y) ∧ c.2 = Y.map (fun η => t.subst η) := by
      intro c hc
      induction hc with
      | refl => exact ⟨[], Star.refl, rfl⟩
      | tail _ hd ih =>
        obtain ⟨Y, ht, hA⟩ := ih
        rcases SearchStep.all_inv hd with ⟨hs, hA'⟩ | ⟨r, Ξ₀, η, h₁, hη, h₂, h₃⟩
        · exact ⟨Y, ht.tail (DStep.step hs), by rw [hA', hA]⟩
        · refine ⟨Y ++ [η], ht.tail ?_, by rw [h₃, hA, List.map_append]; rfl⟩
          rw [h₁, h₂]
          exact DStep.yield hη
    exact gen _
  · rintro ⟨Y, ht, rfl⟩
    have gen : ∀ c, Star (DStep P ū) ([rootBranch p ū], []) c →
        Star (SearchStep P (.act (.all .dfs d t p ū) Q)) ([rootBranch p ū], [])
          (c.1, c.2.map (fun η => t.subst η)) := by
      intro c hc
      induction hc with
      | refl => exact Star.refl
      | tail _ hd ih =>
        refine ih.tail ?_
        cases hd with
        | step hs => exact ⟨fun _ => False, noΦ, noM, .search QForm.all hs⟩
        | yield hη =>
          refine ⟨fun _ => False, noΦ, noM, ?_⟩
          rw [List.map_append]
          exact .allAns hη
    exact gen _ ht

/-- **Theorem 5(d) for `all`, termination.** The task `all(t : p(ū))` reaches the empty
stack, where R-ALL-DONE or R-ALL-FAIL fires, iff the search tree is finite. -/
theorem theorem5_d_all_exhausted {cls : Sym → List (List Var × Goal)} {Δ : NCtx}
    {τs : List Ty} {d t : Term} {p : PredSym} {ū : List Term} {Q : Proc}
    (h : TreeOk P cls Δ ū τs (rootBranch p ū)) :
    (∃ A, Star (SearchStep P (.act (.all .dfs d t p ū) Q)) ([rootBranch p ū], []) ([], A)) ↔
      FiniteAt P (rootBranch p ū) [] := by
  constructor
  · rintro ⟨A, hA⟩
    obtain ⟨Y, ht, _⟩ := theorem5_d_all.1 hA
    exact Classical.byContradiction fun hinf => lemma8_infinite_root h hinf ht
  · intro hfin
    obtain ⟨A, ht, _⟩ := lemma8_finite_root h hfin
    exact ⟨_, theorem5_d_all.2 ⟨_, ht, rfl⟩⟩

/-- **Theorem 5(d) for `all`, the collected set.** On the empty stack the task has collected
`A = { tη | η ∈ Ans(p(ū)) }`: the projections of the answer substitutions of the success
leaves of the tree. -/
theorem theorem5_d_all_set {cls : Sym → List (List Var × Goal)} {Δ : NCtx}
    {τs : List Ty} {d t : Term} {p : PredSym} {ū : List Term} {Q : Proc} {A : List Term}
    (h : TreeOk P cls Δ ū τs (rootBranch p ū))
    (hA : Star (SearchStep P (.act (.all .dfs d t p ū) Q)) ([rootBranch p ū], []) ([], A)) :
    ∀ v, v ∈ A ↔ ∃ l η, AnswerAt P (rootBranch p ū) ū l η ∧ v = t.subst η := by
  obtain ⟨Y, ht, rfl⟩ := theorem5_d_all.1 hA
  obtain ⟨_, A', _, hY, hans, _, hleaves⟩ := lemma8_exhausted h ht
  intro v
  constructor
  · intro hv
    obtain ⟨η, hη, rfl⟩ := List.mem_map.1 hv
    rw [← hY] at hη
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hη
    exact ⟨e.1, e.2, hans e he, rfl⟩
  · rintro ⟨l, η, ha, rfl⟩
    have hleaf : IsLeaf P (rootBranch p ū) l := let ⟨r, hn, _⟩ := ha; ⟨r, hn⟩
    obtain ⟨e, he, hel⟩ := List.mem_map.1 ((hleaves l).2 hleaf)
    have heq := AnswerAt.unique h (hel ▸ hans e he) ha
    rw [← hY]
    exact List.mem_map.2 ⟨η, List.mem_map.2 ⟨e, he, heq⟩, rfl⟩

/-- A search step of `once p(ū)` or `if p(ū) …` is R-SEARCH: they consume one answer and
leave the search. -/
theorem SearchStep.first_inv {H : Proc} {p : PredSym} {ū : List Term}
    (hH : (∃ Q, H = .act (.once p ū) Q) ∨ ∃ Q₁ Q₂, H = .ite p ū Q₁ Q₂)
    {c c' : Stack × List Term} (h : SearchStep P H c c') : SStep P c.1 c'.1 ∧ c'.2 = c.2 := by
  obtain ⟨Ξ, A⟩ := c
  obtain ⟨Ξ', A'⟩ := c'
  obtain ⟨_, _, _, hl⟩ := h
  dsimp only at hl
  rcases hH with ⟨Q, rfl⟩ | ⟨Q₁, Q₂, rfl⟩
  · generalize ht' : (⟨.act (.once p ū) Q, .srch Ξ' A'⟩ : Task) = t' at hl
    cases hl with
    | search _ hs =>
      obtain ⟨-, h₂⟩ := Task.mk.inj ht'
      cases h₂
      exact ⟨hs, rfl⟩
    | onceYes _ =>
      obtain ⟨-, h₂⟩ := Task.mk.inj ht'
      cases h₂
  · generalize ht' : (⟨.ite p ū Q₁ Q₂, .srch Ξ' A'⟩ : Task) = t' at hl
    cases hl with
    | search _ hs =>
      obtain ⟨-, h₂⟩ := Task.mk.inj ht'
      cases h₂
      exact ⟨hs, rfl⟩
    | ifYes _ =>
      obtain ⟨-, h₂⟩ := Task.mk.inj ht'
      cases h₂
    | ifNo =>
      obtain ⟨-, h₂⟩ := Task.mk.inj ht'
      cases h₂

/-- **Theorem 5(d) for `once` and `if`.** The search configurations of the task are exactly
the configurations of the traversal before its first yield. At an answer `(r, 0)` on top the
traversal yields `mgu(ū, r)`, its first answer, and R-ONCE-YES / R-IF-YES continue with that
mgu; at the empty stack R-ONCE-NO / R-IF-NO fire. -/
theorem theorem5_d_first {H : Proc} {p : PredSym} {ū : List Term}
    (hH : (∃ Q, H = .act (.once p ū) Q) ∨ ∃ Q₁ Q₂, H = .ite p ū Q₁ Q₂)
    {Ξ : Stack} {A : List Term} :
    Star (SearchStep P H) ([rootBranch p ū], []) (Ξ, A) ↔ A = [] ∧ Trav P p ū (Ξ, []) := by
  constructor
  · have gen : ∀ c, Star (SearchStep P H) ([rootBranch p ū], []) c →
        c.2 = [] ∧ Trav P p ū (c.1, []) := by
      intro c hc
      induction hc with
      | refl => exact ⟨rfl, Star.refl⟩
      | tail _ hd ih =>
        obtain ⟨hA, ht⟩ := ih
        obtain ⟨hs, hA'⟩ := SearchStep.first_inv hH hd
        exact ⟨by rw [hA', hA], ht.tail (DStep.step hs)⟩
    exact gen _
  · rintro ⟨rfl, ht⟩
    have hq : ∃ ot, QForm H p ū ot := by
      rcases hH with ⟨Q, rfl⟩ | ⟨Q₁, Q₂, rfl⟩
      · exact ⟨_, QForm.once⟩
      · exact ⟨_, QForm.ite⟩
    obtain ⟨ot, hq⟩ := hq
    have gen : ∀ c, Star (DStep P ū) ([rootBranch p ū], []) c → c.2 = [] →
        Star (SearchStep P H) ([rootBranch p ū], []) (c.1, []) := by
      intro c hc
      induction hc with
      | refl => intro _; exact Star.refl
      | tail _ hd ih =>
        intro hc2
        cases hd with
        | step hs => exact (ih hc2).tail ⟨fun _ => False, noΦ, noM, .search hq hs⟩
        | yield _ => simp at hc2
    exact gen _ ht rfl

/-- **Theorem 5(d) for `once` and `if`, the answer `no`.** The task reaches the empty stack,
where R-ONCE-NO / R-IF-NO fire, iff the tree is finite and has no success leaf. -/
theorem theorem5_d_no {cls : Sym → List (List Var × Goal)} {Δ : NCtx} {τs : List Ty}
    {H : Proc} {p : PredSym} {ū : List Term}
    (hH : (∃ Q, H = .act (.once p ū) Q) ∨ ∃ Q₁ Q₂, H = .ite p ū Q₁ Q₂)
    (h : TreeOk P cls Δ ū τs (rootBranch p ū)) :
    (∃ A, Star (SearchStep P H) ([rootBranch p ū], []) ([], A)) ↔
      FiniteAt P (rootBranch p ū) [] ∧ ¬ ∃ l, IsLeaf P (rootBranch p ū) l := by
  constructor
  · rintro ⟨A, hA⟩
    obtain ⟨_, ht⟩ := (theorem5_d_first hH).1 hA
    obtain ⟨V, A', hV, hY, _, _, hleaves⟩ := lemma8_exhausted h ht
    refine ⟨⟨V, fun τ hτ => hV _ hτ⟩, fun ⟨l, hl⟩ => ?_⟩
    have hA' : A' = [] := List.map_eq_nil_iff.mp hY
    have := (hleaves l).2 hl
    rw [hA'] at this
    cases this
  · rintro ⟨hfin, hno⟩
    obtain ⟨A', ht, hlv⟩ := lemma8_finite_root h hfin
    have hA' : A' = [] := by
      cases A' with
      | nil => rfl
      | cons e _ =>
        exact absurd ⟨e.1, ((hlv.leaves e.1).1 (List.mem_map_of_mem List.mem_cons_self)).1⟩ hno
    rw [hA'] at ht
    exact ⟨[], (theorem5_d_first hH).2 ⟨rfl, ht⟩⟩

end Consumers

end StreamLog
