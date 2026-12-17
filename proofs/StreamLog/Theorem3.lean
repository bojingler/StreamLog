import StreamLog.Closed

/-!
# Theorem 3(a) and (b) (§4.3): single assignment and a unique owner

Both are properties of well-typed states and follow from the ownership invariant of
§4.1 alone (`WTW.own`, `WTW.disjoint`, `WTW.empty`); Theorem 1 carries them to every
reachable state (`theorem1_closed_star`). Part (a) does not presuppose the premise
`Φ(φ) = None` of R-BIND: it establishes it, which is what Theorem 2 needs.
Part (c), about fair maximal executions, is stated and proved separately.
-/

namespace StreamLog

/-- (bind) takes its capability from `Π`. -/
theorem Typed.bind_owned {D : Decls} {O : VSet} {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {w : Cap}
    {u : Term} {Q : Proc} (h : Typed D O Γ Δ Pi (.act (.bind w u) Q)) : ∃ τ, Pi w = some τ := by
  cases h with
  | bind hw _ _ _ => exact ⟨_, hw⟩

/-- Theorem 3(a), for a well-typed state: a task whose process has a bind `w := u` at its
head owns `w`, which is a concrete capability `φ!` (procedure parameters were substituted
by R-PROC), and `Φ(φ) = None`. -/
theorem theorem3_a {P : Program} {Δ : NCtx} {S : State} {Pis : Ident → PCtx}
    (hw : WTW P Δ S Pis) {i : Ident} {t : Task} (hi : S.T i = some t)
    {w : Cap} {u : Term} {Q : Proc} (hhead : t.proc = .act (.bind w u) Q) :
    ∃ φ τ, w = .fut φ ∧ Pis i w = some τ ∧ S.Φ φ = some .unbound := by
  obtain ⟨⟨Γ, _, hty⟩, _, _⟩ := hw.tasks i t hi
  rw [hhead] at hty
  obtain ⟨τ, hw'⟩ := Typed.bind_owned hty
  obtain ⟨φ, rfl, hΦ, _⟩ := (hw.own w τ).1 ⟨i, hw'⟩
  exact ⟨φ, τ, rfl, hw', hΦ⟩

/-- Theorem 3(b), for a well-typed state: each `φ` with `Φ(φ) = None` has exactly one
owner, a task of the state that holds `φ!`. -/
theorem theorem3_b {P : Program} {Δ : NCtx} {S : State} {Pis : Ident → PCtx}
    (hw : WTW P Δ S Pis) {φ : Name} (hφ : S.Φ φ = some .unbound) :
    ∃ i τ, S.T i ≠ none ∧ Pis i (.fut φ) = some τ ∧
      ∀ j, Pis j (.fut φ) ≠ none → j = i := by
  obtain ⟨τ, hΔ, _⟩ := hw.store φ _ hφ
  obtain ⟨i, hi⟩ := (hw.own (.fut φ) τ).2 ⟨φ, rfl, hφ, hΔ⟩
  refine ⟨i, τ, ?_, hi, ?_⟩
  · intro hnone
    have h := hw.empty i hnone (.fut φ)
    rw [hi] at h
    cases h
  · intro j hj
    apply Classical.byContradiction
    intro hne
    exact hj (hw.disjoint i j (.fut φ) (fun h => hne h.symm) (by rw [hi]; exact Option.some_ne_none τ))

/-- No future is bound twice: in a well-typed state, a future that is not `None` is held
by no task, so no task can reach a bind of it. -/
theorem theorem3_no_second_bind {P : Program} {Δ : NCtx} {S : State} {Pis : Ident → PCtx}
    (hw : WTW P Δ S Pis) {φ : Name} (hφ : S.Φ φ ≠ some .unbound) (i : Ident) :
    Pis i (.fut φ) = none := by
  cases h : Pis i (.fut φ) with
  | none => rfl
  | some τ =>
    obtain ⟨φ', hφ', hΦ, _⟩ := (hw.own (.fut φ) τ).1 ⟨i, h⟩
    cases hφ'
    exact absurd hΦ hφ

/-- Theorem 3(a) in every state reachable from a well-typed state (Theorem 1). -/
theorem theorem3_a_reach {P : Program} (hP : P.Ok) (hD : P.D.DataWF) (hE : P.D.ExtClosed)
    (hV : VariantsClosed P) {Δ : NCtx} {S₀ S : State} (hwt : WTC P Δ S₀)
    (hexec : Star (fun S₁ S₂ => ∃ ℓ, Step P S₁ ℓ (some S₂)) S₀ S)
    {i : Ident} {t : Task} (hi : S.T i = some t) {w : Cap} {u : Term} {Q : Proc}
    (hhead : t.proc = .act (.bind w u) Q) :
    ∃ φ, w = .fut φ ∧ S.Φ φ = some .unbound := by
  obtain ⟨_, _, Pis, hw, _⟩ := theorem1_closed_star hP hD hE hV hwt hexec
  obtain ⟨φ, _, hφ, _, hΦ⟩ := theorem3_a hw hi hhead
  exact ⟨φ, hφ, hΦ⟩

/-- Theorem 3(b) in every state reachable from a well-typed state (Theorem 1): the owner
is unique among the promise contexts of that state's typing. -/
theorem theorem3_b_reach {P : Program} (hP : P.Ok) (hD : P.D.DataWF) (hE : P.D.ExtClosed)
    (hV : VariantsClosed P) {Δ : NCtx} {S₀ S : State} (hwt : WTC P Δ S₀)
    (hexec : Star (fun S₁ S₂ => ∃ ℓ, Step P S₁ ℓ (some S₂)) S₀ S)
    {φ : Name} (hφ : S.Φ φ = some .unbound) :
    ∃ (Pis : Ident → PCtx) (i : Ident) (τ : Ty), S.T i ≠ none ∧ Pis i (.fut φ) = some τ ∧
      ∀ j, Pis j (.fut φ) ≠ none → j = i := by
  obtain ⟨_, _, Pis, hw, _⟩ := theorem1_closed_star hP hD hE hV hwt hexec
  obtain ⟨i, τ, hT, hown, huniq⟩ := theorem3_b hw hφ
  exact ⟨Pis, i, τ, hT, hown, huniq⟩

end StreamLog
