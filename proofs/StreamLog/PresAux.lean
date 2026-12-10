/-
StreamLog v0.10.1, §4.3: the parts of the proof of Theorem 1.

* Frame lemmas: how `Δ ⊢ S` is re-established when one task, the mailboxes,
  the future store or the promise contexts change.
* Rule lemmas: the typing of the residual process of each rule of §3.3 and
  §3.5 that changes the process, under an all-`ᵘ` context again.
-/
import StreamLog.Search

namespace StreamLog

/-! ### Small facts -/

/-- Update of the family of promise contexts at one identity. -/
def updPi (Pis : Ident → PCtx) (i : Ident) (Pi : PCtx) : Ident → PCtx :=
  fun n => if n = i then Pi else Pis n

theorem updPi_same (Pis : Ident → PCtx) (i : Ident) (Pi : PCtx) : updPi Pis i Pi i = Pi := by
  simp [updPi]

theorem updPi_other (Pis : Ident → PCtx) {i n : Ident} (Pi : PCtx) (h : n ≠ i) :
    updPi Pis i Pi n = Pis n := by
  simp [updPi, h]

theorem setAt_setAt {α : Type} (f : Nat → Option α) (n : Nat) (a b : Option α) :
    setAt (setAt f n a) n b = setAt f n b := by
  funext k
  by_cases h : k = n
  · rw [h, setAt_same, setAt_same]
  · rw [setAt_other _ _ h, setAt_other _ _ h, setAt_other _ _ h]

theorem VSet.empty_act (θ : Subst) : ∀ z, VSet.empty.act θ z ↔ VSet.empty z :=
  fun _ => ⟨fun ⟨_, h, _⟩ => False.elim h, fun h => False.elim h⟩

/-! ### Tasks -/

section Tasks

variable {P : Program} {Δ Δ' : NCtx} {M M' : MBoxes} {Pi : PCtx}

/-- A running task whose process is typed under an all-`ᵘ` context. -/
theorem TaskTyped.run {Q : Proc}
    (h : ∃ Γ : Ctx, Γ.AllU ∧ Typed P.D VSet.empty Γ Δ Pi Q) : TaskTyped P Δ M Pi ⟨Q, .run⟩ :=
  ⟨h, trivial, fun Ξ A e => by
    have e' : Status.run = Status.srch Ξ A := e
    cases e'⟩

theorem StatusCoh.mono {Q : Proc} {s : Status} (h : StatusCoh M Q s)
    (hM : ∀ c, M c ≠ none → M' c ≠ none) : StatusCoh M' Q s := by
  cases s with
  | run => exact trivial
  | srch Ξ A => exact h
  | waitf φ => exact h
  | waitc c => exact ⟨h.1, hM c h.2⟩
  | blk c => exact ⟨h.1, hM c h.2⟩

/-- A task stays typed when the world grows by names that it does not bind
(Lemma 4(ii)) and the domain of `M` grows. -/
theorem TaskTyped.weaken {t : Task} (h : TaskTyped P Δ M Pi t) (hΔ : Δ.Le Δ')
    (hbn : ∀ c, c ∈ t.proc.bn → Δ' c = none) (hM : ∀ c, M c ≠ none → M' c ≠ none) :
    TaskTyped P Δ' M' Pi t := by
  obtain ⟨Γ, hU, hty⟩ := h.proc
  exact ⟨⟨Γ, hU, hty.weaken (Ctx.Le.refl Γ) hΔ hty.bv_fresh hbn⟩, h.coh.mono hM, h.inv⟩

theorem TaskTyped.mono_M {t : Task} (h : TaskTyped P Δ M Pi t)
    (hM : ∀ c, M c ≠ none → M' c ≠ none) : TaskTyped P Δ M' Pi t :=
  ⟨h.proc, h.coh.mono hM, h.inv⟩

/-- The bound names of a typed task are outside the world. -/
theorem TaskTyped.bn_fresh {t : Task} (h : TaskTyped P Δ M Pi t) :
    ∀ c, c ∈ t.proc.bn → Δ c = none := by
  obtain ⟨Γ, _, hty⟩ := h.proc
  exact hty.bn_fresh

end Tasks

/-! ### Facts about a well-typed state -/

namespace WTW

variable {P : Program} {Δ : NCtx} {S : State} {Pis : Ident → PCtx}

/-- The `Δ` of a well-typed state is a world. -/
theorem world (h : WTW P Δ S Pis) : World P.D Δ := fun n σ hn => h.agree n σ hn

/-- A task of a well-typed state owns no promise variable. -/
theorem pvar_none (h : WTW P Δ S Pis) (i : Ident) (y : Var) : Pis i (.pvar y) = none := by
  cases hp : Pis i (.pvar y) with
  | none => rfl
  | some τ =>
    obtain ⟨φ, e, _, _⟩ := (h.own (.pvar y) τ).mp ⟨i, hp⟩
    cases e

theorem own_fut (h : WTW P Δ S Pis) {i : Ident} {φ : Name} {τ : Ty}
    (hp : Pis i (.fut φ) = some τ) : S.Φ φ = some .unbound ∧ Δ φ = some (.fut τ) := by
  obtain ⟨φ', e, h₁, h₂⟩ := (h.own (.fut φ) τ).mp ⟨i, hp⟩
  have e' : φ = φ' := Cap.fut.inj e
  rw [e']
  exact ⟨h₁, h₂⟩

theorem unalloc_none (h : WTW P Δ S Pis) {c : Name} (hc : Unalloc P S.Φ S.M c) :
    Δ c = none := by
  cases hΔ : Δ c with
  | none => rfl
  | some σ =>
    exfalso
    rcases (h.dom c).mp (by rw [hΔ]; exact Option.some_ne_none σ) with h₁ | h₁ | h₁
    · exact h₁ hc.1
    · exact h₁ hc.2.1
    · exact h₁ hc.2.2

theorem unalloc_pi (h : WTW P Δ S Pis) {c : Name} (hc : Unalloc P S.Φ S.M c) (i : Ident) :
    Pis i (.fut c) = none := by
  cases hp : Pis i (.fut c) with
  | none => rfl
  | some τ =>
    have h₁ := (h.own_fut hp).1
    rw [hc.1] at h₁
    cases h₁

/-- An owner of a capability is the only one. -/
theorem owner_unique (h : WTW P Δ S Pis) {i j : Ident} {w : Cap} (hi : Pis i w ≠ none)
    (hj : Pis j w ≠ none) : i = j := by
  by_cases e : i = j
  · exact e
  · exact absurd (h.disjoint i j w e hi) hj

end WTW

/-! ### Frame lemmas -/

section Frame

variable {P : Program} {Δ : NCtx} {Φ : FStore} {M : MBoxes} {T : Tasks} {Pis : Ident → PCtx}

/-- `Δ ⊢ S'` for the same `Δ`, when the domains of `Φ` and `M` are unchanged. -/
theorem WTW.rebuild (h : WTW P Δ ⟨Φ, M, T⟩ Pis) {Φ' : FStore} {M' : MBoxes} {T' : Tasks}
    {Pis' : Ident → PCtx}
    (hΦdom : ∀ n, Φ' n ≠ none ↔ Φ n ≠ none)
    (hMdom : ∀ n, M' n ≠ none ↔ M n ≠ none)
    (hstore : ∀ φ f, Φ' φ = some f →
      ∃ τ, Δ φ = some (.fut τ) ∧ ∀ v, f = .val v → HasTy P.D Δ Ctx.empty v τ)
    (hmbox : ∀ c q κ, M' c = some (q, κ) →
      ∃ τ, Δ c = some (.ch τ) ∧ q.length ≤ κ ∧ ∀ v, v ∈ q → HasTy P.D Δ Ctx.empty v τ)
    (hfinT : ∃ l : List Ident, ∀ i, T' i ≠ none → i ∈ l)
    (htasks : ∀ i t, T' i = some t → TaskTyped P Δ M' (Pis' i) t)
    (hempty : ∀ i, T' i = none → ∀ w, Pis' i w = none)
    (hdisj : ∀ i j w, i ≠ j → Pis' i w ≠ none → Pis' j w = none)
    (hown : ∀ w τ, (∃ i, Pis' i w = some τ) ↔
      ∃ φ, w = .fut φ ∧ Φ' φ = some .unbound ∧ Δ φ = some (.fut τ)) :
    WTW P Δ ⟨Φ', M', T'⟩ Pis' where
  finΦ := by
    obtain ⟨l, hl⟩ := h.finΦ
    exact ⟨l, fun n hn => hl n ((hΦdom n).mp hn)⟩
  finM := by
    obtain ⟨l, hl⟩ := h.finM
    exact ⟨l, fun n hn => hl n ((hMdom n).mp hn)⟩
  finT := hfinT
  dom := fun n => by
    constructor
    · intro hn
      rcases (h.dom n).mp hn with h₁ | h₁ | h₁
      · exact Or.inl ((hΦdom n).mpr h₁)
      · exact Or.inr (Or.inl ((hMdom n).mpr h₁))
      · exact Or.inr (Or.inr h₁)
    · intro hn
      refine (h.dom n).mpr ?_
      rcases hn with h₁ | h₁ | h₁
      · exact Or.inl ((hΦdom n).mp h₁)
      · exact Or.inr (Or.inl ((hMdom n).mp h₁))
      · exact Or.inr (Or.inr h₁)
  disj := fun n hn => h.disj n ((hMdom n).mp hn)
  agree := h.agree
  store := hstore
  mbox := hmbox
  tasks := htasks
  empty := hempty
  disjoint := hdisj
  own := hown

/-- Only the task `i` changes (or ends, if it owns nothing). -/
theorem WTW.update_task (h : WTW P Δ ⟨Φ, M, T⟩ Pis) {i : Ident} (hi : T i ≠ none)
    (o' : Option Task) (hsome : ∀ t', o' = some t' → TaskTyped P Δ M (Pis i) t')
    (hnone : o' = none → ∀ w, Pis i w = none) :
    WTW P Δ ⟨Φ, M, setAt T i o'⟩ Pis := by
  refine h.rebuild (fun _ => Iff.rfl) (fun _ => Iff.rfl) h.store h.mbox ?_ ?_ ?_ h.disjoint h.own
  · obtain ⟨l, hl⟩ := h.finT
    refine ⟨l, fun n hn => ?_⟩
    by_cases hni : n = i
    · rw [hni]
      exact hl i hi
    · rw [setAt_other _ _ hni] at hn
      exact hl n hn
  · intro n t hn
    by_cases hni : n = i
    · rw [hni, setAt_same] at hn
      rw [hni]
      exact hsome t hn
    · rw [setAt_other _ _ hni] at hn
      exact h.tasks n t hn
  · intro n hn
    by_cases hni : n = i
    · rw [hni, setAt_same] at hn
      rw [hni]
      exact hnone hn
    · rw [setAt_other _ _ hni] at hn
      exact h.empty n hn

/-- The queue of an existing mailbox changes, together with the task `i`. -/
theorem WTW.update_mbox (h : WTW P Δ ⟨Φ, M, T⟩ Pis) {i : Ident} (hi : T i ≠ none) {c : Name}
    {q q' : List Term} {κ : Nat} (hc : M c = some (q, κ)) (hlen : q'.length ≤ κ)
    (hq' : ∀ τ, Δ c = some (.ch τ) → ∀ v, v ∈ q' → HasTy P.D Δ Ctx.empty v τ) {t' : Task}
    (ht' : TaskTyped P Δ (setAt M c (some (q', κ))) (Pis i) t') :
    WTW P Δ ⟨Φ, setAt M c (some (q', κ)), setAt T i (some t')⟩ Pis := by
  have hMdom : ∀ n, setAt M c (some (q', κ)) n ≠ none ↔ M n ≠ none := by
    intro n
    by_cases hnc : n = c
    · rw [hnc, setAt_same, hc]
      exact ⟨fun _ => Option.some_ne_none _, fun _ => Option.some_ne_none _⟩
    · rw [setAt_other _ _ hnc]
  refine h.rebuild (fun _ => Iff.rfl) hMdom h.store ?_ ?_ ?_ ?_ h.disjoint h.own
  · intro n q₀ κ₀ hn
    by_cases hnc : n = c
    · rw [hnc, setAt_same] at hn
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj (Option.some.inj hn)
      obtain ⟨τ, hΔ, _, _⟩ := h.mbox c q κ hc
      rw [hnc, ← e₁, ← e₂]
      exact ⟨τ, hΔ, hlen, hq' τ hΔ⟩
    · rw [setAt_other _ _ hnc] at hn
      exact h.mbox n q₀ κ₀ hn
  · obtain ⟨l, hl⟩ := h.finT
    refine ⟨l, fun n hn => ?_⟩
    by_cases hni : n = i
    · rw [hni]
      exact hl i hi
    · rw [setAt_other _ _ hni] at hn
      exact hl n hn
  · intro n t hn
    by_cases hni : n = i
    · rw [hni, setAt_same] at hn
      rw [hni, ← Option.some.inj hn]
      exact ht'
    · rw [setAt_other _ _ hni] at hn
      exact (h.tasks n t hn).mono_M (fun k hk => (hMdom k).mpr hk)
  · intro n hn
    by_cases hni : n = i
    · rw [hni, setAt_same] at hn
      cases hn
    · rw [setAt_other _ _ hni] at hn
      exact h.empty n hn

/-- (R-BIND): `φ!` leaves the binder's `Π` and `Φ(φ)` becomes `Some(v)`. -/
theorem WTW.bind_fut (h : WTW P Δ ⟨Φ, M, T⟩ Pis) {i : Ident} (hi : T i ≠ none) {φ : Name}
    {τ : Ty} {v : Term} (hp : Pis i (.fut φ) = some τ) (hv : HasTy P.D Δ Ctx.empty v τ)
    {t' : Task} (ht' : TaskTyped P Δ M ((Pis i).erase (.fut φ)) t') :
    WTW P Δ ⟨setAt Φ φ (some (.val v)), M, setAt T i (some t')⟩
      (updPi Pis i ((Pis i).erase (.fut φ))) := by
  obtain ⟨hΦφ, hΔφ⟩ := h.own_fut hp
  have hΦφ' : Φ φ = some .unbound := hΦφ
  have hΦdom : ∀ n, setAt Φ φ (some (FutVal.val v)) n ≠ none ↔ Φ n ≠ none := by
    intro n
    by_cases hnφ : n = φ
    · rw [hnφ, setAt_same, hΦφ']
      exact ⟨fun _ => Option.some_ne_none _, fun _ => Option.some_ne_none _⟩
    · rw [setAt_other _ _ hnφ]
  -- a capability other than `φ!`, or of another owner, is not affected
  have hkeep : ∀ n w, updPi Pis i ((Pis i).erase (.fut φ)) n w ≠ none → Pis n w ≠ none ∧
      w ≠ .fut φ := by
    intro n w hw
    by_cases hni : n = i
    · rw [hni, updPi_same] at hw
      rw [hni]
      refine ⟨PCtx.erase_ne_none hw, fun e => ?_⟩
      rw [e, PCtx.erase_same] at hw
      exact hw rfl
    · rw [updPi_other _ _ hni] at hw
      refine ⟨hw, fun e => ?_⟩
      rw [e] at hw
      exact hni (h.owner_unique hw (by rw [hp]; exact Option.some_ne_none τ))
  have hval : ∀ n w, w ≠ .fut φ → updPi Pis i ((Pis i).erase (.fut φ)) n w = Pis n w := by
    intro n w hw
    by_cases hni : n = i
    · rw [hni, updPi_same, PCtx.erase_other hw]
    · rw [updPi_other _ _ hni]
  refine h.rebuild hΦdom (fun _ => Iff.rfl) ?_ h.mbox ?_ ?_ ?_ ?_ ?_
  · intro n f hn
    by_cases hnφ : n = φ
    · rw [hnφ, setAt_same] at hn
      rw [hnφ]
      refine ⟨τ, hΔφ, fun v' e => ?_⟩
      rw [← Option.some.inj hn] at e
      rw [← FutVal.val.inj e]
      exact hv
    · rw [setAt_other _ _ hnφ] at hn
      exact h.store n f hn
  · obtain ⟨l, hl⟩ := h.finT
    refine ⟨l, fun n hn => ?_⟩
    by_cases hni : n = i
    · rw [hni]
      exact hl i hi
    · rw [setAt_other _ _ hni] at hn
      exact hl n hn
  · intro n t hn
    by_cases hni : n = i
    · rw [hni, setAt_same] at hn
      rw [hni, updPi_same, ← Option.some.inj hn]
      exact ht'
    · rw [setAt_other _ _ hni] at hn
      rw [updPi_other _ _ hni]
      exact h.tasks n t hn
  · intro n hn w
    by_cases hni : n = i
    · rw [hni, setAt_same] at hn
      cases hn
    · rw [setAt_other _ _ hni] at hn
      rw [updPi_other _ _ hni]
      exact h.empty n hn w
  · intro n₁ n₂ w hne hw
    obtain ⟨hw₁, hwφ⟩ := hkeep n₁ w hw
    rw [hval n₂ w hwφ]
    exact h.disjoint n₁ n₂ w hne hw₁
  · intro w τ'
    constructor
    · rintro ⟨n, hn⟩
      obtain ⟨hw₁, hwφ⟩ := hkeep n w (by rw [hn]; exact Option.some_ne_none τ')
      rw [hval n w hwφ] at hn
      obtain ⟨φ', e, h₁, h₂⟩ := (h.own w τ').mp ⟨n, hn⟩
      have hφ' : φ' ≠ φ := fun e' => hwφ (by rw [e, e'])
      exact ⟨φ', e, by rw [setAt_other _ _ hφ']; exact h₁, h₂⟩
    · rintro ⟨φ', e, h₁, h₂⟩
      have hφ' : φ' ≠ φ := by
        intro e'
        rw [e', setAt_same] at h₁
        cases h₁
      rw [setAt_other _ _ hφ'] at h₁
      obtain ⟨n, hn⟩ := (h.own w τ').mpr ⟨φ', e, h₁, h₂⟩
      have hwφ : w ≠ .fut φ := fun e' => hφ' (Cap.fut.inj (e.symm.trans e'))
      exact ⟨n, by rw [hval n w hwφ]; exact hn⟩

/-- (R-ERROR): the task is removed and exactly the futures it owns are
poisoned (Lemma 2(iii): `fwc(P) = dom Πᵢ`). -/
theorem WTW.remove_poison (h : WTW P Δ ⟨Φ, M, T⟩ Pis) {i : Ident} {t : Task}
    (hi : T i = some t) (e : Err) :
    WTW P Δ ⟨poison Φ t.proc e, M, setAt T i none⟩ (updPi Pis i PCtx.empty) := by
  obtain ⟨Γ, _, hty⟩ := (h.tasks i t hi).proc
  have hfc : ∀ φ, Cap.fut φ ∈ t.proc.fcaps ↔ Pis i (.fut φ) ≠ none := fun φ =>
    lemma2_iii hty (.fut φ)
  have hpois : ∀ φ, Cap.fut φ ∈ t.proc.fcaps → poison Φ t.proc e φ = some (.err e) := by
    intro φ hφ
    unfold poison
    exact ite_eq_left hφ
  have hkeep : ∀ φ, Cap.fut φ ∉ t.proc.fcaps → poison Φ t.proc e φ = Φ φ := by
    intro φ hφ
    unfold poison
    exact ite_eq_right hφ
  have hown₀ : ∀ φ, Cap.fut φ ∈ t.proc.fcaps → ∃ τ, Φ φ = some .unbound ∧ Δ φ = some (.fut τ) := by
    intro φ hφ
    cases hp : Pis i (.fut φ) with
    | none => exact absurd hp ((hfc φ).mp hφ)
    | some τ => exact ⟨τ, h.own_fut hp⟩
  have hΦdom : ∀ n, poison Φ t.proc e n ≠ none ↔ Φ n ≠ none := by
    intro n
    by_cases hn : Cap.fut n ∈ t.proc.fcaps
    · obtain ⟨τ, h₁, _⟩ := hown₀ n hn
      rw [hpois n hn, h₁]
      exact ⟨fun _ => Option.some_ne_none _, fun _ => Option.some_ne_none _⟩
    · rw [hkeep n hn]
  refine h.rebuild hΦdom (fun _ => Iff.rfl) ?_ h.mbox ?_ ?_ ?_ ?_ ?_
  · intro n f hn
    by_cases hnp : Cap.fut n ∈ t.proc.fcaps
    · obtain ⟨τ, _, h₂⟩ := hown₀ n hnp
      rw [hpois n hnp] at hn
      refine ⟨τ, h₂, fun v' e' => ?_⟩
      rw [← Option.some.inj hn] at e'
      cases e'
    · rw [hkeep n hnp] at hn
      exact h.store n f hn
  · obtain ⟨l, hl⟩ := h.finT
    refine ⟨l, fun n hn => ?_⟩
    by_cases hni : n = i
    · rw [hni, setAt_same] at hn
      exact absurd rfl hn
    · rw [setAt_other _ _ hni] at hn
      exact hl n hn
  · intro n t' hn
    by_cases hni : n = i
    · rw [hni, setAt_same] at hn
      cases hn
    · rw [setAt_other _ _ hni] at hn
      rw [updPi_other _ _ hni]
      exact h.tasks n t' hn
  · intro n hn w
    by_cases hni : n = i
    · rw [hni, updPi_same]
      rfl
    · rw [setAt_other _ _ hni] at hn
      rw [updPi_other _ _ hni]
      exact h.empty n hn w
  · intro n₁ n₂ w hne hw
    by_cases h₁ : n₁ = i
    · rw [h₁, updPi_same] at hw
      exact absurd rfl hw
    · rw [updPi_other _ _ h₁] at hw
      by_cases h₂ : n₂ = i
      · rw [h₂, updPi_same]
        rfl
      · rw [updPi_other _ _ h₂]
        exact h.disjoint n₁ n₂ w hne hw
  · intro w τ
    constructor
    · rintro ⟨n, hn⟩
      by_cases hni : n = i
      · rw [hni, updPi_same] at hn
        cases hn
      · rw [updPi_other _ _ hni] at hn
        obtain ⟨φ, e', h₁, h₂⟩ := (h.own w τ).mp ⟨n, hn⟩
        refine ⟨φ, e', ?_, h₂⟩
        have hnp : Cap.fut φ ∉ t.proc.fcaps := by
          intro hmem
          rw [e'] at hn
          exact hni (h.owner_unique (by rw [hn]; exact Option.some_ne_none τ) ((hfc φ).mp hmem))
        rw [hkeep φ hnp]
        exact h₁
    · rintro ⟨φ, e', h₁, h₂⟩
      have hnp : Cap.fut φ ∉ t.proc.fcaps := by
        intro hmem
        rw [hpois φ hmem] at h₁
        cases h₁
      rw [hkeep φ hnp] at h₁
      obtain ⟨n, hn⟩ := (h.own w τ).mpr ⟨φ, e', h₁, h₂⟩
      have hni : n ≠ i := by
        intro e''
        rw [e'', e'] at hn
        have h₃ : Pis i (.fut φ) = none := by
          cases hp : Pis i (.fut φ) with
          | none => rfl
          | some σ => exact absurd ((hfc φ).mpr (by rw [hp]; exact Option.some_ne_none σ)) hnp
        rw [h₃] at hn
        cases hn
      exact ⟨n, by rw [updPi_other _ _ hni]; exact hn⟩

/-- The capabilities of the task `i` are divided between `i` (which may end)
and a new task `j` (R-SPAWN; R-PAR in two steps). -/
theorem WTW.split_task (h : WTW P Δ ⟨Φ, M, T⟩ Pis) {i j : Ident} (hi : T i ≠ none)
    (hj : T j = none) {Pi₁ Pi₂ : PCtx} (hs : (Pis i).Split Pi₁ Pi₂) (o₁ : Option Task)
    (h₁ : ∀ t₁, o₁ = some t₁ → TaskTyped P Δ M Pi₁ t₁) (h₁' : o₁ = none → ∀ w, Pi₁ w = none)
    {t₂ : Task} (h₂ : TaskTyped P Δ M Pi₂ t₂) :
    WTW P Δ ⟨Φ, M, setAt (setAt T i o₁) j (some t₂)⟩ (updPi (updPi Pis i Pi₁) j Pi₂) := by
  have hij : i ≠ j := fun e => hi (by rw [e]; exact hj)
  have hjemp : ∀ w, Pis j w = none := h.empty j hj
  -- the three kinds of identity
  have vj : updPi (updPi Pis i Pi₁) j Pi₂ j = Pi₂ := updPi_same _ _ _
  have vi : updPi (updPi Pis i Pi₁) j Pi₂ i = Pi₁ := by
    rw [updPi_other _ _ hij, updPi_same]
  have vo : ∀ n, n ≠ j → n ≠ i → updPi (updPi Pis i Pi₁) j Pi₂ n = Pis n := by
    intro n hnj hni
    rw [updPi_other _ _ hnj, updPi_other _ _ hni]
  -- the parts are parts of `Π_i`
  have p₁ : ∀ w, Pi₁ w ≠ none → Pis i w ≠ none ∧ Pi₂ w = none := by
    intro w hw
    rcases hs w with ⟨e, _⟩ | ⟨e₂, e⟩
    · exact absurd e hw
    · exact ⟨by rw [← e]; exact hw, e₂⟩
  have p₂ : ∀ w, Pi₂ w ≠ none → Pis i w ≠ none ∧ Pi₁ w = none := by
    intro w hw
    rcases hs w with ⟨e₁, e⟩ | ⟨e, _⟩
    · exact ⟨by rw [← e]; exact hw, e₁⟩
    · exact absurd e hw
  have p₀ : ∀ w, Pis i w = none → Pi₁ w = none ∧ Pi₂ w = none := by
    intro w hw
    rcases hs w with ⟨e₁, e⟩ | ⟨e₂, e⟩
    · exact ⟨e₁, by rw [e]; exact hw⟩
    · exact ⟨by rw [e]; exact hw, e₂⟩
  refine h.rebuild (fun _ => Iff.rfl) (fun _ => Iff.rfl) h.store h.mbox ?_ ?_ ?_ ?_ ?_
  · obtain ⟨l, hl⟩ := h.finT
    refine ⟨j :: l, fun n hn => ?_⟩
    by_cases hnj : n = j
    · exact List.mem_cons.mpr (Or.inl hnj)
    · rw [setAt_other _ _ hnj] at hn
      refine List.mem_cons.mpr (Or.inr ?_)
      by_cases hni : n = i
      · rw [hni]
        exact hl i hi
      · rw [setAt_other _ _ hni] at hn
        exact hl n hn
  · intro n t hn
    by_cases hnj : n = j
    · rw [hnj, setAt_same] at hn
      rw [hnj, vj, ← Option.some.inj hn]
      exact h₂
    · rw [setAt_other _ _ hnj] at hn
      by_cases hni : n = i
      · rw [hni, setAt_same] at hn
        rw [hni, vi]
        exact h₁ t hn
      · rw [setAt_other _ _ hni] at hn
        rw [vo n hnj hni]
        exact h.tasks n t hn
  · intro n hn w
    by_cases hnj : n = j
    · rw [hnj, setAt_same] at hn
      cases hn
    · rw [setAt_other _ _ hnj] at hn
      by_cases hni : n = i
      · rw [hni, setAt_same] at hn
        rw [hni, vi]
        exact h₁' hn w
      · rw [setAt_other _ _ hni] at hn
        rw [vo n hnj hni]
        exact h.empty n hn w
  · intro n₁ n₂ w hne hw
    by_cases a₁ : n₁ = j
    · rw [a₁, vj] at hw
      have hn₂j : n₂ ≠ j := fun e => hne (a₁.trans e.symm)
      by_cases b₂ : n₂ = i
      · rw [b₂, vi]
        exact (p₂ w hw).2
      · rw [vo n₂ hn₂j b₂]
        exact h.disjoint i n₂ w (fun e => b₂ e.symm) (p₂ w hw).1
    · by_cases a₂ : n₁ = i
      · rw [a₂, vi] at hw
        by_cases b₁ : n₂ = j
        · rw [b₁, vj]
          exact (p₁ w hw).2
        · have b₂ : n₂ ≠ i := fun e => hne (a₂.trans e.symm)
          rw [vo n₂ b₁ b₂]
          exact h.disjoint i n₂ w (fun e => b₂ e.symm) (p₁ w hw).1
      · rw [vo n₁ a₁ a₂] at hw
        have hiw : Pis i w = none := h.disjoint n₁ i w a₂ hw
        by_cases b₁ : n₂ = j
        · rw [b₁, vj]
          exact (p₀ w hiw).2
        · by_cases b₂ : n₂ = i
          · rw [b₂, vi]
            exact (p₀ w hiw).1
          · rw [vo n₂ b₁ b₂]
            exact h.disjoint n₁ n₂ w hne hw
  · intro w τ
    refine Iff.trans ?_ (h.own w τ)
    constructor
    · rintro ⟨n, hn⟩
      by_cases hnj : n = j
      · rw [hnj, vj] at hn
        exact ⟨i, (hs.symm.left_some hn).1⟩
      · by_cases hni : n = i
        · rw [hni, vi] at hn
          exact ⟨i, (hs.left_some hn).1⟩
        · rw [vo n hnj hni] at hn
          exact ⟨n, hn⟩
    · rintro ⟨n, hn⟩
      by_cases hni : n = i
      · rw [hni] at hn
        rcases hs w with ⟨_, e⟩ | ⟨_, e⟩
        · exact ⟨j, by rw [vj, e]; exact hn⟩
        · exact ⟨i, by rw [vi, e]; exact hn⟩
      · have hnj : n ≠ j := by
          intro e
          rw [e, hjemp w] at hn
          cases hn
        exact ⟨n, by rw [vo n hnj hni]; exact hn⟩

/-- (R-NEWC): a new channel with an empty mailbox. -/
theorem WTW.new_chan (h : WTW P Δ ⟨Φ, M, T⟩ Pis) {i : Ident} (hi : T i ≠ none) {c : Name}
    (hun : Unalloc P Φ M c) (hoth : ¬ ∃ j tj, j ≠ i ∧ T j = some tj ∧ c ∈ tj.proc.bn)
    (τ : Ty) (κ : Nat) {t' : Task}
    (ht' : TaskTyped P (Δ.ext c (.ch τ)) (setAt M c (some ([], κ))) (Pis i) t') :
    WTW P (Δ.ext c (.ch τ)) ⟨Φ, setAt M c (some ([], κ)), setAt T i (some t')⟩ Pis := by
  have hΔc : Δ c = none := h.unalloc_none hun
  have hle : Δ.Le (Δ.ext c (.ch τ)) := NCtx.le_ext hΔc (.ch τ)
  have hMmono : ∀ n, M n ≠ none → setAt M c (some (([] : List Term), κ)) n ≠ none := by
    intro n hn
    by_cases hnc : n = c
    · rw [hnc, setAt_same]
      exact Option.some_ne_none _
    · rw [setAt_other _ _ hnc]
      exact hn
  refine ⟨h.finΦ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.disjoint, ?_⟩
  · obtain ⟨l, hl⟩ := h.finM
    refine ⟨c :: l, fun n hn => ?_⟩
    by_cases hnc : n = c
    · exact List.mem_cons.mpr (Or.inl hnc)
    · have hn' : setAt M c (some (([] : List Term), κ)) n ≠ none := hn
      rw [setAt_other _ _ hnc] at hn'
      exact List.mem_cons.mpr (Or.inr (hl n hn'))
  · obtain ⟨l, hl⟩ := h.finT
    refine ⟨l, fun n hn => ?_⟩
    have hn' : setAt T i (some t') n ≠ none := hn
    by_cases hni : n = i
    · rw [hni]
      exact hl i hi
    · rw [setAt_other _ _ hni] at hn'
      exact hl n hn'
  · intro n
    show (Δ.ext c (.ch τ)) n ≠ none ↔
      (Φ n ≠ none ∨ setAt M c (some (([] : List Term), κ)) n ≠ none ∨ P.D.ext n ≠ none)
    by_cases hnc : n = c
    · rw [hnc, NCtx.ext_same, setAt_same]
      exact ⟨fun _ => Or.inr (Or.inl (Option.some_ne_none _)), fun _ => Option.some_ne_none _⟩
    · rw [NCtx.ext_other _ hnc, setAt_other _ _ hnc]
      exact h.dom n
  · intro n hn
    have hn' : setAt M c (some (([] : List Term), κ)) n ≠ none := hn
    by_cases hnc : n = c
    · rw [hnc]
      exact hun.2.2
    · rw [setAt_other _ _ hnc] at hn'
      exact h.disj n hn'
  · intro n σ hn
    exact hle n σ (h.agree n σ hn)
  · intro φ f hφ
    obtain ⟨τ', h₁, h₂⟩ := h.store φ f hφ
    exact ⟨τ', hle φ _ h₁, fun v e => (h₂ v e).weaken_names hle⟩
  · intro n q κ₀ hn
    have hn' : setAt M c (some (([] : List Term), κ)) n = some (q, κ₀) := hn
    by_cases hnc : n = c
    · rw [hnc, setAt_same] at hn'
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj (Option.some.inj hn')
      rw [hnc, ← e₁]
      exact ⟨τ, NCtx.ext_same _ _ _, Nat.zero_le _, fun v hv => by cases hv⟩
    · rw [setAt_other _ _ hnc] at hn'
      obtain ⟨τ', h₁, h₂, h₃⟩ := h.mbox n q κ₀ hn'
      exact ⟨τ', hle n _ h₁, h₂, fun v hv => (h₃ v hv).weaken_names hle⟩
  · intro n t hn
    have hn' : setAt T i (some t') n = some t := hn
    by_cases hni : n = i
    · rw [hni, setAt_same] at hn'
      rw [hni, ← Option.some.inj hn']
      exact ht'
    · rw [setAt_other _ _ hni] at hn'
      have htn := h.tasks n t hn'
      refine htn.weaken hle (fun c' hc' => ?_) hMmono
      have hc'c : c' ≠ c := by
        intro e
        rw [e] at hc'
        exact hoth ⟨n, t, hni, hn', hc'⟩
      rw [NCtx.ext_other _ hc'c]
      exact htn.bn_fresh c' hc'
  · intro n hn
    have hn' : setAt T i (some t') n = none := hn
    by_cases hni : n = i
    · rw [hni, setAt_same] at hn'
      cases hn'
    · rw [setAt_other _ _ hni] at hn'
      exact h.empty n hn'
  · intro w τ'
    refine Iff.trans (h.own w τ') ?_
    constructor
    · rintro ⟨φ, e, h₁, h₂⟩
      exact ⟨φ, e, h₁, hle φ _ h₂⟩
    · rintro ⟨φ, e, h₁, h₂⟩
      have h₁' : Φ φ = some .unbound := h₁
      have hφc : φ ≠ c := by
        intro e'
        rw [e', hun.1] at h₁'
        cases h₁'
      rw [NCtx.ext_other _ hφc] at h₂
      exact ⟨φ, e, h₁, h₂⟩

/-- (R-NEWF): a new unbound future, owned by the task that created it. -/
theorem WTW.new_fut (h : WTW P Δ ⟨Φ, M, T⟩ Pis) {i : Ident} (hi : T i ≠ none) {φ : Name}
    (hun : Unalloc P Φ M φ) (hoth : ¬ ∃ j tj, j ≠ i ∧ T j = some tj ∧ φ ∈ tj.proc.bn)
    (τ : Ty) {t' : Task}
    (ht' : TaskTyped P (Δ.ext φ (.fut τ)) M ((Pis i).ins (.fut φ) τ) t') :
    WTW P (Δ.ext φ (.fut τ)) ⟨setAt Φ φ (some .unbound), M, setAt T i (some t')⟩
      (updPi Pis i ((Pis i).ins (.fut φ) τ)) := by
  have hΔφ : Δ φ = none := h.unalloc_none hun
  have hle : Δ.Le (Δ.ext φ (.fut τ)) := NCtx.le_ext hΔφ (.fut τ)
  have hnone : ∀ n, Pis n (.fut φ) = none := fun n => h.unalloc_pi hun n
  -- the new family of promise contexts
  have vi : updPi Pis i ((Pis i).ins (.fut φ) τ) i = (Pis i).ins (.fut φ) τ := updPi_same _ _ _
  have vo : ∀ n, n ≠ i → updPi Pis i ((Pis i).ins (.fut φ) τ) n = Pis n := fun n hn =>
    updPi_other _ _ hn
  have vw : ∀ n w, w ≠ .fut φ → updPi Pis i ((Pis i).ins (.fut φ) τ) n w = Pis n w := by
    intro n w hw
    by_cases hni : n = i
    · rw [hni, vi, PCtx.ins_other _ hw]
    · rw [vo n hni]
  have vφ : ∀ n σ, updPi Pis i ((Pis i).ins (.fut φ) τ) n (.fut φ) = some σ → n = i ∧ σ = τ := by
    intro n σ hn
    by_cases hni : n = i
    · rw [hni, vi, PCtx.ins_same] at hn
      exact ⟨hni, (Option.some.inj hn).symm⟩
    · rw [vo n hni, hnone n] at hn
      cases hn
  refine ⟨?_, h.finM, ?_, ?_, h.disj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨l, hl⟩ := h.finΦ
    refine ⟨φ :: l, fun n hn => ?_⟩
    by_cases hnφ : n = φ
    · exact List.mem_cons.mpr (Or.inl hnφ)
    · have hn' : setAt Φ φ (some FutVal.unbound) n ≠ none := hn
      rw [setAt_other _ _ hnφ] at hn'
      exact List.mem_cons.mpr (Or.inr (hl n hn'))
  · obtain ⟨l, hl⟩ := h.finT
    refine ⟨l, fun n hn => ?_⟩
    have hn' : setAt T i (some t') n ≠ none := hn
    by_cases hni : n = i
    · rw [hni]
      exact hl i hi
    · rw [setAt_other _ _ hni] at hn'
      exact hl n hn'
  · intro n
    show (Δ.ext φ (.fut τ)) n ≠ none ↔
      (setAt Φ φ (some FutVal.unbound) n ≠ none ∨ M n ≠ none ∨ P.D.ext n ≠ none)
    by_cases hnφ : n = φ
    · rw [hnφ, NCtx.ext_same, setAt_same]
      exact ⟨fun _ => Or.inl (Option.some_ne_none _), fun _ => Option.some_ne_none _⟩
    · rw [NCtx.ext_other _ hnφ, setAt_other _ _ hnφ]
      exact h.dom n
  · intro n σ hn
    exact hle n σ (h.agree n σ hn)
  · intro n f hn
    have hn' : setAt Φ φ (some FutVal.unbound) n = some f := hn
    by_cases hnφ : n = φ
    · rw [hnφ, setAt_same] at hn'
      rw [hnφ]
      refine ⟨τ, NCtx.ext_same _ _ _, fun v e => ?_⟩
      rw [← Option.some.inj hn'] at e
      cases e
    · rw [setAt_other _ _ hnφ] at hn'
      obtain ⟨τ', h₁, h₂⟩ := h.store n f hn'
      exact ⟨τ', hle n _ h₁, fun v e => (h₂ v e).weaken_names hle⟩
  · intro n q κ₀ hn
    obtain ⟨τ', h₁, h₂, h₃⟩ := h.mbox n q κ₀ hn
    exact ⟨τ', hle n _ h₁, h₂, fun v hv => (h₃ v hv).weaken_names hle⟩
  · intro n t hn
    have hn' : setAt T i (some t') n = some t := hn
    by_cases hni : n = i
    · rw [hni, setAt_same] at hn'
      rw [hni, vi, ← Option.some.inj hn']
      exact ht'
    · rw [setAt_other _ _ hni] at hn'
      rw [vo n hni]
      have htn := h.tasks n t hn'
      refine htn.weaken hle (fun c' hc' => ?_) (fun _ hk => hk)
      have hc'φ : c' ≠ φ := by
        intro e
        rw [e] at hc'
        exact hoth ⟨n, t, hni, hn', hc'⟩
      rw [NCtx.ext_other _ hc'φ]
      exact htn.bn_fresh c' hc'
  · intro n hn w
    have hn' : setAt T i (some t') n = none := hn
    by_cases hni : n = i
    · rw [hni, setAt_same] at hn'
      cases hn'
    · rw [setAt_other _ _ hni] at hn'
      rw [vo n hni]
      exact h.empty n hn' w
  · intro n₁ n₂ w hne hw
    by_cases hwφ : w = .fut φ
    · rw [hwφ] at hw
      rw [hwφ]
      cases hv : updPi Pis i ((Pis i).ins (.fut φ) τ) n₁ (.fut φ) with
      | none => exact absurd hv hw
      | some σ =>
        have e₁ := (vφ n₁ σ hv).1
        cases hv₂ : updPi Pis i ((Pis i).ins (.fut φ) τ) n₂ (.fut φ) with
        | none => rfl
        | some σ₂ => exact absurd (e₁.trans (vφ n₂ σ₂ hv₂).1.symm) hne
    · rw [vw n₁ w hwφ] at hw
      rw [vw n₂ w hwφ]
      exact h.disjoint n₁ n₂ w hne hw
  · intro w τ'
    constructor
    · rintro ⟨n, hn⟩
      by_cases hwφ : w = .fut φ
      · rw [hwφ] at hn
        obtain ⟨_, eτ⟩ := vφ n τ' hn
        exact ⟨φ, hwφ, setAt_same _ _ _, by rw [eτ]; exact NCtx.ext_same _ _ _⟩
      · rw [vw n w hwφ] at hn
        obtain ⟨φ', e, h₁, h₂⟩ := (h.own w τ').mp ⟨n, hn⟩
        have hφ' : φ' ≠ φ := fun e' => hwφ (by rw [e, e'])
        exact ⟨φ', e, by
          show setAt Φ φ (some FutVal.unbound) φ' = some .unbound
          rw [setAt_other _ _ hφ']
          exact h₁, hle φ' _ h₂⟩
    · rintro ⟨φ', e, h₁, h₂⟩
      have h₁' : setAt Φ φ (some FutVal.unbound) φ' = some .unbound := h₁
      by_cases hφ' : φ' = φ
      · rw [hφ', NCtx.ext_same] at h₂
        have eτ : τ = τ' := Ty.fut.inj (Option.some.inj h₂)
        refine ⟨i, ?_⟩
        rw [e, hφ', vi, PCtx.ins_same, eτ]
      · rw [setAt_other _ _ hφ'] at h₁'
        rw [NCtx.ext_other _ hφ'] at h₂
        obtain ⟨n, hn⟩ := (h.own w τ').mpr ⟨φ', e, h₁', h₂⟩
        have hwφ : w ≠ .fut φ := fun e' => hφ' (Cap.fut.inj (e.symm.trans e'))
        exact ⟨n, by rw [vw n w hwφ]; exact hn⟩

end Frame

/-! ### Rule lemmas: the residual process is typed under an all-`ᵘ` context -/

section Rules

variable {D : Decls} {Δ : NCtx} {Γ : Ctx} {Pi : PCtx}

/-- The outputs of a query are among its arguments. -/
theorem QArgs.outs_sub {sig : List (IO × Ty)} {ū : List Term} (h : QArgs D Δ Γ sig ū) :
    ∀ x, x ∈ Term.varsL (qOuts sig ū) → x ∈ Term.varsL ū := by
  induction h with
  | nil =>
    intro x hx
    exact hx
  | @cons m τ sig u ū _ _ _ ih =>
    intro x hx
    cases m with
    | inp =>
      have hx' : x ∈ Term.varsL (qOuts sig ū) := hx
      exact Term.mem_varsL_cons.mpr (Or.inr (ih x hx'))
    | out =>
      have hx' : x ∈ Term.varsL (u :: qOuts sig ū) := hx
      rcases Term.mem_varsL_cons.mp hx' with h | h
      · exact Term.mem_varsL_cons.mpr (Or.inl h)
      · exact Term.mem_varsL_cons.mpr (Or.inr (ih x h))

/-- Lemma 5(a) with the signature of the query made explicit. -/
theorem lemma5_a_sig {p : PredSym} {ū : List Term} {sig : List (IO × Ty)} (hU : Γ.AllU)
    (hs : HasPredSig D p sig) (ha : QArgs D Δ Γ sig ū) :
    WellModed D Δ ū (sig.map Prod.snd) (rootBranch p ū) := by
  have hq : Query D Δ Γ p ū (Γ.mark (Term.varsL (qOuts sig ū))) := ⟨sig, hs, ha, rfl⟩
  exact ⟨⟨fun x => x ∈ Term.varsL ū, Γ, hU, .call hq (.nil hq.vars_ground), TyL.of_qargs ha,
    fun _ hx => hx⟩, Subst.empty, (Term.substL_empty ū).symm⟩

/-- The answer substitution of a ground, typed instance of `tup(ū)` is
admissible for the context of the query, and the continuation context
`Γ ⊕ g(out(ū))` is all-`ᵘ` again after it ((U3)). -/
theorem answer_adm (hmgu : MguTyped D) {sig : List (IO × Ty)} {ū r : List Term} {η : Subst}
    (hU : Γ.AllU) (ha : QArgs D Δ Γ sig ū) (hrc : ∀ x, x ∉ Term.varsL r)
    (hrt : TyL D Δ Ctx.empty r (sig.map Prod.snd)) (hη : IsMgu η ū r) :
    Admissible D Δ (Γ.mark (Term.varsL (qOuts sig ū))) η ∧
      ((Γ.mark (Term.varsL (qOuts sig ū))).act η).AllU := by
  have hadm : Admissible D Δ Γ η :=
    hη.admissible hmgu (TyL.of_qargs ha) (hrt.of_no_vars hrc Γ)
  refine ⟨hadm.mark _, U3_vars hU (fun x hx => ?_)⟩
  exact List.eq_nil_iff_forall_not_mem.mpr (lemma5_d_subst hrc hη x (ha.outs_sub x hx))

/-- The instance of the template under an answer substitution is a value of
the template type. -/
theorem template_value (hmgu : MguTyped D) {sig : List (IO × Ty)} {ū r : List Term}
    {η : Subst} {tm : Term} {τ : Ty} (hU : Γ.AllU) (ha : QArgs D Δ Γ sig ū)
    (ht : HasTy D Δ (Γ.mark (Term.varsL (qOuts sig ū))) tm τ)
    (hg : (Γ.mark (Term.varsL (qOuts sig ū))).gr tm) (hrc : ∀ x, x ∉ Term.varsL r)
    (hrt : TyL D Δ Ctx.empty r (sig.map Prod.snd)) (hη : IsMgu η ū r) :
    HasTy D Δ Ctx.empty (tm.subst η) τ := by
  obtain ⟨hadm, hU'⟩ := answer_adm hmgu hU ha hrc hrt hη
  have h₁ := F1 hadm ht
  have h₂ : (tm.subst η).vars = [] := hU'.gr_closed (F2 hadm hg)
  exact h₁.of_no_vars (fun x hx => by rw [h₂] at hx; cases hx) Ctx.empty

/-- (R-EXISTS). The variable is fresh for the process only; the context is
first restricted to the variables of the process (strengthening). -/
theorem typed_ex_step {x : Var} {τ : Ty} {Q : Proc} {x' : Var} (hU : Γ.AllU)
    (hty : Typed D VSet.empty Γ Δ Pi (.ex x τ Q)) (h₁ : x' ≠ x) (h₂ : x' ∉ Q.vars) :
    ∃ Γ' : Ctx, Γ'.AllU ∧ Typed D VSet.empty Γ' Δ Pi (Q.subst (Subst.single x (.var x'))) := by
  let ks : List Var := (Proc.ex x τ Q).vars
  have htyr : Typed D VSet.empty (Γ.restrictL ks) Δ Pi (.ex x τ Q) :=
    hty.restrictL (fun y hy => hy) (fun y hy => False.elim hy)
  have hx'ks : x' ∉ ks := by
    intro hm
    have hm' : x' ∈ x :: Q.vars := hm
    rcases List.mem_cons.mp hm' with e | e
    · exact h₁ e
    · exact h₂ e
  have hx'Γ : Γ.restrictL ks x' = none := Ctx.restrictL_of_not_mem hx'ks
  cases htyr with
  | ex hx hpx hQ =>
    have hle : (Γ.restrictL ks).Le ((Γ.restrictL ks).ext x' τ .u) := Ctx.le_ext hx'Γ τ .u
    have hθ : SubstTyped D Δ ((Γ.restrictL ks).ext x τ .u) (Subst.single x (.var x'))
        ((Γ.restrictL ks).ext x' τ .u) :=
      SubstTyped.single hle (.var (Ctx.ext_same _ _ _ _)) (fun e => by cases e)
    have hbv : ∀ y, y ∈ Q.bv → ((Γ.restrictL ks).ext x' τ .u) y = none := by
      intro y hy
      have hyx' : y ≠ x' := fun e => h₂ (by rw [← e]; exact Proc.mem_vars_of_mem_bv hy)
      rw [Ctx.ext_other _ _ hyx']
      exact (Ctx.ext_eq_none (hQ.bv_fresh y hy)).1
    exact ⟨_, (hU.restrictL).ext x' τ, (hQ.subst_gen hθ hbv).congr_obl (VSet.empty_act _)⟩

/-- (R-UNIFY): Lemma 1 and (U2). -/
theorem typed_unify_step (hmgu : MguTyped D) {t₁ t₂ : Term} {Q : Proc} {θ : Subst}
    (hU : Γ.AllU) (hty : Typed D VSet.empty Γ Δ Pi (.act (.unify t₁ t₂) Q))
    (hθ : IsMgu θ [t₁] [t₂]) :
    ∃ Γ' : Ctx, Γ'.AllU ∧ Typed D VSet.empty Γ' Δ Pi (Q.subst θ) := by
  cases hty with
  | unify h₁ h₂ hQ =>
    have hadm : Admissible D Δ Γ θ :=
      hθ.admissible hmgu (TyL.cons h₁ .nil) (TyL.cons h₂ .nil)
    exact ⟨_, U2 hU hθ.unif_single,
      (lemma1 (hadm.markEq t₁ t₂) hQ).congr_obl (VSet.empty_act _)⟩

/-- A value for a binder (R-RECV, R-IN, R-WAIT-READY). -/
theorem typed_value_step {x : Var} {τ : Ty} {m : Mode} {v : Term} {Q : Proc}
    (hQ : Typed D VSet.empty (Γ.ext x τ m) Δ Pi Q) (hv : HasTy D Δ Ctx.empty v τ) :
    Typed D VSet.empty Γ Δ Pi (Q.subst (Subst.single x v)) :=
  (lemma1_value hQ hv).congr_obl (fun _ => ⟨fun h => h.1, fun h => False.elim h⟩)

/-- (R-ONCE-YES), (R-IF-YES): the continuation under the answer substitution. -/
theorem typed_answer_step {P : Program} (hP : P.Ok) (hmgu : MguTyped P.D) {Δ : NCtx}
    {Γ Γ₁ : Ctx} {Pi : PCtx} {p : PredSym} {ū r : List Term} {Ξ : Stack} {Y : List Subst}
    {θ : Subst} {Q : Proc} (hU : Γ.AllU) (hq : Query P.D Δ Γ p ū Γ₁)
    (htrav : Trav P p ū ((r, .nil) :: Ξ, Y)) (hθ : IsMgu θ ū r)
    (hQ : Typed P.D VSet.empty Γ₁ Δ Pi Q) :
    ∃ Γ' : Ctx, Γ'.AllU ∧ Typed P.D VSet.empty Γ' Δ Pi (Q.subst θ) := by
  obtain ⟨sig, hs, ha, e⟩ := hq
  have hinv := Trav.inv hP hmgu (lemma5_a_sig hU hs ha) htrav
  have hans := lemma5_d_answer (hinv.1 (r, .nil) (List.mem_cons.mpr (Or.inl rfl)))
  obtain ⟨hadm, hU'⟩ := answer_adm hmgu hU ha hans.1 hans.2 hθ
  rw [e] at hQ
  exact ⟨_, hU', (lemma1 hadm hQ).congr_obl (VSet.empty_act _)⟩

/-- The destination of an `all` form unified with a set value of the template
type: Lemma 1 and (U3). -/
theorem typed_set_dest (hmgu : MguTyped D) {d : Term} {τ : Ty} {ws : List Term} {θ : Subst}
    {Q : Proc} (hU : Γ.AllU) (hd : HasTy D Δ Γ d (.set τ)) (hnf : τ.NameFree D)
    (hws : ∀ v, v ∈ ws → HasTy D Δ Ctx.empty v τ) (hθ : IsMgu θ [d] [.setv ws])
    (hQ : Typed D VSet.empty (Γ.mark d.vars) Δ Pi Q) :
    ∃ Γ' : Ctx, Γ'.AllU ∧ Typed D VSet.empty Γ' Δ Pi (Q.subst θ) := by
  have hs : HasTy D Δ Γ (.setv ws) (.set τ) := .set hws hnf
  have hadm : Admissible D Δ Γ θ := hθ.admissible hmgu (TyL.cons hd .nil) (TyL.cons hs .nil)
  have hsc : ∀ x, x ∉ (Term.setv ws).vars := by
    intro x hx
    have hx' : x ∈ Term.varsL ws := hx
    obtain ⟨v, hv, hxv⟩ := Term.mem_varsL.mp hx'
    rw [(hws v hv).closed] at hxv
    cases hxv
  have e : d.subst θ = Term.setv ws := by
    rw [hθ.unif_single]
    exact Term.subst_eq_self (fun x hx => absurd hx (hsc x))
  refine ⟨_, U3_vars hU (fun x hx => ?_), (lemma1 (hadm.mark _) hQ).congr_obl (VSet.empty_act _)⟩
  refine List.eq_nil_iff_forall_not_mem.mpr (fun z hz => ?_)
  have hz' : z ∈ (d.subst θ).vars := (Term.mem_vars_subst d).mpr ⟨x, hx, hz⟩
  rw [e] at hz'
  exact hsc z hz'

/-- (R-ALL-DONE): the collected set is a set value of the template type. -/
theorem typed_all_done {P : Program} (hP : P.Ok) (hmgu : MguTyped P.D) {Δ : NCtx} {Γ : Ctx}
    {Pi : PCtx} {d tm : Term} {p : PredSym} {ū : List Term} {Q : Proc} {Y : List Subst}
    {A : List Term} {s : Term} {θ : Subst} (hU : Γ.AllU)
    (hty : Typed P.D VSet.empty Γ Δ Pi (.act (.all .dfs d tm p ū) Q))
    (htrav : Trav P p ū ([], Y)) (hA : ∀ v, v ∈ A ↔ ∃ η, η ∈ Y ∧ v = tm.subst η)
    (hs : SetOf P (fun v => v ∈ A) s) (hθ : IsMgu θ [d] [s]) :
    ∃ Γ' : Ctx, Γ'.AllU ∧ Typed P.D VSet.empty Γ' Δ Pi (Q.subst θ) := by
  cases hty with
  | all hq ht hg hd hnf _ hQ =>
    obtain ⟨sig, hsig, ha, e⟩ := hq
    have hinv := Trav.inv hP hmgu (lemma5_a_sig hU hsig ha) htrav
    obtain ⟨ws, es, _, hws⟩ := hs
    rw [es] at hθ
    rw [e] at ht hg
    refine typed_set_dest hmgu hU hd hnf (fun v hv => ?_) hθ hQ
    obtain ⟨η, hη, ev⟩ := (hA v).mp ((hws v).mp hv)
    obtain ⟨r, hmg, hrc, hrt⟩ := hinv.2 η hη
    rw [ev]
    exact template_value hmgu hU ha ht hg hrc hrt hmg

/-- (R-GPU-ALL), (R-TAB-ALL): `ext(p)` consists of tuples of constants. -/
theorem typed_bulk_all {P : Program} (hP : P.Ok) (hmgu : MguTyped P.D) {Δ : NCtx} {Γ : Ctx}
    {Pi : PCtx} {kd : AllKind} {d tm : Term} {p : Ref} {ū : List Term} {Q : Proc} {s : Term}
    {θ : Subst} (hU : Γ.AllU)
    (hty : Typed P.D VSet.empty Γ Δ Pi (.act (.all kd d tm (.user p) ū) Q))
    (hs : SetOf P (BulkAns P tm p.sym ū) s) (hθ : IsMgu θ [d] [s]) :
    ∃ Γ' : Ctx, Γ'.AllU ∧ Typed P.D VSet.empty Γ' Δ Pi (Q.subst θ) := by
  cases hty with
  | all hq ht hg hd hnf _ hQ =>
    obtain ⟨sig, hsig, ha, e⟩ := hq
    obtain ⟨ws, es, _, hws⟩ := hs
    rw [es] at hθ
    rw [e] at ht hg
    refine typed_set_dest hmgu hU hd hnf (fun v hv => ?_) hθ hQ
    obtain ⟨ā, η, hā, hmg, ev⟩ := (hws v).mp hv
    have hāt : TyL P.D NCtx.empty Ctx.empty ā (sig.map Prod.snd) := hP.bulkTyped p sig ā hsig hā
    have hāc : ∀ x, x ∉ Term.varsL ā := fun x hx => hāt.vars_dom x hx rfl
    have hāΔ : TyL P.D Δ Ctx.empty ā (sig.map Prod.snd) :=
      hāt.weaken_names (fun n σ hn => by rw [NCtx.empty_apply] at hn; cases hn)
    rw [ev]
    exact template_value hmgu hU ha ht hg hāc hāΔ hmg

/-- (R-PROC): Lemma 4(iv), after restricting the context to the variables of
the task, for which the variant is fresh. -/
theorem typed_proc_step {P : Program} (hP : P.Ok) {Δ : NCtx} {Γ : Ctx} {Pi : PCtx} {q : Ref}
    {es : List Actual} {Q : Proc} {ys : List Var} {B : Proc} (hw : World P.D Δ) (hU : Γ.AllU)
    (hty : Typed P.D VSet.empty Γ Δ Pi (.act (.call q es) Q)) (hv : P.procVariant q ys B)
    (hfr : ∀ z, z ∈ ys ++ B.vars → z ∉ (Proc.act (.call q es) Q).vars)
    (hpv : ∀ y, Pi (.pvar y) = none)
    (hbn : ∀ c, c ∈ B.bn → Δ c = none ∧ Pi (.fut c) = none ∧ c ∉ Q.bn) :
    ∃ Γ' : Ctx, Γ'.AllU ∧ Typed P.D VSet.empty Γ' Δ Pi (expand ys B es Q) := by
  obtain ⟨sig, hsig, hclause⟩ := hP.procOk q ys B hv
  let ks : List Var := (Proc.act (.call q es) Q).vars
  have htyr : Typed P.D VSet.empty (Γ.restrictL ks) Δ Pi (.act (.call q es) Q) :=
    hty.restrictL (fun y hy => hy) (fun y hy => False.elim hy)
  have hfrΓ : ∀ z, z ∈ ys ++ B.vars → Γ.restrictL ks z = none := fun z hz =>
    Ctx.restrictL_of_not_mem (hfr z hz)
  refine ⟨Γ.restrictL ks, hU.restrictL, lemma4_iv hw hsig hclause ?_ ?_ hbn htyr⟩
  · intro y hy
    exact ⟨hfrΓ y (List.mem_append.mpr (Or.inl hy)), hpv y⟩
  · intro x hx
    have hxv : x ∈ ys ++ B.vars :=
      List.mem_append.mpr (Or.inr (Proc.mem_vars_of_mem_bv hx))
    refine ⟨hfrΓ x hxv, hpv x, fun hxQ => hfr x hxv ?_⟩
    show x ∈ (Action.call q es).vars ++ Q.vars
    exact List.mem_append.mpr (Or.inr (Proc.mem_vars_of_mem_bv hxQ))

end Rules

end StreamLog
