/-
StreamLog v0.13.8, §4.5: the typing half of R36, before Theorem 1 of v0.13.

The state of B38 after the client's send: `Φ(φ) = None`, no task holds `φ!`, the message
`⟨7 ; φ!⟩` is in the queue of `c`, and the server holds `c⁻`. It is well-typed, with the
message as the owner of `φ!` (`r36_wt`); with tasks as the only owners it would not be: no
task holds `φ!` (`r36_no_task_owner`). Its dynamic half (the server's step abandons `c`,
and settling empties the queue and poisons `φ`) is in `RegressionDyn13`.
-/
import StreamLog.ConfigTyping13
import StreamLog.RegressionDyn13

namespace StreamLog

namespace RD13

namespace R36

open Fx

/-- `c : ch(int ; prom(int))` with its ends, and `φ : fut(int)`. -/
def μ : Ty := .msg int [int]
def Δ₁ : NCtx := (((Δ₀.ext c (.ch μ)).ext cp (.snd μ)).ext cm (.rcv μ)).ext φ (.fut int)

theorem Δ₁_other {n : Name} (h₁ : n ≠ φ) (h₂ : n ≠ cm) (h₃ : n ≠ cp) (h₄ : n ≠ c) :
    Δ₁ n = Δ₀ n := by
  simp [Δ₁, NCtx.ext, h₁, h₂, h₃, h₄]

theorem Φ₀_some {n : Name} {f : FutVal} (h : S.Φ n = some f) : n = φ ∧ f = .unbound :=
  setAt_some (f := fun _ => none) (fun _ => rfl) h

theorem M_some {n : Name} {mb' : MBox} (h : S.M n = some mb') : n = c ∧ mb' = mb :=
  setAt_some (f := fun _ => none) (fun _ => rfl) h

theorem isEnd_iff {n : Name} : S.IsEnd n ↔ n = cp ∨ n = cm := by
  constructor
  · rintro ⟨c', mb', h, cp', cm', he, hn⟩
    obtain ⟨_, rfl⟩ := M_some h
    cases (Option.some.inj he)
    exact hn
  · intro h
    exact ⟨c, mb, rfl, cp, cm, rfl, h⟩

theorem T_some {i : Ident} {t : Task} (h : S.T i = some t) :
    i = 0 ∧ t = ⟨.act (.unify (.name cm) (.name cm)) .nil, .run⟩ :=
  ⟨one_some_i h, one_some h⟩

theorem m_mem {m' : Msg} (h : m' ∈ mb.q) : m' = m := List.mem_singleton.mp h

/-- The first state of R36 is well-typed: the message owns `φ!`. -/
theorem r36_wt : WTW13 P13 Δ₁ S (fun _ => PCtx.empty) where
  finΦ := ⟨[φ], fun n h => by
    cases hn : S.Φ n with
    | none => exact absurd hn h
    | some f => rw [(Φ₀_some hn).1]; exact List.mem_singleton_self _⟩
  finM := ⟨[c], fun n h => by
    cases hn : S.M n with
    | none => exact absurd hn h
    | some mb' => rw [(M_some hn).1]; exact List.mem_singleton_self _⟩
  finT := ⟨[0], fun i h => by
    cases hi : S.T i with
    | none => exact absurd hi h
    | some t => rw [(T_some hi).1]; exact List.mem_singleton_self _⟩
  finG := ⟨[], fun _ h => absurd rfl h⟩
  dom := by
    intro n
    have hΦ : S.Φ n ≠ none ↔ n = φ := ⟨fun h => by
        cases hn : S.Φ n with
        | none => exact absurd hn h
        | some f => exact (Φ₀_some hn).1,
      fun h => by subst h; exact fun e => by cases e⟩
    have hM : S.M n ≠ none ↔ n = c := ⟨fun h => by
        cases hn : S.M n with
        | none => exact absurd hn h
        | some mb' => exact (M_some hn).1,
      fun h => by subst h; exact fun e => by cases e⟩
    rw [hΦ, hM, isEnd_iff]
    by_cases h₁ : n = φ
    · subst h₁; exact ⟨fun _ => Or.inl rfl, fun _ => fun e => by cases e⟩
    by_cases h₂ : n = cm
    · subst h₂; exact ⟨fun _ => Or.inr (Or.inr (Or.inl (Or.inr rfl))), fun _ => fun e => by cases e⟩
    by_cases h₃ : n = cp
    · subst h₃; exact ⟨fun _ => Or.inr (Or.inr (Or.inl (Or.inl rfl))), fun _ => fun e => by cases e⟩
    by_cases h₄ : n = c
    · subst h₄; exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => fun e => by cases e⟩
    rw [Δ₁_other h₁ h₂ h₃ h₄]
    constructor
    · intro h; exact Or.inr (Or.inr (Or.inr h))
    · rintro (h | h | (h | h) | h)
      · exact absurd h h₁
      · exact absurd h h₄
      · exact absurd h h₃
      · exact absurd h h₂
      · exact h
  disj := fun n h => by
    cases hn : S.M n with
    | none => exact absurd hn h
    | some mb' => rw [(M_some hn).1]; rfl
  agree := fun n σ h => by
    have h' : Δ₀ n = some σ := h
    by_cases h₁ : n = φ
    · subst h₁; cases h'
    by_cases h₂ : n = cm
    · subst h₂; cases h'
    by_cases h₃ : n = cp
    · subst h₃; cases h'
    by_cases h₄ : n = c
    · subst h₄; cases h'
    rw [Δ₁_other h₁ h₂ h₃ h₄]; exact h'
  store := fun φ' f h => by
    obtain ⟨rfl, rfl⟩ := Φ₀_some h
    exact ⟨int, rfl, fun v e => by cases e⟩
  mbox := fun c' mb' h => by
    obtain ⟨rfl, rfl⟩ := M_some h
    refine ⟨int, [int], rfl, by decide, ?_, ?_⟩
    · intro cp' cm' he
      cases (Option.some.inj he)
      exact ⟨rfl, rfl⟩
    · intro m' hm
      rw [m_mem hm]
      refine ⟨.const (by constructor), by decide, rfl, ?_⟩
      intro φ' σ hz
      rw [show m.caps.zip [int] = [(φ, int)] from rfl, List.mem_singleton] at hz
      cases hz
      rfl
  grpTop := fun _ _ h => by cases h
  grpMember := fun _ _ h => by cases h
  grpCap := fun _ _ h => by cases h
  grpOfTask := fun _ _ _ _ h => by cases h
  grpMarked := fun _ _ _ _ _ h => by cases h
  tasks := fun i t h => by
    obtain ⟨_, rfl⟩ := T_some h
    refine ⟨⟨Ctx.empty, (fun _ _ _ h => by cases h), ?_⟩, trivial, (fun _ _ e => by cases e)⟩
    exact .unify (.rcvEnd rfl) (.rcvEnd rfl) (.nil (fun _ h => h.elim) (fun _ => rfl))
  empty := fun _ _ _ => rfl
  pvar := fun _ _ => rfl
  taskOwn := fun _ _ _ h => by cases h
  msgOwn := fun φ' ⟨c', mb', m', h, hm, hφ⟩ => by
    obtain ⟨rfl, rfl⟩ := M_some h
    rw [m_mem hm] at hφ
    rw [List.mem_singleton.mp hφ]
    rfl
  grpOwn := fun _ ⟨_, _, h, _⟩ => by cases h
  owned := fun φ' h => by
    obtain ⟨rfl, _⟩ := Φ₀_some h
    exact Or.inr (Or.inl ⟨c, mb, m, rfl, List.mem_cons_self, List.mem_cons_self⟩)
  tt := fun _ _ _ _ h => absurd rfl h
  tm := fun _ _ h => absurd rfl h
  tg := fun _ _ h => absurd rfl h
  mg := fun _ _ ⟨_, _, h, _⟩ => by cases h
  mm := fun c₁ c₂ mb₁ mb₂ k₁ k₂ m₁ m₂ _ h₁ hk₁ _ h₂ hk₂ _ => by
    obtain ⟨rfl, rfl⟩ := M_some h₁
    obtain ⟨rfl, rfl⟩ := M_some h₂
    refine ⟨rfl, ?_⟩
    have e₁ : k₁ = 0 := by
      cases k₁ with
      | zero => rfl
      | succ k => cases hk₁
    have e₂ : k₂ = 0 := by
      cases k₂ with
      | zero => rfl
      | succ k => cases hk₂
    rw [e₁, e₂]
  gg := fun _ _ _ _ h => by cases h
  drained := fun c' mb' h ⟨mb'', h'', _, hcm⟩ => by
    obtain ⟨rfl, rfl⟩ := M_some h
    obtain ⟨_, rfl⟩ := M_some h''
    exact absurd (.proc (i := 0) rfl (by decide)) (hcm cp cm rfl)

/-- With tasks as the only owners the equation fails: `φ` is unbound and no task holds
`φ!`, whatever the promise contexts of the tasks, as long as they are typed with the
server's process, which mentions no capability. -/
theorem r36_no_task_owner (Pis : Ident → PCtx)
    (hty : ∀ i t, S.T i = some t → ∃ Γ, Typed P13.D VSet.empty Γ Δ₁ (Pis i) t.proc)
    (hemp : ∀ i, S.T i = none → ∀ w, Pis i w = none) :
    S.Φ φ = some .unbound ∧ ∀ i, Pis i (.fut φ) = none := by
  refine ⟨rfl, fun i => ?_⟩
  cases hi : S.T i with
  | none => exact hemp i hi _
  | some t =>
    obtain ⟨_, rfl⟩ := T_some hi
    obtain ⟨Γ, h⟩ := hty i _ hi
    have h3 := lemma2_iii h (.fut φ)
    have hn : Cap.fut φ ∉ (Proc.act (.unify (.name cm) (.name cm)) .nil).fcaps := by decide
    cases hp : Pis i (.fut φ) with
    | none => rfl
    | some τ => exact absurd (h3.mpr (by rw [hp]; exact Option.some_ne_none _)) hn

/-- The receive forms read a payload, never a message type. With `c : ch(int ; prom(int))`,
neither `c(x).P` (read as `c(x ; )`) nor `c(x ; ).P` is typed: a message type `τ ; prom(σ̄)`
with `σ̄` non-empty is not a type a received value has. Without the premise `τ.NotMsg` of
(recv) and (recv) of v0.13 both were typed with `x : int ; prom(int)`, and Theorem 1
failed at R-RECV (found by its proof, 2026-12-18). -/
theorem recv_payload_not_msg {D : Decls} {O : VSet} {Γ : Ctx} {Pi : PCtx} {x : Var}
    {Q : Proc} : ¬ Typed D O Γ Δ₁ Pi (.act (.recv (.name c) x) Q) ∧
      ¬ Typed D O Γ Δ₁ Pi (.recvc (.name c) x [] Q) := by
  have hc : Δ₁ c = some (.ch μ) := by simp [Δ₁, NCtx.ext]; decide
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases h with
    | recv hk _ _ _ hτm _ =>
      cases hk with
      | chan h' => rw [hc] at h'; cases h'; exact hτm int [int] rfl
  · cases h with
    | @recvc _ _ _ _ _ _ τ σs _ hk _ _ _ _ _ hlen hτm _ =>
      have hσ : σs = [] := by cases σs with
        | nil => rfl
        | cons _ _ => simp at hlen
      subst hσ
      rcases hk with hk | hk
      · cases hk with | chan h' => rw [hc] at h'; cases h'; exact hτm int [int] rfl
      · cases hk with | rcvEnd h' => rw [hc] at h'; cases h'

end R36

end RD13

end StreamLog
