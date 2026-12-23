/-
StreamLog v0.13, Corollary 1.1: cases of the mechanization's own for the tracked calls of
`Track13`, before the proof of the corollary for v0.13 (`Corollary11v13`).

* C11-1: a call that receives a message with a capability, uses the capability and returns.
  The value part of `[x ↦ v, p ↦ φ!]` reaches the tuple and the continuation, the capability
  part the body only; the call returns with the tuple `⟨7⟩`.
* C11-2: the last claim needs that the continuation has no free promise variable, which a part
  of a task never has: with one, `▹` and the substitution of a receive do not commute.
* C11-3: a call in a marked group does not return: its only step is R-KILL.
* C11-4: a call that receives at the end of a stream fails and does not return; one that reads
  the end with `on` returns, and its tuple is unchanged.
-/
import StreamLog.Track13
import StreamLog.RegressionDyn13

namespace StreamLog

namespace RC11

open Fx RD13

def p : Var := 1
def z : Var := 2
def seven : Term := .const (.int 7)
def zero : Term := .const (.int 0)

/-- The continuation `(z = 7) . 0`, with the entry variable `z`. -/
def Pc : Proc := .act (.unify (.var z) seven) .nil

/-! ### C11-1 -/

/-- `c⁻(x ; p) . (p := 0) . (z = x) . 0` -/
def B₀' : Proc := .act (.bind (.pvar p) zero) (.act (.unify (.var z) (.var x)) .nil)
def B₀ : Proc := .recvc (.name cm) x [p] B₀'
def B₁ : Proc := .act (.bind (.fut φ) zero) (.act (.unify (.var z) seven) .nil)
def B₂ : Proc := .act (.unify (.var z) seven) .nil

def m : Msg := ⟨seven, [φ]⟩
def mb : MBox := ⟨[m], 1, none, some (cp, cm)⟩
def Φ₀ : FStore := setAt (fun _ => none) φ (some .unbound)
def S₀ : State13 := st Φ₀ mb ⟨rep [z] Pc [.var z] B₀, .run⟩

/-- The receive on the body, and on the represented process. -/
example : BStep13 P13 S₀ (Others13 S₀ 0) ⟨B₀, .run⟩ .tau (Subst.single x seven) [] [] S₀.Φ
    (setAt S₀.M c (some { mb with q := [] })) ⟨B₁, .run⟩ :=
  .recv (B := B₀') (x := x) (k := cm) (m := m) (mb := mb) (ys := [p]) rfl rfl
    (Or.inr ⟨cp, rfl⟩) rfl

example : recvCont x [p] m (B₀' ▹ Pc) =
    rep [z] Pc (Term.substL (Subst.single x seven) [.var z]) B₁ := rfl

theorem mgu_z : IsMgu (Subst.single z seven) [.var z] [seven] :=
  IsMgu.bind (by simp [seven, Term.vars])

theorem not_doomed' {S : State13} (h : S.grp 0 = none) : ¬ Doomed S 0 := by
  rintro ⟨_, _, _, hg, _⟩
  rw [h] at hg
  cases hg

/-- The call returns: the task stands at `(7 = 7) . 0`, with the tuple `⟨7⟩`. -/
example : ∃ S', TExec13 P13 0 [z] Pc S₀ [.var z] B₀ S' [seven] .nil ∧
    S'.T 0 = some ⟨.act (.unify seven seven) .nil, .run⟩ := by
  let S₁' : State13 := { S₀ with
    M := setAt S₀.M c (some { mb with q := [] }),
    T := setAt S₀.T 0 (some ⟨rep [z] Pc [.var z] B₁, .run⟩) }
  have hΦ : (settle S₁').Φ φ = some .unbound := by
    rw [settle_Φ_keep]
    · rfl
    · rintro ⟨g, ge, hg, _⟩; cases hg
    · rintro ⟨n, mb', m', hM, _, hm, _⟩
      have hM' : setAt S₀.M c (some { mb with q := [] }) n = some mb' := hM
      by_cases hn : n = c
      · rw [hn, setAt_same] at hM'
        cases hM'
        exact absurd hm List.not_mem_nil
      · rw [setAt_other _ _ hn] at hM'
        exact absurd (setAt_some (f := fun _ => none) (fun _ => rfl) hM').1 hn
  refine ⟨_, .own ⟨S₁', .local (θ := Subst.single x seven) (B' := B₁) rfl (not_doomed' rfl)
      (.recv (B := B₀') (x := x) (k := cm) (m := m) (mb := mb) (ys := [p]) rfl rfl
        (Or.inr ⟨cp, rfl⟩) rfl)
      (.recv (Q := rep [z] Pc [.var z] B₀') (x := x) (k := cm) (m := m) (mb := mb) (ys := [p])
        rfl rfl (Or.inr ⟨cp, rfl⟩) rfl) (fun _ h => absurd h List.not_mem_nil),
      rfl⟩
    (.own ⟨_, .local (θ := Subst.empty) (B' := B₂) rfl (not_doomed' rfl)
      (.bind hΦ rfl) (.bind hΦ rfl) (fun _ h => absurd h List.not_mem_nil), rfl⟩
    (.own ⟨_, .local (θ := Subst.single z seven) (B' := .nil) rfl (not_doomed' rfl)
      (.unify mgu_z) (.unify mgu_z) (fun _ h => absurd h List.not_mem_nil), rfl⟩ .refl)), rfl⟩

/-! ### C11-2 -/

/-- With a free promise variable in the continuation the receive would capture it. -/
example : ∃ Q : Proc, Cap.pvar p ∈ Q.fcaps ∧
    recvCont x [p] m (.nil ▹ Q) ≠ recvCont x [p] m .nil ▹ Q.subst (Subst.single x m.v) := by
  refine ⟨.act (.bind (.pvar p) zero) .nil, List.mem_cons_self, fun h => ?_⟩
  have h' : Proc.act (.bind (.fut φ) zero) .nil = Proc.act (.bind (.pvar p) zero) .nil := h
  injection h' with h' _
  injection h' with h' _
  cases h'

/-! ### C11-3 -/

/-- The call in a group that has failed. -/
def S₃ : State13 :=
  ⟨fun _ => none, fun _ => none, one ⟨rep [z] Pc [.var z] (.act (.unify (.var z) seven) .nil), .run⟩,
    setAt (fun _ => none) 0 (some ⟨none, ψ, some .fail⟩), fun _ => some 0⟩

theorem doomed₃ : Doomed S₃ 0 := ⟨0, ⟨none, ψ, some .fail⟩, .fail, rfl, rfl, rfl⟩

example : ∀ ℓ S', TStep13 P13 S₃ ℓ 0 S' → ℓ = .tau ∧ S'.T 0 = none := by
  rintro ℓ S' ⟨S'', h, rfl⟩
  cases h with
  | «local» _ hd _ => exact absurd doomed₃ hd
  | done _ hd => exact absurd doomed₃ hd
  | par _ hd => exact absurd doomed₃ hd
  | spawn _ hd => exact absurd doomed₃ hd
  | group _ hd => exact absurd doomed₃ hd
  | error _ hd => exact absurd doomed₃ hd
  | caught _ hd => exact absurd doomed₃ hd
  | wakeDoomed hT hs _ =>
    cases hT
    rcases hs with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
  | kill _ _ _ => exact ⟨rfl, setAt_same S₃.T 0 none⟩

/-! ### C11-4 -/

def mbE : MBox := ⟨[], 1, none, some (cp, cm)⟩

/-- A task that holds only `c⁻` leaves the channel closed. -/
theorem closed_of {Q : Proc} {s : Status} (hQ : ∀ n, n ∈ Q.fn → n = cm) :
    Closed (st (fun _ => none) mbE ⟨Q, s⟩) c := by
  have h : ∀ n, Reach (st (fun _ => none) mbE ⟨Q, s⟩) n → n = cm := by
    intro n h
    induction h with
    | proc hT hn => rw [one_some hT] at hn; exact hQ _ hn
    | fut _ hΦ _ _ => cases hΦ
    | msgC _ hM hm _ _ => cases st_M hM; exact absurd hm List.not_mem_nil
    | msgM _ hM _ hm _ _ => cases st_M hM; exact absurd hm List.not_mem_nil
  exact ⟨mbE, rfl, fun hc => absurd (h c hc) (by decide),
    fun cp' cm' he hc => by cases he; exact absurd (h cp hc) (by decide)⟩

/-- `c⁻(x) . (z = x) . 0`, then `(z = 7) . 0`: at the end of the stream the task raises
`closed`, and no rule rewrites it. -/
def B₄ : Proc := .act (.recv (.name cm) x) (.act (.unify (.var z) (.var x)) .nil)
def S₄ : State13 := st (fun _ => none) mbE ⟨rep [z] Pc [.var z] B₄, .run⟩

theorem closed₄ : Closed S₄ c := closed_of (by decide)

example : Raises13 P13 S₄ ⟨rep [z] Pc [.var z] B₄, .run⟩ .closed :=
  .recvEnd (k := cm) rfl rfl (Or.inr ⟨cp, cm, rfl, Or.inr rfl⟩) rfl closed₄ rfl

example : ∀ ℓ θ zs ns Φ' M' t',
    ¬ BStep13 P13 S₄ (Others13 S₄ 0) ⟨B₄, .run⟩ ℓ θ zs ns Φ' M' t' := by
  intro ℓ θ zs ns Φ' M' t' h
  cases h with
  | send hv => cases hv
  | sendBlk hv => cases hv
  | out hv => cases hv
  | recv hv hM _ hq =>
    cases st_M hM
    cases hq
  | recvEmpty hv hM hb _ hn =>
    have e := (setAt_some (f := fun _ => none) (n := c) (a := mbE) (fun _ => rfl) hM).1
    subst e
    exact hn closed₄
  | inp hv he _ =>
    cases hv
    cases he
  | query hq => cases hq

/-- `on c⁻(x) { (z = x) . 0 } else { 0 }`: the end is read, the call returns with `⟨z⟩`. -/
def B₅ : Proc := .on (.name cm) x [] (.act (.unify (.var z) (.var x)) .nil) .nil
def S₅ : State13 := st (fun _ => none) mbE ⟨rep [z] Pc [.var z] B₅, .run⟩

theorem closed₅ : Closed S₅ c := closed_of (by decide)

example : ∃ S', TExec13 P13 0 [z] Pc S₅ [.var z] B₅ S' [.var z] .nil ∧
    S'.T 0 = some ⟨Pc, .run⟩ :=
  ⟨_, .own ⟨_, .local (θ := Subst.empty) (B' := .nil) rfl (not_doomed' rfl)
    (.onEnd (k := cm) rfl (Or.inr ⟨cp, cm, rfl, Or.inr rfl⟩) rfl closed₅ rfl)
    (.onEnd (k := cm) rfl (Or.inr ⟨cp, cm, rfl, Or.inr rfl⟩) rfl closed₅ rfl)
    (fun _ h => absurd h List.not_mem_nil), rfl⟩ .refl, rfl⟩

end RC11

end StreamLog
