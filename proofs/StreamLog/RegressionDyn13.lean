/-
StreamLog v0.13.3, §4.5: the regression cases R35 to R40 about the dynamics of v0.13, as
tests of the definitions of `Dynamic13` before any proof about them. R36's typing half
(the message as the owner of `φ!`) belongs to the configuration typing of v0.13 and comes
with Theorem 1; its dynamic half is here.

* R35: `reach` follows a message only from a reachable receive end; an end that occurs in
  a queue nobody can read keeps the channel neither open nor reachable.
* R36: the step that drops the last receive end abandons the channel, and its settling
  empties the queue and poisons the capability in transit with `dropped`.
* R37: a receiver at a channel whose send ends are unreachable is woken and fails with
  `closed`; one that holds the channel's name is deadlocked, as in v0.12.
* R38: the remaining member of a failed group is doomed: R-WAKE, then R-KILL, are its only
  steps, and the group's future is resolved by the settling of the R-KILL step, not before.
* R39: on a channel that is abandoned but not plainly abandoned both R-SEND and
  R-SEND-GONE apply; on a plainly abandoned one only R-SEND-GONE.
* R40: R-PROC makes a channel of `Ext` reachable that no task held and that the step did not
  allocate: the third case of Lemma 11 (erratum E7).
-/
import StreamLog.Dynamic13
import StreamLog.Regression

namespace StreamLog

namespace RD13

open Fx

/-- No clauses and no tables, over the declarations of the fixture (`Ext`: `src`, `out`). -/
def P13 : Program where
  D := D0
  predVariants := fun _ _ => False
  procVariant := fun _ _ _ => False
  lt := fun _ _ => False
  bulkExt := fun _ _ => False
  interp := fun _ _ => False
  completions := fun _ _ => []

def c : Name := 1
def cp : Name := 2
def cm : Name := 3
def φ : Name := 4
def ψ : Name := 5
def x : Var := 0

def noT : Tasks := fun _ => none
/-- One task, with identity 0. -/
def one (t : Task) : Tasks := setAt noT 0 (some t)

theorem one_some {t t' : Task} {i : Ident} (h : one t i = some t') : t' = t := by
  unfold one setAt at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

theorem one_some_i {t t' : Task} {i : Ident} (h : one t i = some t') : i = 0 := by
  unfold one setAt at h
  split at h
  · assumption
  · cases h

theorem setAt_some {α : Type} {n k : Nat} {a b : α} {f : Nat → Option α} (hf : ∀ j, f j = none)
    (h : setAt f n (some a) k = some b) : k = n ∧ b = a := by
  by_cases hk : k = n
  · subst hk
    rw [setAt_same] at h
    exact ⟨rfl, (Option.some.inj h).symm⟩
  · rw [setAt_other _ _ hk, hf] at h
    cases h

/-- A state with one task, no future, one mailbox at `c` and no group. -/
def st (Φ : FStore) (mb : MBox) (t : Task) : State13 :=
  ⟨Φ, setAt (fun _ => none) c (some mb), one t, fun _ => none, fun _ => none⟩

theorem not_doomed {Φ : FStore} {mb : MBox} {t : Task} {i : Ident} : ¬ Doomed (st Φ mb t) i :=
  fun ⟨_, _, _, h, _⟩ => by cases h

theorem st_M {Φ : FStore} {mb mb' : MBox} {t : Task} {n : Name}
    (h : (st Φ mb t).M n = some mb') : mb' = mb :=
  (setAt_some (f := fun _ => none) (fun _ => rfl) h).2

/-! ### R35 -/

namespace R35

/-- `box(c⁺)` -/
def m : Msg := ⟨.con "box" [.name cp], []⟩
def mb : MBox := ⟨[m], 1, none, some (cp, cm)⟩
/-- `⟨c⁻(x) . 0, run⟩` -/
def S₁ : State13 := st (fun _ => none) mb ⟨.act (.recv (.name cm) x) .nil, .run⟩
/-- `⟨0, run⟩` -/
def S₂ : State13 := st (fun _ => none) mb ⟨.nil, .run⟩

theorem reach_cm : Reach S₁ cm := .proc (i := 0) rfl (by decide)
/-- The receive end is reachable, hence the message, hence `c⁺`. -/
theorem reach_cp : Reach S₁ cp := .msgM (c := c) reach_cm rfl rfl List.mem_cons_self (by decide)

example : ¬ Closed S₁ c := fun ⟨mb', h, _, hcp⟩ => by
  cases (Option.some.inj h : mb = mb')
  exact hcp cp cm rfl reach_cp
example : ¬ Abandoned S₁ c := fun ⟨mb', h, _, hcm⟩ => by
  cases (Option.some.inj h : mb = mb')
  exact hcm cp cm rfl reach_cm

/-- With the task at `0` no name is reachable. -/
theorem no_reach (n : Name) : ¬ Reach S₂ n := by
  intro h
  induction h with
  | proc hT hn =>
    rw [one_some hT] at hn
    exact absurd hn List.not_mem_nil
  | fut _ hΦ _ _ => cases hΦ
  | msgC _ _ _ _ ih => exact ih
  | msgM _ _ _ _ _ ih => exact ih

theorem closed : Closed S₂ c := ⟨mb, rfl, no_reach c, fun _ _ _ => no_reach _⟩
theorem abandoned : Abandoned S₂ c := ⟨mb, rfl, no_reach c, fun _ _ _ => no_reach _⟩
/-- `c⁺` still occurs in the state: counting occurrences would keep the channel open. -/
example : Occurs S₂ cp := .msg (c := c) rfl List.mem_cons_self (by decide)

open Classical in
/-- Settling empties the queue. -/
example : (settle S₂).M c = some { mb with q := [] } := by
  have e : (settle S₂).M c = some (if Abandoned S₂ c then { mb with q := [] } else mb) := rfl
  rw [e]
  split
  · rfl
  · exact absurd abandoned ‹_›

end R35

/-! ### R36 -/

namespace R36

/-- `⟨7 ; φ!⟩` in the queue of `c`; the server holds `c⁻`. -/
def m : Msg := ⟨lit 7, [φ]⟩
def mb : MBox := ⟨[m], 1, none, some (cp, cm)⟩
def Φ₀ : FStore := setAt (fun _ => none) φ (some .unbound)
/-- the server `(c⁻ = c⁻) . 0`, about to drop its receive end -/
def S : State13 := st Φ₀ mb ⟨.act (.unify (.name cm) (.name cm)) .nil, .run⟩

theorem mgu_refl : IsMgu Subst.empty [.name cm] [.name cm] where
  unif := rfl
  mg := fun _ _ _ => rfl
  dom := fun _ h => absurd rfl h
  rng := fun _ _ h => by cases h

/-- The state the rule gives: the server is at `0`. -/
def S'' : State13 := { S with T := setAt S.T 0 (some ⟨Proc.nil.subst Subst.empty, .run⟩) }

theorem step : Rule13 P13 S .tau 0 S'' :=
  .local rfl not_doomed (.unify mgu_refl)

theorem no_reach (n : Name) : ¬ Reach S'' n := by
  intro h
  induction h with
  | @proc i t n' hT hn =>
    have hT' : setAt (one ⟨.act (.unify (.name cm) (.name cm)) .nil, .run⟩) 0
        (some ⟨Proc.nil.subst Subst.empty, .run⟩) i = some t := hT
    by_cases hi : i = 0
    · subst hi
      rw [setAt_same] at hT'
      cases (Option.some.inj hT')
      exact absurd hn List.not_mem_nil
    · rw [setAt_other _ _ hi] at hT'
      exact absurd (one_some_i hT') hi
  | @fut φ' v n' _ hΦ _ _ =>
    have hΦ' : (setAt (fun _ => none) φ (some FutVal.unbound) φ' : Option FutVal) =
        some (FutVal.val v) := hΦ
    by_cases e : φ' = φ
    · subst e; rw [setAt_same] at hΦ'; cases hΦ'
    · rw [setAt_other _ _ e] at hΦ'; cases hΦ'
  | msgC _ _ _ _ ih => exact ih
  | msgM _ _ _ _ _ ih => exact ih

theorem abandoned : Abandoned S'' c := ⟨mb, rfl, no_reach c, fun _ _ _ => no_reach _⟩

open Classical in
/-- Settling, as part of the server's step, empties the queue. -/
example : (settle S'').M c = some { mb with q := [] } := by
  have e : (settle S'').M c = some (if Abandoned S'' c then { mb with q := [] } else mb) := rfl
  rw [e]
  split
  · rfl
  · exact absurd abandoned ‹_›

open Classical in
/-- ... and poisons the capability in transit with `dropped`. -/
example : (settle S'').Φ φ = some (.err .dropped) := by
  have hg : ¬ ∃ g ge, S''.G g = some ge ∧ ge.cap = φ ∧ ¬ HasMember S'' g :=
    fun ⟨_, _, h, _⟩ => by cases h
  have hq : ∃ c' mb' m', S''.M c' = some mb' ∧ Abandoned S'' c' ∧ m' ∈ mb'.q ∧ φ ∈ m'.caps :=
    ⟨c, mb, m, rfl, abandoned, List.mem_cons_self, List.mem_cons_self⟩
  show (if h : ∃ g ge, S''.G g = some ge ∧ ge.cap = φ ∧ ¬ HasMember S'' g then _ else
      if ∃ c' mb' m', S''.M c' = some mb' ∧ Abandoned S'' c' ∧ m' ∈ mb'.q ∧ φ ∈ m'.caps then
        some (FutVal.err .dropped) else S''.Φ φ) = _
  split
  · exact absurd ‹_› hg
  · first | rfl | (split <;> first | rfl | exact absurd hq ‹_›)

end R36

/-! ### R37 -/

namespace R37

def mb : MBox := ⟨[], 1, none, some (cp, cm)⟩
/-- `⟨c⁻(x) . 0, waitc(c)⟩` -/
def S : State13 := st (fun _ => none) mb ⟨.act (.recv (.name cm) x) .nil, .waitc c⟩

theorem reach_only (n : Name) (h : Reach S n) : n = cm := by
  induction h with
  | proc hT hn =>
    rw [one_some hT] at hn
    simpa [Proc.fn, Action.names, Term.names, cm] using hn
  | fut _ hΦ _ _ => cases hΦ
  | msgC _ hM hm _ _ =>
    cases st_M hM; exact absurd hm List.not_mem_nil
  | msgM _ hM _ hm _ _ =>
    cases st_M hM; exact absurd hm List.not_mem_nil

/-- `c⁺` and `c` are unreachable: the channel is closed. -/
theorem closed : Closed S c :=
  ⟨mb, rfl, fun h => absurd (reach_only c h) (by decide),
    fun cp' cm' he h => by
      cases he
      exact absurd (reach_only cp h) (by decide)⟩

/-- So R-WAKE is enabled: the state is not deadlocked. -/
example : ∃ S', Rule13 P13 S .tau 0 S' := ⟨_, .local rfl not_doomed (.wakeC rfl (Or.inr closed))⟩

/-- After the wake the receive raises `closed`: the run ends `err(closed) ✓`. -/
def S₁ : State13 := st (fun _ => none) mb ⟨.act (.recv (.name cm) x) .nil, .run⟩

theorem closed₁ : Closed S₁ c := by
  have h : ∀ n, Reach S₁ n → n = cm := by
    intro n h
    induction h with
    | proc hT hn =>
      rw [one_some hT] at hn
      simpa [Proc.fn, Action.names, Term.names, cm] using hn
    | fut _ hΦ _ _ => cases hΦ
    | msgC _ hM hm _ _ =>
      cases st_M hM; exact absurd hm List.not_mem_nil
    | msgM _ hM _ hm _ _ =>
      cases st_M hM; exact absurd hm List.not_mem_nil
  exact ⟨mb, rfl, fun hc => absurd (h c hc) (by decide),
    fun cp' cm' he hc => by cases he; exact absurd (h cp hc) (by decide)⟩

example : Raises13 P13 S₁ ⟨.act (.recv (.name cm) x) .nil, .run⟩ .closed :=
  .recvEnd (k := cm) rfl rfl (Or.inr ⟨cp, cm, rfl, Or.inr rfl⟩) rfl closed₁ rfl

/-- `⟨c(x) . 0, waitc(c)⟩`: the task holds `c`, the channel is not closed ... -/
def S₂ : State13 := st (fun _ => none) mb ⟨.act (.recv (.name c) x) .nil, .waitc c⟩

theorem not_closed₂ : ¬ Closed S₂ c :=
  fun ⟨_, _, hc, _⟩ => hc (.proc (i := 0) rfl (by decide))

/-- ... and the state is deadlocked, as in v0.12: no rule applies. -/
example : ¬ ∃ ℓ i S', Rule13 P13 S₂ ℓ i S' := by
  rintro ⟨ℓ, i, S', h⟩
  cases h with
  | «local» hT hd hl =>
    obtain rfl := one_some hT
    cases hl with
    | wakeC hM hq =>
      cases (Option.some.inj hM)
      rcases hq with hq | hq
      · exact hq rfl
      · exact not_closed₂ hq
  | done hT => cases one_some hT
  | par hT => cases one_some hT
  | spawn hT => cases one_some hT
  | group hT => cases one_some hT
  | error hT _ hr =>
    obtain rfl := one_some hT
    cases hr
  | caught hT _ hr =>
    obtain rfl := one_some hT
    cases hr
  | wakeDoomed _ _ hd => exact not_doomed hd
  | kill _ _ hd => exact not_doomed hd

end R37

/-! ### R38 -/

namespace R38

/-- The group `0`, marked `fail`, holds `φ!`; its remaining member waits on `ψ`. -/
def ge : GEntry := ⟨none, φ, some .fail⟩
def Φ₀ : FStore := setAt (setAt (fun _ => none) φ (some .unbound)) ψ (some .unbound)
def Q : Proc := .act (.wait (.name ψ) x) (.act (.send (.name out) (.var x)) .nil)
def S : State13 :=
  ⟨Φ₀, fun _ => none, one ⟨Q, .waitf ψ⟩, setAt (fun _ => none) 0 (some ge),
    setAt (fun _ => none) 0 (some 0)⟩

theorem doomed : Doomed S 0 := ⟨0, ge, .fail, rfl, rfl, rfl⟩

/-- The member is doomed: R-WAKE is its only step. -/
example (ℓ : Label13) (i : Ident) (S' : State13) (h : Rule13 P13 S ℓ i S') :
    S' = { S with T := setAt S.T 0 (some ⟨Q, .run⟩) } := by
  cases h with
  | «local» hT hd =>
    have hT' : one ⟨Q, .waitf ψ⟩ _ = some _ := hT
    rw [one_some_i hT'] at hd
    exact absurd doomed hd
  | done hT => cases one_some hT
  | par hT => cases one_some hT
  | spawn hT => cases one_some hT
  | group hT => cases one_some hT
  | error hT _ hr => obtain rfl := one_some hT; cases hr
  | caught hT _ hr => obtain rfl := one_some hT; cases hr
  | wakeDoomed hT _ _ =>
    have hT' : one ⟨Q, .waitf ψ⟩ _ = some _ := hT
    cases one_some hT'
    rw [one_some_i hT']
  | kill hT hs _ =>
    cases one_some hT
    rcases hs with hs | ⟨_, _, hs⟩ <;> cases hs

/-- After the wake, R-KILL removes it. -/
def S₁ : State13 := { S with T := one ⟨Q, .run⟩ }
noncomputable def S₂ : State13 :=
  { S₁ with
    Φ := poison S₁.Φ Q .aborted
    M := markM S₁.M Q .aborted
    T := setAt S₁.T 0 none }

theorem kill : Rule13 P13 S₁ .tau 0 S₂ := .kill rfl (Or.inl rfl) ⟨0, ge, .fail, rfl, rfl, rfl⟩

theorem has_member₁ : HasMember S₁ 0 := ⟨0, _, 0, rfl, rfl, .refl 0⟩

theorem G_some {g : GName} {ge' : GEntry}
    (h : setAt (fun _ => none) 0 (some ge) g = some ge') : g = 0 ∧ ge' = ge :=
  setAt_some (fun _ => rfl) h

open Classical in
/-- Before the member is gone, settling does not resolve `φ` ... -/
example : (settle S₁).Φ φ = some .unbound := by
  have hg : ¬ ∃ g ge', S₁.G g = some ge' ∧ ge'.cap = φ ∧ ¬ HasMember S₁ g := by
    rintro ⟨g, ge', hG, _, hm⟩
    obtain ⟨rfl, _⟩ := G_some hG
    exact hm has_member₁
  have hq : ¬ ∃ c' mb' m', S₁.M c' = some mb' ∧ Abandoned S₁ c' ∧ m' ∈ mb'.q ∧ φ ∈ m'.caps :=
    fun ⟨_, _, _, h, _⟩ => by cases h
  show (if h : ∃ g ge', S₁.G g = some ge' ∧ ge'.cap = φ ∧ ¬ HasMember S₁ g then _ else
      if ∃ c' mb' m', S₁.M c' = some mb' ∧ Abandoned S₁ c' ∧ m' ∈ mb'.q ∧ φ ∈ m'.caps then
        some (FutVal.err .dropped) else S₁.Φ φ) = _
  split
  · exact absurd ‹_› hg
  · first | rfl | (split <;> first | rfl | exact absurd ‹_› hq)

open Classical in
/-- ... the settling of the R-KILL step resolves it with `std::failed(std::fail)`. -/
example : (settle S₂).Φ φ = some (.val (outcomeOf (some .fail))) := by
  have hno : ¬ HasMember S₂ 0 := by
    rintro ⟨i, t, _, hT, _⟩
    have hT' : setAt (one ⟨Q, .run⟩) 0 none i = some t := hT
    by_cases hi : i = 0
    · subst hi; rw [setAt_same] at hT'; cases hT'
    · rw [setAt_other _ _ hi] at hT'; exact hi (one_some_i hT')
  have hg : ∃ g ge', S₂.G g = some ge' ∧ ge'.cap = φ ∧ ¬ HasMember S₂ g :=
    ⟨0, ge, rfl, rfl, hno⟩
  show (if h : ∃ g ge', S₂.G g = some ge' ∧ ge'.cap = φ ∧ ¬ HasMember S₂ g then
      some (FutVal.val (outcomeOf (Classical.choose (Classical.choose_spec h)).mark)) else _) = _
  split
  · rename_i h
    have hs := Classical.choose_spec (Classical.choose_spec h)
    have hG : setAt (fun _ => none) 0 (some ge) (Classical.choose h) =
        some (Classical.choose (Classical.choose_spec h)) := hs.1
    rw [(G_some hG).2]
    rfl
  · exact absurd hg ‹_›

end R38

/-! ### R39 -/

namespace R39

def mb : MBox := ⟨[], 1, none, some (cp, cm)⟩
/-- `c⁺⟨1⟩ . out⟨0⟩ . 0` -/
def Q₀ : Proc := .act (.sendc (.name cp) (lit 1) []) (.act (.send (.name out) (lit 0)) .nil)
/-- after the bind: `Φ(ψ) = Some(c⁻)` -/
def S : State13 := st (setAt (fun _ => none) ψ (some (.val (.name cm)))) mb ⟨Q₀, .run⟩
/-- without the bind (B46) -/
def S' : State13 := st (fun _ => none) mb ⟨Q₀, .run⟩

theorem reach_only {Φ : FStore} (hΦ' : ∀ n v, n ≠ ψ → Φ n ≠ some (.val v)) (n : Name)
    (h : Reach (st Φ mb ⟨Q₀, .run⟩) n) : n = cp ∨ n = out := by
  induction h with
  | proc hT hn =>
    rw [one_some hT] at hn
    simp [Q₀, lit, Proc.fn, Action.names, Term.names, Cap.namesL, cp, out] at hn
    rcases hn with hn | hn
    · exact Or.inl hn
    · exact Or.inr hn
  | @fut φ' v n' _ hv _ ih =>
    rcases ih with e | e
    · subst e
      exact absurd hv (hΦ' _ _ (by decide))
    · subst e
      exact absurd hv (hΦ' _ _ (by decide))
  | msgC _ hM hm _ _ =>
    cases st_M hM; exact absurd hm List.not_mem_nil
  | msgM _ hM _ hm _ _ =>
    cases st_M hM; exact absurd hm List.not_mem_nil

theorem abandoned : Abandoned S c := by
  have h := reach_only (Φ := setAt (fun _ => none) ψ (some (.val (.name cm))))
    (fun n v hn hv => by rw [setAt_other _ _ hn] at hv; cases hv)
  refine ⟨mb, rfl, ?_, ?_⟩
  · intro hc
    rcases h c hc with e | e
    · exact absurd e (by decide)
    · exact absurd e (by decide)
  · intro cp' cm' he hc
    cases he
    rcases h cm hc with e | e
    · exact absurd e (by decide)
    · exact absurd e (by decide)

/-- `c⁻` occurs in the state, in the value of `ψ`: not plainly abandoned. -/
theorem not_plain : ¬ PlainlyAbandoned S c := fun ⟨_, h, _, hcm⟩ => by
  cases (Option.some.inj h)
  exact hcm cp cm rfl (.fut (φ := ψ) rfl (by decide))

/-- Both steps apply: R-SEND ... -/
example : ∃ Φ' M' t', LStep13 P13 S (Others13 S 0) ⟨Q₀, .run⟩ .tau Φ' M' t' :=
  ⟨_, _, _, .send (k := cp) (c := c) (φs := []) rfl rfl (Or.inr ⟨cm, rfl⟩) (by decide)
    not_plain rfl rfl⟩

/-- ... and R-SEND-GONE. -/
example : Raises13 P13 S ⟨Q₀, .run⟩ .closed :=
  .sendGone (k := cp) rfl rfl (Or.inr ⟨cp, cm, rfl, Or.inl rfl⟩) abandoned

/-- Without the bind the channel is plainly abandoned ... -/
theorem plain' : PlainlyAbandoned S' c := by
  have hocc : ∀ n, Occurs S' n → n = cp ∨ n = out := by
    intro n h
    cases h with
    | proc hT hn =>
      rw [one_some hT] at hn
      simp [Q₀, lit, Proc.fn, Action.names, Term.names, Cap.namesL, cp, out] at hn
      rcases hn with hn | hn
      · exact Or.inl hn
      · exact Or.inr hn
    | fut hv => cases hv
    | msg hM hm =>
      cases st_M hM; exact absurd hm List.not_mem_nil
  refine ⟨mb, rfl, ?_, ?_⟩
  · intro h
    rcases hocc c h with e | e
    · exact absurd e (by decide)
    · exact absurd e (by decide)
  · intro cp' cm' he h
    cases he
    rcases hocc cm h with e | e
    · exact absurd e (by decide)
    · exact absurd e (by decide)

/-- ... and R-SEND does not apply: no rule rewrites the task, it can only raise. -/
example : ¬ ∃ ℓ Φ' M' t', LStep13 P13 S' (Others13 S' 0) ⟨Q₀, .run⟩ ℓ Φ' M' t' := by
  rintro ⟨ℓ, Φ', M', t', h⟩
  cases h with
  | send hv hM _ _ hpa =>
    cases hv
    have hM' := hM
    obtain ⟨rfl, rfl⟩ := setAt_some (f := fun _ => none) (fun _ => rfl) hM'
    exact hpa plain'
  | sendBlk hv hM _ hlen =>
    cases hv
    cases st_M hM
    cases hlen
  | out hv hext => cases hv; exact hext rfl
  | recv hv => cases hv
  | recvEmpty hv => cases hv
  | inp hv => cases hv
  | query hq => cases hq

end R39

/-! ### R40

`emit(n) :- out⟨n⟩ . 0`: before R-PROC no task holds `out`, after it the task does, although
the step allocated nothing. Lemma 11 allows this as its third case. The lemma of v0.13.2 did
not have it (erratum E7, `spec/ERRATA.md`), and it was false for this step. -/

namespace R40

def P' : Program :=
  { P13 with procVariant := fun q ys B => q = .plain "emit" ∧ ys = [n₀] ∧ B = emitBody }

def Q₀ : Proc := .act (.call (.plain "emit") [.tm (lit 1)]) .nil
def S : State13 := ⟨fun _ => none, fun _ => none, one ⟨Q₀, .run⟩, fun _ => none, fun _ => none⟩
def S'' : State13 :=
  { S with T := setAt S.T 0 (some ⟨expand [n₀] emitBody [.tm (lit 1)] .nil, .run⟩) }

theorem step : Rule13 P' S .tau 0 S'' :=
  .local rfl (fun ⟨_, _, _, h, _⟩ => by cases h)
    (.proc ⟨rfl, rfl, rfl⟩ (by decide) (fun c hc => by simp [emitBody, Proc.bn] at hc))

/-- The step of the machine: R-PROC, then settling. -/
theorem tstep : TStep13 P' S .tau 0 (settle S'') := ⟨S'', step, rfl⟩

/-- After the step the task holds `out` ... -/
theorem reach_out : Reach (settle S'') out := .proc (i := 0) rfl (by decide)

/-- ... which no task held before, and which the step did not allocate. -/
theorem no_reach (n : Name) : ¬ Reach S n := by
  intro h
  induction h with
  | proc hT hn =>
    rw [one_some hT] at hn
    simp [Q₀, Proc.fn, Action.names, Actual.namesL, Actual.names, lit, Term.names] at hn
  | fut _ hΦ _ _ => cases hΦ
  | msgC _ hM _ _ _ => cases hM
  | msgM _ hM _ _ _ _ => cases hM

example : ¬ (Reach S out ∨ Unalloc13 P' S out) := fun h =>
  h.elim (no_reach out) (fun hu => absurd hu.2.2.2 (by decide))

/-- It is the third case of the lemma ... -/
example : P'.D.ext out ≠ none := by decide

/-- ... and it does not concern what follows from it: `out` has no mailbox. -/
example : ¬ Closed (settle S'') out ∧ ¬ Abandoned (settle S'') out := by
  have hM : (settle S'').M out = none := rfl
  exact ⟨fun ⟨_, h, _⟩ => (by rw [hM] at h; cases h), fun ⟨_, h, _⟩ => (by rw [hM] at h; cases h)⟩

end R40

end RD13

end StreamLog
